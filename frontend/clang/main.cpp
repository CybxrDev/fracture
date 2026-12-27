// fracture-clang: C source to FIR. Usage is documented in docs/fir.md.
#include "reuse.h"
#include "toolchain.h"
#include "unit.h"
#include "clang/Basic/Diagnostic.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Tooling/CompilationDatabase.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MD5.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Signals.h"

using namespace clang::tooling;

namespace {

const char *Usage =
    "usage: fracture-clang --out DIR [--reuse] -p BUILD_DIR FILE...\n"
    "       fracture-clang --out DIR [--reuse] FILE... -- CLANG_FLAGS\n"
    "\n"
    "Writes one FIR file per compiled source and prints `path<TAB>output` for each.\n"
    "With -p and no FILE, every file in compile_commands.json is processed.\n"
    "With --reuse, FIR already in DIR is kept if everything it was made from is\n"
    "unchanged. `<output>.inputs` lists that.\n";

/// A database holding the single command being run.
class OneCommand : public CompilationDatabase {
  CompileCommand command;

public:
  explicit OneCommand(CompileCommand c) : command(std::move(c)) {}
  std::vector<CompileCommand> getCompileCommands(llvm::StringRef) const override { return {command}; }
};

class ErrorCollector : public clang::DiagnosticConsumer {
  std::vector<std::string> &out;

public:
  explicit ErrorCollector(std::vector<std::string> &out) : out(out) {}
  void HandleDiagnostic(clang::DiagnosticsEngine::Level level, const clang::Diagnostic &d) override {
    DiagnosticConsumer::HandleDiagnostic(level, d);
    if (level < clang::DiagnosticsEngine::Error) return;
    llvm::SmallString<256> text;
    if (d.hasSourceManager() && d.getLocation().isValid()) {
      text = d.getLocation().printToString(d.getSourceManager());
      text += ": ";
    }
    d.FormatDiagnostic(text);
    // GCC-only flags in a compile database do not make the unit partial.
    if (text.starts_with("unknown argument") || text.starts_with("unsupported option")) {
      llvm::errs() << "fracture-clang: ignoring flag: " << text << "\n";
      return;
    }
    out.push_back(text.str().str());
  }
};

std::string outputName(const std::string &path, const CompileCommand &c) {
  llvm::MD5 md5;
  auto add = [&](llvm::StringRef s) {
    md5.update(s);
    md5.update(llvm::StringRef("\0", 1));
  };
  add(path);
  add(c.Directory);
  for (const std::string &a : c.CommandLine) add(a);
  llvm::MD5::MD5Result result;
  md5.final(result);
  return (llvm::sys::path::filename(path) + "." + result.digest().substr(0, 16) + ".fir.json").str();
}

/// Writes through a temporary so a reader never sees half a file.
bool writeUnit(const fir::Unit &unit, const std::string &path) {
  llvm::Error e = llvm::writeToOutput(path, [&](llvm::raw_ostream &os) {
    fir::write(unit, os);
    return llvm::Error::success();
  });
  if (!e) return true;
  llvm::errs() << "fracture-clang: " << path << ": " << llvm::toString(std::move(e)) << "\n";
  return false;
}

}  // namespace

int main(int argc, const char **argv) {
  llvm::sys::PrintStackTraceOnErrorSignal(argv[0]);
  std::string out, buildDir;
  std::vector<std::string> files, flags;
  bool explicitFlags = false, reuse = false;
  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--") {
      explicitFlags = true;
      flags.assign(argv + i + 1, argv + argc);
      break;
    }
    if ((a == "--out" || a == "-p") && i + 1 < argc) {
      (a == "-p" ? buildDir : out) = argv[++i];
    } else if (a == "--reuse") {
      reuse = true;
    } else if (a == "-h" || a == "--help") {
      llvm::outs() << Usage;
      return 0;
    } else if (llvm::StringRef(a).starts_with("-")) {
      llvm::errs() << "fracture-clang: unknown option " << a << "\n" << Usage;
      return 2;
    } else {
      files.push_back(a);
    }
  }
  if (out.empty() || explicitFlags == !buildDir.empty() || (explicitFlags && files.empty())) {
    llvm::errs() << Usage;
    return 2;
  }

  std::unique_ptr<CompilationDatabase> db;
  if (explicitFlags) {
    llvm::SmallString<256> cwd;
    llvm::sys::fs::current_path(cwd);
    db = std::make_unique<FixedCompilationDatabase>(cwd, flags);
  } else {
    std::string error;
    db = CompilationDatabase::loadFromDirectory(buildDir, error);
    if (!db) {
      llvm::errs() << "fracture-clang: " << error << "\n";
      return 2;
    }
    if (files.empty()) files = db->getAllFiles();
  }
  if (std::error_code ec = llvm::sys::fs::create_directories(out)) {
    llvm::errs() << "fracture-clang: " << out << ": " << ec.message() << "\n";
    return 2;
  }

  ArgumentsAdjuster toolchain = toolchainArguments();
  const std::string frontend = reuse ? frontendKey() : "";
  Reuse earlier;
  unsigned written = 0;
  for (const std::string &file : files) {
    std::string path = getAbsolutePath(file);
    std::vector<CompileCommand> commands = db->getCompileCommands(path);
    if (commands.empty()) llvm::errs() << "fracture-clang: no compile command for " << path << "\n";
    for (const CompileCommand &command : commands) {
      // ClangTool would end the process.
      if (!llvm::sys::fs::is_directory(command.Directory)) {
        llvm::errs() << "fracture-clang: the directory of its compile command does not exist: "
                     << command.Directory << "\n";
        continue;
      }
      llvm::SmallString<256> target(out);
      llvm::sys::path::append(target, outputName(path, command));
      const std::string output = target.str().str();
      std::string key;
      if (reuse && !frontend.empty()) {
        std::vector<std::string> parts = toolchain(command.CommandLine, path);
        parts.insert(parts.end(), {frontend, command.Directory, path});
        key = hashOf(parts);
        if (earlier.fresh(output, key)) {
          llvm::outs() << path << "\t" << output << "\n";
          llvm::outs().flush();
          ++written;
          continue;
        }
      }
      fir::Unit unit;
      Inputs inputs;
      ErrorCollector errors(unit.diagnostics);
      OneCommand one(command);
      auto disk = llvm::vfs::getRealFileSystem();
      if (reuse) disk = recording(disk, inputs);
      ClangTool tool(one, {path}, std::make_shared<clang::PCHContainerOperations>(), disk);
      tool.setPrintErrorMessage(false);
      tool.appendArgumentsAdjuster(toolchain);
      tool.setDiagnosticConsumer(&errors);
      UnitActionFactory factory(unit);
      tool.run(&factory);
      if (unit.file.empty()) {
        for (const std::string &d : unit.diagnostics) llvm::errs() << d << "\n";
        llvm::errs() << "fracture-clang: no unit for " << path << "\n";
        continue;
      }
      Reuse::forget(output);
      if (!writeUnit(unit, output)) continue;
      if (reuse) Reuse::remember(output, key, inputs);
      llvm::outs() << path << "\t" << output << "\n";
      llvm::outs().flush();
      ++written;
    }
  }
  return written ? 0 : 1;
}
