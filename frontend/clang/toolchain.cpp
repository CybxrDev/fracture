#include "toolchain.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Program.h"
#include <cstdlib>

using clang::tooling::CommandLineArguments;

/// First line a command prints, or empty.
static std::string capture(llvm::StringRef program, std::vector<llvm::StringRef> args) {
  auto exe = llvm::sys::findProgramByName(program);
  if (!exe) return "";
  llvm::SmallString<128> out;
  if (llvm::sys::fs::createTemporaryFile("fracture", "out", out)) return "";
  args.insert(args.begin(), *exe);
  std::optional<llvm::StringRef> redirects[] = {llvm::StringRef(""), llvm::StringRef(out),
                                                llvm::StringRef("")};
  int status = llvm::sys::ExecuteAndWait(*exe, args, std::nullopt, redirects, /*SecondsToWait=*/20);
  std::string line;
  if (status == 0)
    if (auto buffer = llvm::MemoryBuffer::getFile(out))
      line = (*buffer)->getBuffer().split('\n').first.trim().str();
  llvm::sys::fs::remove(out);
  return line;
}

static bool hasBuiltinHeaders(llvm::StringRef dir) {
  llvm::SmallString<256> p(dir);
  llvm::sys::path::append(p, "include", "stddef.h");
  return !dir.empty() && llvm::sys::fs::exists(p);
}

static std::string resourceDir() {
  if (const char *env = std::getenv("FRACTURE_RESOURCE_DIR")) return env;
  if (hasBuiltinHeaders(FRACTURE_RESOURCE_DIR)) return FRACTURE_RESOURCE_DIR;
  const std::string versioned = "clang-" + std::to_string(LLVM_VERSION_MAJOR);
  for (llvm::StringRef clang : {llvm::StringRef(versioned), llvm::StringRef("clang")}) {
    std::string dir = capture(clang, {"-print-resource-dir"});
    if (hasBuiltinHeaders(dir)) return dir;
  }
  return "";
}

#ifdef __APPLE__
static std::string sdkPath() {
  if (const char *env = std::getenv("SDKROOT")) return env;
  std::string sdk = capture("xcrun", {"--sdk", "macosx", "--show-sdk-path"});
  if (!sdk.empty()) return sdk;
  const char *fallback = "/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk";
  return llvm::sys::fs::exists(fallback) ? fallback : "";
}
#endif

clang::tooling::ArgumentsAdjuster toolchainArguments() {
  CommandLineArguments extra = {"-w", "-ferror-limit=0",
                                // Errors by default in Clang, but only warnings in the GCC versions
                                // much of the code we analyse was written for.
                                "-Wno-error=implicit-function-declaration", "-Wno-error=implicit-int",
                                "-Wno-error=int-conversion",
                                "-Wno-error=incompatible-function-pointer-types",
                                "-Wno-error=return-type", "-Wno-error=return-mismatch"};
  std::string resources = resourceDir();
  if (!resources.empty()) extra.push_back("-resource-dir=" + resources);
  std::string sdk;
#ifdef __APPLE__
  sdk = sdkPath();
#endif
  return [extra, sdk](const CommandLineArguments &args, llvm::StringRef) {
    CommandLineArguments out;
    bool hasSysroot = false;
    for (const std::string &a : args) hasSysroot |= a == "-isysroot" || llvm::StringRef(a).starts_with("--sysroot");
    if (args.empty()) return out;
    out.push_back(args[0]);
    // Before the user's flags and any `--`, except that -w must win, and does
    // regardless of position.
    out.insert(out.end(), extra.begin(), extra.end());
    if (!sdk.empty() && !hasSysroot) out.insert(out.end(), {"-isysroot", sdk});
    out.insert(out.end(), args.begin() + 1, args.end());
    return out;
  };
}
