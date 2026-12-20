#include "reuse.h"
#include "clang/Basic/Version.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/BLAKE3.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/raw_ostream.h"
#include <cstdlib>

namespace fs = llvm::sys::fs;
namespace vfs = llvm::vfs;

namespace {

const char *Present = "present";
const char *Missing = "missing";
/// Matches nothing: the file was read twice with different content.
const char *Changed = "changed";

std::string hashText(llvm::StringRef text) {
  llvm::BLAKE3 hasher;
  hasher.update(text);
  return llvm::toHex(hasher.final<16>(), /*LowerCase=*/true);
}

/// Hash of a file on disk, or empty.
std::string hashFile(const std::string &path) {
  auto buffer = llvm::MemoryBuffer::getFile(path, /*IsText=*/false, /*RequiresNullTerminator=*/false);
  return buffer ? hashText((*buffer)->getBuffer()) : "";
}

std::string inputsOf(const std::string &fir) { return fir + ".inputs"; }

/// An open file whose content is noted when it is read, so that the hash is
/// that of what Clang saw, even if the file changes meanwhile.
class NotedFile : public vfs::File {
  std::unique_ptr<vfs::File> file;
  std::string path;
  Inputs &inputs;

public:
  NotedFile(std::unique_ptr<vfs::File> file, std::string path, Inputs &inputs)
      : file(std::move(file)), path(std::move(path)), inputs(inputs) {}
  llvm::ErrorOr<vfs::Status> status() override { return file->status(); }
  llvm::ErrorOr<std::string> getName() override { return file->getName(); }
  llvm::ErrorOr<std::unique_ptr<llvm::MemoryBuffer>> getBuffer(const llvm::Twine &name, int64_t size,
                                                             bool terminated, bool isVolatile) override {
    auto buffer = file->getBuffer(name, size, terminated, isVolatile);
    if (buffer) {
      std::string hash = hashText((*buffer)->getBuffer());
      std::string &noted = inputs[path];
      noted = noted.empty() || noted == Present || noted == hash ? hash : Changed;
    }
    return buffer;
  }
  std::error_code close() override { return file->close(); }
};

class Recorder : public vfs::ProxyFileSystem {
  Inputs &inputs;

  std::string absolute(const llvm::Twine &path) const {
    llvm::SmallString<256> p;
    path.toVector(p);
    makeAbsolute(p);
    return p.str().str();
  }
  void note(const llvm::Twine &path, bool found) {
    auto [entry, isNew] = inputs.try_emplace(absolute(path), found ? Present : Missing);
    if (!isNew && (entry->second != Missing) != found) entry->second = Changed;
  }

public:
  Recorder(llvm::IntrusiveRefCntPtr<vfs::FileSystem> base, Inputs &inputs)
      : ProxyFileSystem(std::move(base)), inputs(inputs) {}
  llvm::ErrorOr<vfs::Status> status(const llvm::Twine &path) override {
    auto s = ProxyFileSystem::status(path);
    note(path, bool(s));
    return s;
  }
  bool exists(const llvm::Twine &path) override {
    bool found = ProxyFileSystem::exists(path);
    note(path, found);
    return found;
  }
  llvm::ErrorOr<std::unique_ptr<vfs::File>> openFileForRead(const llvm::Twine &path) override {
    auto file = ProxyFileSystem::openFileForRead(path);
    note(path, bool(file));
    if (!file) return file;
    return std::make_unique<NotedFile>(std::move(*file), absolute(path), inputs);
  }
};

}  // namespace

llvm::IntrusiveRefCntPtr<vfs::FileSystem> recording(llvm::IntrusiveRefCntPtr<vfs::FileSystem> base,
                                                    Inputs &inputs) {
  return llvm::IntrusiveRefCntPtr<vfs::FileSystem>(new Recorder(std::move(base), inputs));
}

std::string frontendKey() {
  static int anchor;
  std::string self = hashFile(fs::getMainExecutable(nullptr, &anchor));
  if (self.empty()) return "";
  std::vector<std::string> parts = {self, clang::getClangFullVersion()};
  for (const char *name : {"CPATH", "C_INCLUDE_PATH", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "COMPILER_PATH",
                           "GCC_EXEC_PREFIX", "SOURCE_DATE_EPOCH"}) {
    const char *value = std::getenv(name);
    parts.push_back(value ? std::string("=") + value : "");
  }
  return hashOf(parts);
}

std::string hashOf(const std::vector<std::string> &parts) {
  std::string all;
  for (const std::string &p : parts) all += std::to_string(p.size()) + ":" + p;
  return hashText(all);
}

bool Reuse::fresh(const std::string &fir, const std::string &key) {
  auto saved = llvm::MemoryBuffer::getFile(inputsOf(fir));
  if (!saved || !fs::exists(fir)) return false;
  auto [first, rest] = (*saved)->getBuffer().split('\n');
  if (key.empty() || first != key) return false;
  while (!rest.empty()) {
    llvm::StringRef line;
    std::tie(line, rest) = rest.split('\n');
    auto [was, path] = line.split(' ');
    std::string &is = now[path.str()];
    if (was == Present || was == Missing) {
      if (is.empty()) is = fs::exists(path) ? Present : Missing;
      if ((is == Missing) != (was == Missing)) return false;
    } else {
      if (is.empty() || is == Present) is = hashFile(path.str());
      if (is != was) return false;
    }
  }
  return true;
}

void Reuse::forget(const std::string &fir) { fs::remove(inputsOf(fir)); }

void Reuse::remember(const std::string &fir, const std::string &key, const Inputs &inputs) {
  if (key.empty()) return;
  for (const auto &[path, state] : inputs)
    if (path.find('\n') != std::string::npos) return;
  // Without this file the FIR is made again, so failing to write it is harmless.
  llvm::consumeError(llvm::writeToOutput(inputsOf(fir), [&](llvm::raw_ostream &os) {
    os << key << "\n";
    for (const auto &[path, state] : inputs) os << state << " " << path << "\n";
    return llvm::Error::success();
  }));
}
