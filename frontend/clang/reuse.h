// Reusing FIR from an earlier run while everything it was made from is the same.
#pragma once
#include "llvm/Support/VirtualFileSystem.h"
#include <map>
#include <string>
#include <vector>

/// What a compilation found at each path it looked at: a hash of the content
/// it read, `present`, or `missing`. Missing files matter because a new header
/// can hide one that is found later in the search path.
using Inputs = std::map<std::string, std::string>;

/// A file system that notes in `inputs` what is asked of `base`.
llvm::IntrusiveRefCntPtr<llvm::vfs::FileSystem>
recording(llvm::IntrusiveRefCntPtr<llvm::vfs::FileSystem> base, Inputs &inputs);

/// Identifies this program, the Clang it uses and the environment variables
/// Clang reads. Empty if the program cannot be read.
std::string frontendKey();

/// One hash for several strings.
std::string hashOf(const std::vector<std::string> &parts);

/// Decides whether FIR files can be used again.
class Reuse {
  /// What is at each path now. Units share most of their headers.
  Inputs now;

public:
  /// Whether `fir` was made with this key from inputs that are all unchanged.
  bool fresh(const std::string &fir, const std::string &key);
  /// Call before replacing `fir`, so that it never has the inputs of another.
  static void forget(const std::string &fir);
  static void remember(const std::string &fir, const std::string &key, const Inputs &inputs);
};
