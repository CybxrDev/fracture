#pragma once

#include "clang/Tooling/ArgumentsAdjusters.h"

/// Adds what the clang driver would find by itself but a library user must
/// supply (builtin headers, the macOS SDK), and quietens warnings.
clang::tooling::ArgumentsAdjuster toolchainArguments();
