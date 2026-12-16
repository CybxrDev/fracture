#pragma once

#include "context.h"
#include "llvm/Config/llvm-config.h"

/// Lowers one function definition from its clang::CFG.
fir::Function lowerFunction(UnitContext &unit, const clang::FunctionDecl *fd);

/// Collects the functions a file-scope initialiser stores.
void collectInitFuncs(UnitContext &unit, const clang::Expr *init, std::vector<fir::InitFunc> &out);
