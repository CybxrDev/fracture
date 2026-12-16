#pragma once

#include "fir.h"
#include "clang/Tooling/Tooling.h"

/// Parses one source file and fills in `unit`, except for `diagnostics`.
class UnitActionFactory : public clang::tooling::FrontendActionFactory {
public:
  explicit UnitActionFactory(fir::Unit &unit) : unit(unit) {}
  std::unique_ptr<clang::FrontendAction> create() override;

private:
  fir::Unit &unit;
};
