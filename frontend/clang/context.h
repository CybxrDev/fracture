// Per-unit translation of Clang types, names and locations to FIR.
#pragma once

#include "fir.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include <map>

/// Shared by everything that lowers one translation unit. Remembers which
/// records, functions and globals were mentioned, so only those are emitted.
class UnitContext {
public:
  explicit UnitContext(clang::ASTContext &ctx) : ctx(ctx), sm(ctx.getSourceManager()) {}

  clang::ASTContext &ctx;
  const clang::SourceManager &sm;

  fir::Loc loc(clang::SourceLocation l);
  std::shared_ptr<const std::string> fileOf(clang::SourceLocation l);

  fir::TyP type(clang::QualType qt);
  /// Two types with the same value representation need no cast between them.
  bool sameRepr(clang::QualType a, clang::QualType b);

  std::string recordName(const clang::RecordDecl *rd);

  /// True for definitions that this unit emits as a Function.
  bool isEmitted(const clang::FunctionDecl *fd);
  /// Function::id if emitted here, else the plain library name. Registers it.
  std::string functionId(const clang::FunctionDecl *fd);
  std::string globalId(const clang::VarDecl *vd);

  std::vector<std::string> attrs(const clang::FunctionDecl *fd);
  std::string text(const clang::Stmt *s);

  std::vector<const clang::FunctionDecl *> referencedDecls;
  std::vector<const clang::VarDecl *> referencedGlobals;
  std::vector<const clang::RecordDecl *> records;

private:
  std::string qualified(clang::SourceLocation l, llvm::StringRef name) {
    return *fileOf(l) + "::" + name.str();
  }

  std::map<clang::FileID, std::shared_ptr<const std::string>> files;
  llvm::DenseMap<const void *, fir::TyP> types;
  llvm::DenseSet<const clang::Decl *> seen;
};

/// Padding such as `int : 0`. (Clang renamed its own predicate in LLVM 19.)
inline bool isPadding(const clang::FieldDecl *f) { return f->isBitField() && !f->getDeclName(); }

/// Library name behind a compiler builtin: `__builtin___memcpy_chk` is
/// `memcpy`. `dropped` gets the indexes of arguments the builtin added.
std::string libraryName(llvm::StringRef name, std::vector<unsigned> &dropped);
