#include "unit.h"
#include "lower.h"
#include "clang/AST/ASTConsumer.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendAction.h"

using namespace clang;

namespace {

/// Members of anonymous structs and unions are listed in the enclosing record.
void addFields(UnitContext &ctx, const RecordDecl *rd, std::vector<fir::Field> &out) {
  for (const FieldDecl *f : rd->fields()) {
    if (f->isAnonymousStructOrUnion()) {
      addFields(ctx, f->getType()->getAsRecordDecl(), out);
      continue;
    }
    if (isPadding(f)) continue;
    fir::TyP ty = ctx.type(f->getType());
    if (f->isBitField() && !f->getBitWidth()->isValueDependent()) {
      auto narrow = std::make_shared<fir::Ty>(*ty);
#if LLVM_VERSION_MAJOR >= 20
      narrow->bits = f->getBitWidthValue();
#else
      narrow->bits = f->getBitWidthValue(ctx.ctx);
#endif
      ty = narrow;
    }
    out.push_back({f->getNameAsString(), ty});
  }
}

class UnitConsumer : public ASTConsumer {
  fir::Unit &unit;

public:
  explicit UnitConsumer(fir::Unit &unit) : unit(unit) {}

  void HandleTranslationUnit(ASTContext &ast) override {
    UnitContext ctx(ast);
    unit.file = *ctx.fileOf(ctx.sm.getLocForStartOfFile(ctx.sm.getMainFileID()));

    for (const Decl *d : ast.getTranslationUnitDecl()->decls()) {
      if (const auto *fd = dyn_cast<FunctionDecl>(d)) {
        if (fd->isThisDeclarationADefinition() && ctx.isEmitted(fd))
          unit.functions.push_back(lowerFunction(ctx, fd));
      } else if (const auto *vd = dyn_cast<VarDecl>(d)) {
        // Others are added when a function refers to them.
        if (!ctx.sm.isInSystemHeader(ctx.sm.getExpansionLoc(vd->getLocation())) &&
            vd->isThisDeclarationADefinition() != VarDecl::DeclarationOnly)
          ctx.globalId(vd);
      }
    }
    // Each list can grow while the ones before it are written.
    for (size_t i = 0; i < ctx.referencedGlobals.size(); ++i) global(ctx, ctx.referencedGlobals[i]);
    for (size_t i = 0; i < ctx.referencedDecls.size(); ++i) declaration(ctx, ctx.referencedDecls[i]);
    for (size_t i = 0; i < ctx.records.size(); ++i) {
      fir::Record r;
      r.name = ctx.recordName(ctx.records[i]);
      addFields(ctx, ctx.records[i], r.fields);
      unit.records.push_back(std::move(r));
    }
  }

private:
  void global(UnitContext &ctx, const VarDecl *vd) {
    fir::Global g;
    g.id = ctx.globalId(vd);
    g.name = vd->getNameAsString();
    g.ty = ctx.type(vd->getType());
    g.loc = ctx.loc(vd->getLocation());
    g.isExtern = !vd->getDefinition() && !vd->getActingDefinition();
    if (const Expr *init = vd->getAnyInitializer(); init && !init->containsErrors())
      collectInitFuncs(ctx, init, g.initFuncs);
    unit.globals.push_back(std::move(g));
  }

  void declaration(UnitContext &ctx, const FunctionDecl *fd) {
    fir::FnDecl d;
    d.name = ctx.functionId(fd);
    for (const fir::FnDecl &known : unit.decls)
      if (known.name == d.name) return;  // e.g. memcpy and __builtin___memcpy_chk
    d.ret = ctx.type(fd->getReturnType());
    std::vector<unsigned> dropped;
    libraryName(fd->getNameAsString(), dropped);
    for (unsigned i = 0; i < fd->getNumParams(); ++i)
      if (!llvm::is_contained(dropped, i)) d.params.push_back(ctx.type(fd->getParamDecl(i)->getType()));
    d.variadic = fd->isVariadic();
    d.attrs = ctx.attrs(fd);
    unit.decls.push_back(std::move(d));
  }
};

class UnitAction : public ASTFrontendAction {
  fir::Unit &unit;

public:
  explicit UnitAction(fir::Unit &unit) : unit(unit) {}
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &ci, StringRef file) override {
    if (ci.getLangOpts().CPlusPlus || ci.getLangOpts().ObjC) {
      llvm::errs() << "fracture-clang: skipping " << file << ": only C is supported\n";
      return nullptr;
    }
    // A missing header must not hide everything after it.
    ci.getDiagnostics().setFatalsAsError(true);
    return std::make_unique<UnitConsumer>(unit);
  }
};

}  // namespace

std::unique_ptr<FrontendAction> UnitActionFactory::create() {
  return std::make_unique<UnitAction>(unit);
}
