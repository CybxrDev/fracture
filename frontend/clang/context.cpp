#include "context.h"
#include "clang/AST/Attr.h"
#include "clang/Lex/Lexer.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/VirtualFileSystem.h"

using namespace clang;

std::shared_ptr<const std::string> UnitContext::fileOf(SourceLocation l) {
  FileID id = sm.getFileID(sm.getExpansionLoc(l));
  auto &slot = files[id];
  if (!slot) {
    llvm::SmallString<256> path;
    if (auto ref = sm.getFileEntryRefForID(id)) {
      path = ref->getName();
      sm.getFileManager().getVirtualFileSystem().makeAbsolute(path);
      llvm::sys::path::remove_dots(path, /*remove_dot_dot=*/true);
    } else {
      path = "<builtin>";
    }
    slot = std::make_shared<const std::string>(path.str());
  }
  return slot;
}

fir::Loc UnitContext::loc(SourceLocation l) {
  fir::Loc out;
  SourceLocation at = sm.getExpansionLoc(l);
  out.file = fileOf(at);
  if (at.isInvalid()) return out;
  out.line = sm.getExpansionLineNumber(at);
  out.col = sm.getExpansionColumnNumber(at);
  // The token at the expansion point is the outermost macro's name.
  if (l.isMacroID()) {
    llvm::SmallString<64> buffer;
    out.macro = Lexer::getSpelling(at, buffer, sm, ctx.getLangOpts()).str();
  }
  return out;
}

fir::TyP UnitContext::type(QualType qt) {
  auto &slot = types[qt.getAsOpaquePtr()];
  if (slot) return slot;

  auto t = std::make_shared<fir::Ty>();
  if (qt.isNull() || qt->isDependentType()) {
    t->s = "<error>";
    return slot = t;
  }
  t->s = qt.getAsString(ctx.getPrintingPolicy());
  QualType c = qt.getCanonicalType();
  t->isVolatile = c.isVolatileQualified();
  if (const auto *at = c->getAs<AtomicType>()) {
    t->isAtomic = true;
    c = at->getValueType().getCanonicalType();
  }

  if (c->isVoidType()) {
    t->kind = fir::TyKind::Void;
  } else if (c->isIntegralOrEnumerationType()) {
    t->kind = fir::TyKind::Int;
    if (!c->isIncompleteType()) {
      t->bits = ctx.getIntWidth(c);
      t->isSigned = c->isSignedIntegerOrEnumerationType();
    }
  } else if (c->isRealFloatingType()) {
    t->kind = fir::TyKind::Float;
    t->bits = ctx.getTypeSize(c);
  } else if (const auto *p = c->getAs<PointerType>()) {
    t->kind = fir::TyKind::Ptr;
    t->bits = ctx.getTypeSize(c);
    // Keep typedef names in the pointee where the pointer itself is spelled out.
    const auto *sugar = qt->getAs<PointerType>();
    t->elem = type((sugar ? sugar : p)->getPointeeType());
  } else if (const auto *a = ctx.getAsArrayType(c)) {
    t->kind = fir::TyKind::Array;
    const auto *sugar = ctx.getAsArrayType(qt);
    t->elem = type((sugar ? sugar : a)->getElementType());
    if (const auto *ca = dyn_cast<ConstantArrayType>(a)) t->len = ca->getSize().getZExtValue();
  } else if (const auto *rd = c->getAsRecordDecl()) {
    t->kind = fir::TyKind::Record;
    t->record = recordName(rd);
  } else if (c->isFunctionType()) {
    t->kind = fir::TyKind::Func;
  } else if (c->isNullPtrType()) {
    t->kind = fir::TyKind::Ptr;
  }
  // The recursive calls may have rehashed the map, so look the slot up again.
  return types[qt.getAsOpaquePtr()] = t;
}

bool UnitContext::sameRepr(QualType a, QualType b) {
  fir::TyP x = type(a), y = type(b);
  if (x->kind != y->kind) return false;
  if (x->kind == fir::TyKind::Int) return x->bits == y->bits && x->isSigned == y->isSigned;
  if (x->kind == fir::TyKind::Float) return x->bits == y->bits;
  return true;
}

std::string UnitContext::recordName(const RecordDecl *rd) {
  if (const RecordDecl *def = rd->getDefinition()) rd = def;
  else rd = cast<RecordDecl>(rd->getCanonicalDecl());
  if (rd->isCompleteDefinition() && seen.insert(rd).second) records.push_back(rd);
  if (rd->getIdentifier()) return rd->getName().str();
  if (const auto *td = rd->getTypedefNameForAnonDecl()) return td->getName().str();
  fir::Loc l = loc(rd->getLocation());
  return "anon@" + *l.file + ":" + std::to_string(l.line) + ":" + std::to_string(l.col);
}

bool UnitContext::isEmitted(const FunctionDecl *fd) {
  const FunctionDecl *def = fd->getDefinition();
  if (!def || !def->hasBody() || def->isInvalidDecl()) return false;
  if (sm.isInSystemHeader(sm.getExpansionLoc(def->getLocation()))) return false;
  if (sm.isInMainFile(sm.getExpansionLoc(def->getLocation()))) return true;
  bool headerOnly = !def->isExternallyVisible() || def->isInlined();
  return !headerOnly || def->isReferenced() || fd->isReferenced();
}

std::string UnitContext::functionId(const FunctionDecl *fd) {
  std::string name = fd->getNameAsString();
  if (isEmitted(fd)) {
    fd = fd->getDefinition();
    return fd->isExternallyVisible() ? name : qualified(fd->getLocation(), name);
  }
  if (seen.insert(fd->getCanonicalDecl()).second) referencedDecls.push_back(fd);
  std::vector<unsigned> dropped;
  return libraryName(name, dropped);
}

std::string UnitContext::globalId(const VarDecl *vd) {
  const VarDecl *def = vd->getDefinition();
  if (!def) def = const_cast<VarDecl *>(vd)->getActingDefinition();
  if (!def) def = vd->getCanonicalDecl();
  if (seen.insert(def->getCanonicalDecl()).second) referencedGlobals.push_back(def);
  if (def->isExternallyVisible()) return def->getNameAsString();
  return qualified(def->getLocation(), def->getName());
}

std::vector<std::string> UnitContext::attrs(const FunctionDecl *fd) {
  std::vector<std::string> out;
  if (fd->isNoReturn()) out.push_back("noreturn");
  for (const FunctionDecl *d : fd->redecls())
    for (const Attr *a : d->attrs())
      if (!isa<AvailabilityAttr, AsmLabelAttr, BuiltinAttr>(a)) out.push_back(a->getSpelling());
  llvm::sort(out);
  out.erase(std::unique(out.begin(), out.end()), out.end());
  return out;
}

std::string UnitContext::text(const Stmt *s) {
  std::string out;
  llvm::raw_string_ostream os(out);
  s->printPretty(os, nullptr, ctx.getPrintingPolicy());
  os.flush();
  if (out.size() > 200) out = out.substr(0, 200) + "...";
  return out;
}

std::string libraryName(StringRef name, std::vector<unsigned> &dropped) {
  StringRef n = name;
  if (n.consume_front("__builtin_")) {
    static const llvm::StringSet<> library = {
        "abort", "abs", "alloca", "bcmp", "bcopy", "bzero", "calloc", "exit", "_exit", "fprintf",
        "fputc", "fputs", "free", "fwrite", "index", "labs", "llabs", "longjmp", "malloc", "memchr",
        "memcmp", "memcpy", "memmove", "mempcpy", "memset", "printf", "putchar", "puts", "realloc",
        "rindex", "setjmp", "snprintf", "sprintf", "stpcpy", "stpncpy", "strcasecmp", "strcat",
        "strchr", "strcmp", "strcpy", "strcspn", "strdup", "strlen", "strncasecmp", "strncat",
        "strncmp", "strncpy", "strndup", "strpbrk", "strrchr", "strspn", "strstr", "va_copy",
        "va_end", "va_start", "vfprintf", "vprintf", "vsnprintf", "vsprintf"};
    if (library.contains(n)) return n.str();
  } else if (n.starts_with("__sync_")) {
    // Sema picks a sized variant; the source says the generic name.
    StringRef base = n.rtrim("0123456789");
    if (base.size() < n.size() && base.ends_with("_")) return base.drop_back().str();
  }
  // Fortified forms: `__memcpy_chk` directly or as `__builtin___memcpy_chk`.
  if (n.consume_front("__") && n.consume_back("_chk")) {
    static const std::map<std::string, std::vector<unsigned>> fortified = {
        {"memcpy", {3}},      {"memmove", {3}},      {"memset", {3}},   {"mempcpy", {3}},
        {"memccpy", {4}},     {"strncpy", {3}},      {"strncat", {3}},  {"stpncpy", {3}},
        {"strlcpy", {3}},     {"strlcat", {3}},      {"strcpy", {2}},   {"stpcpy", {2}},
        {"strcat", {2}},      {"sprintf", {1, 2}},   {"vsprintf", {1, 2}},
        {"snprintf", {2, 3}}, {"vsnprintf", {2, 3}}, {"printf", {0}},   {"vprintf", {0}},
        {"fprintf", {1}},     {"vfprintf", {1}}};
    auto it = fortified.find(n.str());
    if (it != fortified.end()) {
      dropped = it->second;
      return n.str();
    }
  }
  return name.str();
}
