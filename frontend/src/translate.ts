// Translating terms and statements: C[[.]] in main_named's notation.
//
// Every compound operand is let-bound before use, in JavaScript's evaluation
// order, so the output is in A-normal form. A block is translated together
// with what follows it (its continuation), which is what lets an early return
// narrow the rest of a function (main_named App. C.2):
//
//   - if: a match. When neither branch always exits, the rest of the block
//     becomes a local join function both branches call.
//   - while and for: a tail-recursive local function over the variables the
//     loop assigns; break and continue are tail calls.
//   - reassigning a local binds a fresh name; at a join it is a parameter.
//   - a local that a closure captures and something reassigns, or that a try
//     block assigns, lives in a cell, {mut contents: T}, instead.
//   - try/catch: a leto, matched on the exception row UE(e).
//
// Narrowing. tsc narrows reads it cannot justify under mutation. The
// translation never trusts tsc's narrowed type: each narrowed read is either
// justified in the core (a snapshot, or a match on the variable itself) or
// given a run-time cast at a use that needs the narrower type. The core
// checker, not this file, decides whether the result is type-safe.

import * as ts from "typescript";
import * as C from "./core";
import { Fresh, Globals, stem } from "./names";
import { ARRAY_METHODS, GLOBAL_FUNCTIONS, NUMBER_METHODS, NUMBER_OPS, PRIMS, PrimSig, STRING_COMPARISONS, STRING_METHODS } from "./prims";
import { NoOriginal, originalClass, originalClassNew, originalConstructor, originalFunction, originalMain, originalMethod, originalStatic, setDecoratorOptions } from "./original";
import { NarrowEntry, Report } from "./report";
import { brand, fieldMode, classMembers, dictInfo, propertyOf, isLibSymbol as fromLibrary, isLibraryClass, members, Types, Unsupported, isReadonly, isClassReadonly } from "./types";

// --- environments --------------------------------------------------------------

// A source local: its current core name, the types the core can see it has
// there (tsc's types, as a union's members), and whether it is a cell, in
// which case [core] names the cell and reads go through its contents.
interface Local { core: string; known: ts.Type[]; cell?: boolean; readElement?: C.Ty }

// A snapshot: an immutable variable holding the value read from a path,
// valid until something may have written the path.
interface Snap { root: string; fields: string[]; value: C.Value; known: ts.Type[]; immutable: boolean }

class Env {
  constructor(public locals = new Map<ts.Symbol, Local>(), public snaps: Snap[] = []) {}

  clone(): Env {
    return new Env(new Map(this.locals), [...this.snaps]);
  }

  // A call into program code may write any mut field, and any cell (main_named
  // App. C.3: the rule is syntactic, with no effect analysis).
  afterCall(): void {
    this.snaps = this.snaps.filter((s) => s.immutable);
  }

  // A write to field f may change any path through a field named f, on any
  // object. Paths that never pass through f are unaffected.
  afterWrite(field: string): void {
    this.snaps = this.snaps.filter((s) => !s.fields.includes(field));
  }

  snap(root: string, fields: string[]): Snap | undefined {
    return this.snaps.find((s) => s.root === root && sameFields(s.fields, fields));
  }

  addSnap(s: Snap): void {
    this.snaps = [...this.snaps.filter((t) => !(t.root === s.root && sameFields(t.fields, s.fields))), s];
  }
}

const sameFields = (a: string[], b: string[]) => a.length === b.length && a.every((f, i) => f === b[i]);

// What runs next. [cheap] means run produces a single call or constant, so
// running it from two places duplicates nothing worth sharing. [end] marks
// the end of the function itself, which returns undefined.
// [end]: the end of the function. [dead]: reaching it falls off the end of a
// function whose result excludes undefined, which tsc has proved never
// happens; the end of a try block at the end of such a function is one.
interface Cont { run: (env: Env) => C.Expr; cheap: boolean; end?: boolean; dead?: boolean }
// Where break, continue, and return go. Inside a try block they raise a
// tracked exception instead (see tryStmt), so return is a function here too.
interface Jumps {
  brk?: Cont; cont?: Cont; ret?: (v: C.Value) => C.Expr;
  labels?: Map<string, { brk: Cont; cont?: Cont }>;  // for break label and continue label
  pending?: string;  // a label on the loop about to be translated
}

const unreachable: Cont = {
  run: () => { throw new Error("internal: an exiting branch fell through"); },
  cheap: true,
};

// Bindings collected while translating one statement, wrapped around what
// follows once the statement is done.
class Seq {
  private binds: [string, C.Expr][] = [];
  constructor(private fresh: Fresh) {}

  bind(rhs: C.Expr, prefix = "t"): C.Value {
    if (rhs.e === "val" && rhs.v.v !== "lam") return rhs.v;
    const x = this.fresh.temp(prefix);
    this.binds.push([x, rhs]);
    return C.v(x);
  }

  named(x: string, rhs: C.Expr): void {
    this.binds.push([x, rhs]);
  }

  done(tail: C.Expr): C.Expr {
    return this.binds.reduceRight<C.Expr>((body, [x, rhs]) => ({ e: "let", x, rhs, body }), tail);
  }
}

// The result of translating an expression: a value, the types the core sees
// it has, and, when tsc narrowed it further, the narrower type a use may need.
// [shallow] means the core knows only the value's tag, as after a cast to an
// object type, so every field read needs a presence cast.
interface R { v: C.Value; abstracted?: boolean; decl: ts.Type[]; narrow?: ts.Type; entry?: NarrowEntry; shallow?: boolean }

// A test a match can make: the subject, and the pattern as a core type and as
// a filter on tsc's types.
interface Test {
  subject: ts.Expression; pattern: C.Ty; split: (t: ts.Type) => [ts.Type[], ts.Type[]]; negate: boolean;
  lits?: ts.Type[];  // for a test against literals: their types
  value?: R;  // the subject, already evaluated, for a switch on a value that is not a path
}

// An assignment's target, with its object and index already evaluated, as
// JavaScript evaluates them before the right-hand side.
type Target =
  | { k: "name"; id: ts.Identifier; sym: ts.Symbol }
  | { k: "field"; node: ts.PropertyAccessExpression; obj: R }
  | { k: "element"; node: ts.ElementAccessExpression; arr: R; index: R; arrTs: ts.Type; elem: ts.Type }
  | { k: "slot"; node: ts.ElementAccessExpression; obj: R; pos: number; objTs: ts.Type }
  | { k: "dict"; node: ts.Expression; obj: R; key: C.Value; objTs: ts.Type; elem: ts.Type }
  | { k: "keyed"; node: ts.ElementAccessExpression; obj: R; key: R; keys: string[] }
  | { k: "accessor"; node: ts.PropertyAccessExpression; obj?: R; acc: Accessor; set?: C.Value };

// A getter or setter of a class in the program, reached by o.x or C.x: its
// property, and for a static one, the class's core name.
interface Accessor { sym: ts.Symbol; cls?: string }

type FunctionNode = ts.FunctionDeclaration | ts.FunctionExpression | ts.ArrowFunction | ts.MethodDeclaration
  | ts.ConstructorDeclaration | ts.GetAccessorDeclaration | ts.SetAccessorDeclaration;

// A method's receiver: the instance type, and the class's type parameters,
// which the method's function takes before its own.
interface Method { instance: ts.Type; self: C.Ty; classTparams: string[] }

export interface Ctx {
  checker: ts.TypeChecker; globals: Globals; types: Types; report: Report;
  prims: Map<string, PrimSig>;
  declaredParams: Map<string, C.Ty[]>;
  namespaceCells: Map<ts.Symbol, string>;
  globalVars: Map<ts.Symbol, string>;  // top-level variables functions read, or a module exports: cells
  defaults: Map<ts.Node, string>;  // export default <expression>: the cell main writes it to
  // For each translated function, how to get its original code, should it
  // be skipped later (skipDependents).
  originals: Map<string, () => C.Original>;
  // Classes skipped whole, which run as their original code, and why.
  wholeSkipped: Map<ts.Symbol, string>;
  // Classes declared inside a function that are translated as if declared
  // at the top level, as they use nothing of the function's.
  hoisted: Set<ts.ClassDeclaration>;
  // For each class whose root ancestor is a library class: the library
  // constructor that builds its instances. Cls%fields passes on the
  // arguments, as super%i.
  libraryCtors: Map<string, LibCtor>;
}

// A library constructor primitive, its type arguments, and its arguments
// with their types.
interface LibCtor { prim: string; targs: C.Ty[]; args: C.Value[]; params: C.Ty[] }

// How the program is written out: where tsc would write each file, and in
// which module format.
export interface Emit {
  out(file: ts.SourceFile): string;
  format(file: ts.SourceFile): "cjs" | "esm";
}

// A skipped function's original code, if it can run (original.ts), and the
// skip entry's note on it.
function withOriginal(ctx: Ctx, name: string, get: () => C.Original): C.Original | undefined {
  try {
    const o = get();
    ctx.report.runs.set(name, "runs its original code");
    return o;
  } catch (e) {
    if (!(e instanceof NoOriginal)) throw e;
    ctx.report.runs.set(name, `does not run: ${e.message}`);
    return undefined;
  }
}

// --- the program ------------------------------------------------------------------

export function translateProgram(program: ts.Program, report: Report, emit: Emit): C.Program {
  const checker = program.getTypeChecker();
  const globals = new Globals();
  const types = new Types(checker, globals);
  const files = program.getSourceFiles()
    .filter((f) => !f.isDeclarationFile && !program.isSourceFileFromExternalLibrary(f));

  // Name every top-level function first, so calls across files resolve. A
  // default-exported function without a name is default%<file>.
  for (const file of files)
    for (const s of file.statements)
      if (ts.isFunctionDeclaration(s) && s.body) globals.declare(s, s.name?.text ?? `default%${stem(file.fileName)}`, file.fileName);

  setDecoratorOptions(program.getCompilerOptions());
  const wholeSkipped = findWholeSkipped(files, checker, types);
  const globalVars = findGlobals(files, checker, globals, wholeSkipped);
  const hoisted = findHoisted(files, checker, types);
  const ctx: Ctx = { checker, globals, types, report, prims: new Map(), declaredParams: new Map(), namespaceCells: new Map(), globalVars, defaults: new Map(), originals: new Map(), wholeSkipped, hoisted, libraryCtors: new Map() };

  const cells: C.Decl[] = [];
  for (const [sym, name] of globalVars) {
    const decl = sym.valueDeclaration!;
    const src = { file: report.file(decl.getSourceFile().fileName), line: lineOf(decl) };
    // Undefined until main initializes it: a read before then fails its cast,
    // where JavaScript throws a ReferenceError. A type the core has no
    // counterpart for, such as symbol, is Top: translated code reading it
    // must cast what it reads, and original code still has the cell.
    let ty: C.Ty;
    try {
      ty = C.or([types.ty(checker.getTypeOfSymbol(sym)), C.undefinedTy]);
    } catch (e) {
      if (!(e instanceof Unsupported)) throw e;
      ty = C.top;
    }
    cells.push({ d: "global", name, ty, src });
  }

  // The original module initializer runs inside a function. Its local
  // namespaces must remain accessible to separately printed original
  // functions, even when an import of the same name supplies a type.
  // A runtime bridge only, never a typed namespace declaration.
  for (const file of files) for (const s of file.statements) {
    if (!ts.isModuleDeclaration(s) || !ts.isIdentifier(s.name) || !s.body || !ts.isModuleBlock(s.body) ||
        ts.getCombinedModifierFlags(s) & (ts.ModifierFlags.Ambient | ts.ModifierFlags.Export)) continue;
    const sym = checker.getSymbolAtLocation(s.name);
    if (!sym || !(sym.flags & ts.SymbolFlags.ValueModule) || ctx.namespaceCells.has(sym) ||
        sym.flags & (ts.SymbolFlags.Class | ts.SymbolFlags.Function | ts.SymbolFlags.Enum)) continue;
    const name = globals.declare(s, s.name.text + "%namespace", file.fileName);
    ctx.namespaceCells.set(sym, name);
    cells.push({ d: "global", name, ty: C.top, src: { file: report.file(file.fileName), line: lineOf(s) } });
  }

  // export default <expression> exports the value it has when the file's
  // top-level code runs: a cell that code writes.
  for (const file of files)
    for (const s of file.statements)
      if (ts.isExportAssignment(s) && !s.isExportEquals) {
        const name = globals.declare(s, `default%${stem(file.fileName)}`, file.fileName);
        try {
          cells.push({ d: "global", name, ty: C.or([types.ty(checker.getTypeAtLocation(s.expression)), C.undefinedTy]), src: { file: report.file(file.fileName), line: lineOf(s) } });
          ctx.defaults.set(s, name);
        } catch (e) {
          if (!(e instanceof Unsupported)) throw e;
        }
      }

  const funs: C.Decl[] = [];
  for (const file of files) {
    // A file with // @ts-nocheck was not checked by tsc, so the D7 gate says
    // nothing about it: every function in it is skipped.
    if (hasNoCheck(file)) {
      funs.push(...uncheckedFile(ctx, file));
      continue;
    }
    const top: ts.Statement[] = [];
    for (const c of hoisted) if (c.getSourceFile() === file) funs.push(...translateClass(ctx, c));
    for (const s of file.statements) {
      if (ts.isFunctionDeclaration(s)) {
        // Overload signatures and ambient declarations have no runtime body.
        if (s.body) funs.push(translateFunction(ctx, s));
      } else if (ts.isClassDeclaration(s)) {
        funs.push(...translateClass(ctx, s));
        // Its static fields are initialized when the declaration runs. A
        // class skipped whole initializes its own.
        const sym = s.name && checker.getSymbolAtLocation(s.name);
        if (!(sym && wholeSkipped.has(sym)) && s.members.some((m) => isStatic(m) && (ts.isPropertyDeclaration(m) || ts.isClassStaticBlockDeclaration(m)))) top.push(s);
      } else if (ts.isTypeAliasDeclaration(s) || ts.isInterfaceDeclaration(s) || ts.isImportDeclaration(s)
        || ts.isExportDeclaration(s) || ts.isEmptyStatement(s) || ts.isEnumDeclaration(s)) {
        // Types are translated where they are used, enum members are their
        // values, and imports resolve through tsc.
      } else {
        top.push(s);
      }
    }
    if (top.length > 0) funs.push(translateMain(ctx, file, top));
  }

  const prims: C.Decl[] = [...ctx.prims.keys()].sort().map((name) => {
    const p = ctx.prims.get(name)!;
    const d: C.Decl = { d: "prim", name, params: p.params, ret: p.ret };
    if (p.tparams?.length) d.tparams = p.tparams;
    if (p.rest) d.rest = p.rest;
    if (p.host) d.host = p.host;
    return d;
  });
  skipDependents(ctx, funs, [...prims, ...cells], report);
  dropDanglingOriginals(ctx, funs, cells);
  const modules = files.map((f) => moduleOf(ctx, f, files, emit, funs));
  return { decls: [...types.decls(), ...prims, ...cells, ...funs, ...modules] };
}

// An original that names something the output does not define cannot run.
function dropDanglingOriginals(ctx: Ctx, funs: C.Decl[], cells: C.Decl[]): void {
  const defined = new Set([...funs, ...cells].map((d) => d.d === "module" ? "" : d.name));
  for (const d of funs)
    if (d.d === "skipped" && d.original) {
      const missing = d.original.refs.find((r) => "name" in r && !defined.has(r.name));
      if (missing && "name" in missing) {
        delete d.original;
        ctx.report.runs.set(d.name, `does not run: it uses ${missing.name}, which the output does not define`);
      }
    }
}

// A source file as a module: where it is written, its format, what it loads
// in what order, and what it exports.
function moduleOf(ctx: Ctx, file: ts.SourceFile, files: readonly ts.SourceFile[], emit: Emit, funs: C.Decl[]): C.Module {
  const ch = ctx.checker;
  const rel = ctx.report.file(file.fileName);
  const main = ctx.globals.of(file);
  const out: C.Module = {
    d: "module", file: rel, root: ctx.report.root, out: ctx.report.file(emit.out(file)),
    format: ts.isExternalModule(file) ? emit.format(file) : "script",
    imports: [], exports: [],
  };
  if (main && funs.some((d) => d.d !== "module" && d.name === main)) out.main = main;
  if (out.format === "script") return out;
  // Where a module specifier leads: a program file, or a module outside the program.
  const target = (spec: ts.Expression): { file: string } | { module: string } | undefined => {
    if (!ts.isStringLiteral(spec)) return undefined;
    const sf = ch.getSymbolAtLocation(spec)?.valueDeclaration;
    if (sf && ts.isSourceFile(sf) && files.includes(sf)) return { file: ctx.report.file(sf.fileName) };
    return { module: spec.text };
  };
  // tsc drops an import whose bindings are used only as types.
  const uses = valueUses(ch, file);
  for (const s of file.statements) {
    if (ts.isImportDeclaration(s)) {
      const c = s.importClause;
      const bindings: ts.Identifier[] = [];
      if (c && !c.isTypeOnly) {
        if (c.name) bindings.push(c.name);
        if (c.namedBindings && ts.isNamespaceImport(c.namedBindings)) bindings.push(c.namedBindings.name);
        if (c.namedBindings && ts.isNamedImports(c.namedBindings))
          for (const el of c.namedBindings.elements) if (!el.isTypeOnly) bindings.push(el.name);
      }
      const kept = !c || bindings.some((b) => { const sym = ch.getSymbolAtLocation(b); return !!sym && uses.has(sym); });
      const t = kept && target(s.moduleSpecifier);
      if (t) out.imports.push(t);
    } else if (ts.isExportDeclaration(s) && s.moduleSpecifier && !s.isTypeOnly) {
      const t = target(s.moduleSpecifier);
      if (t) out.imports.push(t);
    }
  }
  const moduleSym = ch.getSymbolAtLocation(file);
  for (const e of moduleSym ? ch.getExportsOfModule(moduleSym) : []) {
    const x = exportOf(ctx, e, files);
    if (x) out.exports.push(x);
  }
  return out;
}

// The aliases a file uses as values, as an import keeps them.
function valueUses(ch: ts.TypeChecker, file: ts.SourceFile): Set<ts.Symbol> {
  const out = new Set<ts.Symbol>();
  const visit = (n: ts.Node): void => {
    if (ts.isImportDeclaration(n) || (ts.isTypeNode(n) && !ts.isExpressionWithTypeArguments(n))
      || ts.isInterfaceDeclaration(n) || ts.isTypeAliasDeclaration(n)) return;
    if (ts.isIdentifier(n)) {
      const sym = ts.isShorthandPropertyAssignment(n.parent) && n.parent.name === n ? ch.getShorthandAssignmentValueSymbol(n.parent)
        : ts.isExportSpecifier(n.parent) ? ch.getExportSpecifierLocalTargetSymbol(n.parent) : ch.getSymbolAtLocation(n);
      if (sym && sym.flags & ts.SymbolFlags.Alias) out.add(sym);
    }
    ts.forEachChild(n, visit);
  };
  visit(file);
  return out;
}

// What an exported name is in the output, if it is a value.
function exportOf(ctx: Ctx, e: ts.Symbol, files: readonly ts.SourceFile[]): C.Export | undefined {
  const ch = ctx.checker;
  const name = e.name;
  const spec = e.declarations?.[0];
  // export { x } from "pkg", from a module outside the program.
  if (spec && ts.isExportSpecifier(spec) && spec.parent.parent.moduleSpecifier) {
    const m = spec.parent.parent.moduleSpecifier;
    const sf = ts.isStringLiteral(m) ? ch.getSymbolAtLocation(m)?.valueDeclaration : undefined;
    if (ts.isStringLiteral(m) && !(sf && ts.isSourceFile(sf) && files.includes(sf)))
      return spec.isTypeOnly ? undefined : { name, value: { module: m.text, path: [(spec.propertyName ?? spec.name).text] } };
  }
  const sym = e.flags & ts.SymbolFlags.Alias ? ch.getAliasedSymbol(e) : e;
  if (!(sym.flags & ts.SymbolFlags.Value)) return undefined;
  // An overloaded function's implementation is its declaration with a body.
  const d = sym.declarations?.find((x) => ts.isFunctionDeclaration(x) && x.body) ?? sym.valueDeclaration ?? sym.declarations?.[0];
  if (!d || !files.includes(d.getSourceFile())) return undefined;
  if (ts.isExportAssignment(d)) {
    const cell = ctx.defaults.get(d);
    return cell ? { name, cell } : undefined;
  }
  if (ts.isFunctionDeclaration(d)) {
    const core = ctx.globals.of(d);
    return core ? { name, value: { name: core } } : undefined;
  }
  if (ts.isVariableDeclaration(d)) {
    const cell = ctx.globalVars.get(sym);
    return cell ? { name, cell } : undefined;
  }
  if (ts.isClassDeclaration(d)) return { name, class: ctx.globals.typeName(sym) };
  if (ts.isEnumDeclaration(d)) {
    const members: [string, number | string][] = [];
    for (const m of d.members) {
      const v = ch.getConstantValue(m);
      if (v === undefined || !ts.isIdentifier(m.name)) return undefined;
      members.push([m.name.text, v]);
    }
    return { name, enum: members };
  }
  return undefined;
}

// A function that uses a top-level name with no declaration, or one skipped
// without a signature, cannot be checked, so it is skipped too, keeping its
// own signature for its callers; and so on, until nothing changes. Then the
// report counts as translated only what the checker can check.
function skipDependents(ctx: Ctx, decls: C.Decl[], others: C.Decl[], report: Report): void {
  for (let changed = true; changed; ) {
    changed = false;
    const known = new Set<string>([...others, ...decls].filter((d) => d.d !== "module" && (d.d !== "skipped" || d.ty)).map((d) => (d as { name: string }).name));
    decls.forEach((d, i) => {
      if (d.d !== "fun") return;
      const missing = [...usedNames(d.lam)].find((x) => !known.has(x));
      if (!missing) return;
      const reason = `uses ${missing}, which was not translated`;
      const arrow: C.Ty = { t: "arrow", params: ctx.declaredParams.get(d.name) ?? d.lam.params.map((p) => p.ty), ret: d.lam.ret };
      const get = ctx.originals.get(d.name);
      const original = get && withOriginal(ctx, d.name, get);
      decls[i] = { d: "skipped", name: d.name, ty: d.lam.tparams?.length ? { t: "forall", vars: d.lam.tparams, body: arrow } : arrow, reason, src: d.src };
      if (original) decls[i] = { ...decls[i], original } as C.Decl;
      report.translated = report.translated.filter((n) => n !== d.name);
      report.skips.push({ name: d.name, src: `${d.src.file}:${d.src.line}`, reason });
      changed = true;
    });
  }
}

// The variables a function uses that none of its own binders bind. Binders
// are collected for the whole function, as the translation's names in one
// function are distinct.
function usedNames(l: C.Lam, onlyRead?: Set<string>): Set<string> {
  const bound = new Set<string>(), used = new Set<string>();
  const pat = (p: C.Pattern): void => {
    if (p.p === "var" || p.p === "typed") bound.add(p.x);
    else if (p.p === "fields") p.fields.forEach((f) => pat(f.p));
  };
  const val = (v: C.Value): void => {
    if (v.v === "var") { used.add(v.x); onlyRead?.delete(v.x); }
    else if (v.v === "lam") lam(v);
  };
  const lam = (m: C.Lam): void => {
    m.params.forEach((p) => bound.add(p.x));
    expr(m.body);
  };
  const expr = (e: C.Expr): void => {
    switch (e.e) {
      case "val": return val(e.v);
      case "app": val(e.f); e.args.forEach(val); return;
      case "let": case "leto": bound.add(e.x); expr(e.rhs); expr(e.body); return;
      case "letrec": e.binds.forEach((b) => { bound.add(b.x); lam(b.lam); }); expr(e.body); return;
      case "new": e.fields.forEach((f) => val(f.v)); return;
      case "newWith": used.add(e.prim); e.args.forEach(val); e.fields.forEach((f) => val(f.v)); return;
      case "read":
        if (e.v.v === "var") used.add(e.v.x);
        else val(e.v);
        return;
      case "cast": case "poly": case "tapp": case "raise": return val(e.v);
      case "write": val(e.v); val(e.rhs); return;
      case "match": val(e.v); e.arms.forEach((a) => { pat(a.p); expr(a.body); }); return;
    }
  };
  lam(l);
  return new Set([...used].filter((x) => !bound.has(x)));
}

// The top-level variables some function reads or writes. Those become global
// cells; the rest stay locals of the file's main function.
function findGlobals(files: readonly ts.SourceFile[], checker: ts.TypeChecker, globals: Globals, wholeSkipped: Map<ts.Symbol, string>): Map<ts.Symbol, string> {
  const top = new Map<ts.Symbol, ts.VariableDeclaration>();
  for (const file of files)
    for (const s of file.statements)
      if (ts.isVariableStatement(s))
        for (const d of s.declarationList.declarations)
          if (ts.isIdentifier(d.name)) {
            const sym = checker.getSymbolAtLocation(d.name);
            if (sym) top.set(sym, d);
          }
  const used = new Set<ts.Symbol>();
  const visit = (n: ts.Node, inFunction: boolean): void => {
    const inside = inFunction || isFunctionNode(n);
    if (inside && ts.isIdentifier(n)) {
      let sym = checker.getSymbolAtLocation(n);
      if (sym && sym.flags & ts.SymbolFlags.Alias) sym = checker.getAliasedSymbol(sym);
      if (sym && top.has(sym)) used.add(sym);
    }
    ts.forEachChild(n, (c) => visit(c, inside));
  };
  for (const file of files) visit(file, false);
  // A variable a module exports is read from outside it: a cell too.
  for (const file of files) {
    const m = checker.getSymbolAtLocation(file);
    for (const e of m ? checker.getExportsOfModule(m) : []) {
      const sym = e.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(e) : e;
      if (top.has(sym)) used.add(sym);
    }
  }
  const out = new Map<ts.Symbol, string>();
  for (const sym of used) {
    const d = top.get(sym)!;
    out.set(sym, globals.declare(d, (d.name as ts.Identifier).text, d.getSourceFile().fileName));
  }
  // A class's static field is a global too, C%static%f: one cell, which the
  // class declaration initializes where it runs in the file's main. A class
  // skipped whole keeps its own.
  for (const file of files)
    for (const s of file.statements)
      if (ts.isClassDeclaration(s) && s.name && !wholeSkipped.has(checker.getSymbolAtLocation(s.name)!))
        for (const m of s.members)
          if (ts.isPropertyDeclaration(m) && isStatic(m) && memberName(m.name) !== undefined) {
            const sym = checker.getSymbolAtLocation(m.name);
            if (sym) out.set(sym, globals.declare(m, `${s.name.text}%static%${memberName(m.name)}`, file.fileName));
          }
  return out;
}

// Whether a signature's last parameter is a rest parameter.
function hasRest(sig: ts.Signature): boolean {
  const d = sig.parameters.at(-1)?.valueDeclaration;
  return !!d && ts.isParameter(d) && !!d.dotDotDotToken;
}

function isStatic(m: ts.ClassElement): boolean {
  return !!(ts.getCombinedModifierFlags(m as ts.Declaration) & ts.ModifierFlags.Static);
}

function translateFunction(ctx: Ctx, decl: ts.FunctionDeclaration): C.Decl {
  const file = decl.getSourceFile();
  const src = { file: ctx.report.file(file.fileName), line: lineOf(decl) };
  const name = ctx.globals.declare(decl, decl.name?.text ?? `default%${stem(file.fileName)}`, file.fileName);
  ctx.originals.set(name, () => originalFunction(ctx, decl));
  try {
    suppressed(decl);
    const translator = new FunctionTranslator(ctx, decl);
    const lam = translator.lam(new Env());
    // skipDependents may later discard the body. Its original signature
    // must then be used, since inferred views require a checked body.
    if (translator.hasReadView()) ctx.declaredParams.set(name, lam.params.map((p, i) =>
      translator.originalParam(decl.parameters[i]) ?? p.ty));
    // An open record parameter used solely as the receiver of Read needs
    // no write capability. Inspect nested functions too. Aliasing, passing,
    // matching, returning or writing the receiver rules out this proposal.
    // Keep named predicates and all nested slot types unchanged.
    const views = new Set(lam.params.filter(p => p.ty.t === "and" &&
      p.ty.args.some(a => a.t === "row" && a.open && a.fields.some(f => f.mode === "mut"))).map(p => p.x));
    if (views.size) {
      if (!ctx.declaredParams.has(name)) ctx.declaredParams.set(name, lam.params.map(p => p.ty));
      usedNames(lam, views);
      for (const p of lam.params) if (views.has(p.x) && p.ty.t === "and") {
        p.ty = C.and(p.ty.args.map(a => a.t !== "row" || !a.open ? a : { ...a,
          fields: a.fields.map(f => f.mode === "mut" ? { ...f, mode: "ro" } : f) }));
      }
    }
    ctx.report.translated.push(name);
    return { d: "fun", name, lam, src };
  } catch (e) {
    if (!(e instanceof Unsupported)) throw e;
    const sig = ctx.checker.getSignatureFromDeclaration(decl)!;
    let ty: C.Ty | undefined;
    try { ty = ctx.types.signature(sig); } catch { ty = undefined; }
    const reason = e.node ? `${e.construct} (line ${lineOf(e.node)})` : e.construct;
    ctx.report.skips.push({ name, src: ctx.report.where(decl), reason });
    const original = withOriginal(ctx, name, () => originalFunction(ctx, decl));
    return { d: "skipped", name, ...(ty ? { ty } : {}), reason, src, ...(original ? { original } : {}) };
  }
}

// A file's top-level statements, wrapped in a function main%<file>.
function translateMain(ctx: Ctx, file: ts.SourceFile, body: ts.Statement[]): C.Decl {
  const name = ctx.globals.declare(file, `main%${stem(file.fileName)}`, file.fileName);
  const src = { file: ctx.report.file(file.fileName), line: lineOf(body[0]) };
  ctx.originals.set(name, () => originalMain(ctx, body, ctx.defaults));
  try {
    for (const s of body) suppressed(s);
    const lam = new FunctionTranslator(ctx, body).lam(new Env());
    ctx.report.translated.push(name);
    return { d: "fun", name, lam, src };
  } catch (e) {
    if (!(e instanceof Unsupported)) throw e;
    const reason = e.node ? `${e.construct} (line ${lineOf(e.node)})` : e.construct;
    ctx.report.skips.push({ name, src: ctx.report.where(body[0]), reason });
    const original = withOriginal(ctx, name, () => originalMain(ctx, body, ctx.defaults));
    return { d: "skipped", name, ty: { t: "arrow", params: [], ret: C.undefinedTy }, reason, src, ...(original ? { original } : {}) };
  }
}

// A class (main_named App. C.4): each method a function taking the instance
// first, Cls%m(this, ...); Cls%fields computing the field values from the
// constructor's arguments; and Cls%new building the instance row from them.
function translateClass(ctx: Ctx, decl: ts.ClassDeclaration): C.Decl[] {
  const ch = ctx.checker;
  const file = decl.getSourceFile();
  const src = (n: ts.Node) => ({ file: ctx.report.file(file.fileName), line: lineOf(n) });
  if (!decl.name) return [{ d: "skipped", name: ctx.globals.declare(decl, "%anonymous", decl.getSourceFile().fileName), reason: "class without a name", src: src(decl) }];
  const sym = ch.getSymbolAtLocation(decl.name)!;
  const whole = ctx.wholeSkipped.get(sym);
  if (whole !== undefined) return skippedClass(ctx, decl, whole);
  const instance = ch.getDeclaredTypeOfSymbol(sym);
  const skip = (name: string, node: ts.Node, e: Unsupported): C.Decl => {
    const reason = e.node ? `${e.construct} (line ${lineOf(e.node)})` : e.construct;
    ctx.report.skips.push({ name, src: ctx.report.where(node), reason });
    return { d: "skipped", name, reason, src: src(node) };
  };
  let self: C.Ty;
  try {
    self = ctx.types.ty(instance);
  } catch (e) {
    if (!(e instanceof Unsupported)) throw e;
    return [skip(decl.name.text, decl, e)];
  }
  const cls = ctx.globals.typeName(sym);
  const classTparams = decl.typeParameters?.map((p) => p.name.text) ?? [];
  const method: Method = { instance, self, classTparams };
  const out: C.Decl[] = [classDecl(ctx, decl, instance, cls)];
  const fresh = new Fresh();
  for (const m of decl.members) {
    if (!(ts.isMethodDeclaration(m) || ts.isGetAccessor(m) || ts.isSetAccessor(m)) || !m.body || memberName(m.name) === undefined) continue;
    const isStatic = !!(ts.getCombinedModifierFlags(m) & ts.ModifierFlags.Static);
    // A getter or setter of x is the function Cls%get%x or Cls%set%x.
    const own = memberName(m.name)!;
    const member = ts.isGetAccessor(m) ? `get%${own}` : ts.isSetAccessor(m) ? `set%${own}` : own;
    const name = isStatic ? `${cls}%static%${member}` : `${cls}%${member}`;
    ctx.originals.set(name, () => originalMethod(ctx, m));
    try {
      suppressed(m);
      const ft = new FunctionTranslator(ctx, m, new Fresh(), isStatic ? undefined : method);
      if (isStatic) ft.staticThis = sym;
      const lam = ft.lam(new Env());
      ctx.report.translated.push(name);
      out.push({ d: "fun", name, lam, src: src(m) });
    } catch (e) {
      if (!(e instanceof Unsupported)) throw e;
      const d = skip(name, m, e);
      const original = withOriginal(ctx, name, () => originalMethod(ctx, m));
      // Its original code runs at its signature, the instance first, so
      // the class's other functions can still call it.
      let ty: C.Ty | undefined;
      try {
        const sig = ch.getSignatureFromDeclaration(m);
        const st = sig && ctx.types.withThis(self, () => ctx.types.signature(sig));
        const arrow = st?.t === "forall" ? st.body : st;
        if (st && arrow?.t === "arrow") {
          const full: C.Ty = isStatic ? arrow : { t: "arrow", params: [self, ...arrow.params], ret: arrow.ret };
          const vars = [...(isStatic ? [] : classTparams), ...(st.t === "forall" ? st.vars : [])];
          ty = vars.length ? { t: "forall", vars, body: full } : full;
        }
      } catch (e2) {
        if (!(e2 instanceof Unsupported)) throw e2;
      }
      out.push(original ? { ...d, ...(ty ? { ty } : {}), original } as C.Decl : d);
    }
  }
  const ctor = decl.members.find(ts.isConstructorDeclaration);
  try {
    for (const m of decl.members) if (!ts.isMethodDeclaration(m)) suppressed(m);
    const t = new FunctionTranslator(ctx, ctor ?? [], fresh, undefined);
    const fields = t.fieldsLam(decl, ctor, method);
    const init = t.init && new FunctionTranslator(ctx, ctor!, fresh, method).initLam(t.init, method);
    out.push({ d: "fun", name: `${cls}%fields`, lam: fields, src: src(ctor ?? decl) });
    ctx.report.translated.push(`${cls}%fields`);
    if (init) {
      out.push({ d: "fun", name: `${cls}%init`, lam: init, src: src(ctor!) });
      ctx.report.translated.push(`${cls}%init`);
    }
    if (!(ts.getCombinedModifierFlags(decl) & ts.ModifierFlags.Abstract)) {
      out.push({ d: "fun", name: `${cls}%new`, lam: t.newLam(decl, method, fields, t.init?.carried), src: src(ctor ?? decl) });
      ctx.report.translated.push(`${cls}%new`);
    }
  } catch (e) {
    if (!(e instanceof Unsupported)) throw e;
    const name = `${cls}%new`;
    const d = skip(name, ctor ?? decl, e);
    if (ts.getCombinedModifierFlags(decl) & ts.ModifierFlags.Abstract) {
      out.push(d);
    } else {
      // Its original code builds the instance, so callers keep the
      // constructor's signature, trusted as any skipped function's is.
      let ty: C.Ty | undefined;
      try {
        const sig = ch.getSignaturesOfType(ch.getTypeOfSymbol(sym), ts.SignatureKind.Construct)[0];
        ty = sig && ctx.types.signature(sig);
      } catch (e2) {
        if (!(e2 instanceof Unsupported)) throw e2;
      }
      let methods: string[] = [];
      try { methods = classMembers(decl).filter((m) => m.method).map((m) => m.name); } catch { methods = []; }
      const original = withOriginal(ctx, name, () => originalConstructor(ctx, decl, cls, methods));
      out.push({ ...d, ...(ty && original ? { ty } : {}), ...(original ? { original } : {}) } as C.Decl);
    }
  }
  return out;
}

// The classes skipped whole, and why: a decorator, which runs code when the
// class is declared and may replace the class or its members; a file tsc
// does not check; or an instance type the core has no counterpart for.
function findWholeSkipped(files: readonly ts.SourceFile[], checker: ts.TypeChecker, types: Types): Map<ts.Symbol, string> {
  const out = new Map<ts.Symbol, string>();
  const decorated = (n: ts.Node) => ts.canHaveDecorators(n) && (ts.getDecorators(n)?.length ?? 0) > 0;
  for (const file of files)
    for (const decl of file.statements) {
      if (!ts.isClassDeclaration(decl) || !decl.name) continue;
      const sym = checker.getSymbolAtLocation(decl.name);
      if (!sym) continue;
      const member = decl.members.find((m) => decorated(m) || (ts.isMethodDeclaration(m) || ts.isConstructorDeclaration(m)) && m.parameters.some(decorated));
      if (hasNoCheck(file)) out.set(sym, "in a file with // @ts-nocheck, which tsc does not check");
      else if (decorated(decl) || member) out.set(sym, `a decorator (line ${lineOf(member ?? decl)})`);
      else
        try {
          types.ty(checker.getDeclaredTypeOfSymbol(sym));
        } catch (e) {
          if (!(e instanceof Unsupported)) throw e;
          out.set(sym, e.node ? `${e.construct} (line ${lineOf(e.node)})` : e.construct);
        }
    }
  return out;
}

// The classes declared inside a function that can be translated as if
// declared at the top level: named, undecorated, with no static fields or
// blocks, with an instance type the core has, and using no name the function
// declares. (Each run of the function makes a new class in JavaScript; here
// they are one class.)
function findHoisted(files: readonly ts.SourceFile[], checker: ts.TypeChecker, types: Types): Set<ts.ClassDeclaration> {
  const out = new Set<ts.ClassDeclaration>();
  const decorated = (n: ts.Node) => ts.canHaveDecorators(n) && (ts.getDecorators(n)?.length ?? 0) > 0;
  const within = (d: ts.Node, n: ts.Node) => d.getSourceFile() === n.getSourceFile() && d.pos >= n.pos && d.end <= n.end;
  const consider = (c: ts.ClassDeclaration, fn: ts.Node) => {
    if (!c.name || decorated(c) || c.members.some((m) => decorated(m) || (isStatic(m) && !ts.isMethodDeclaration(m)))) return;
    let captures = false;
    const visit = (n: ts.Node): void => {
      if (captures) return;
      if (ts.isIdentifier(n)) {
        const sym = checker.getSymbolAtLocation(n);
        const d = sym?.valueDeclaration ?? sym?.declarations?.[0];
        if (d && within(d, fn) && !within(d, c)) captures = true;
      }
      ts.forEachChild(n, visit);
    };
    ts.forEachChild(c, visit);
    if (captures) return;
    try {
      types.ty(checker.getDeclaredTypeOfSymbol(checker.getSymbolAtLocation(c.name)!));
    } catch (e) {
      if (!(e instanceof Unsupported)) throw e;
      return;
    }
    out.add(c);
  };
  const walk = (n: ts.Node, fn: ts.Node | undefined): void => {
    if (fn && ts.isClassDeclaration(n)) consider(n, fn);
    const outer = fn ?? (isFunctionNode(n) ? n : undefined);
    ts.forEachChild(n, (c) => walk(c, outer));
  };
  for (const f of files) walk(f, undefined);
  return out;
}

// A class skipped whole: the class itself as its original code; its
// constructor function, which builds an instance with new and gives it the
// core's brand and method slots, at the constructor's signature when the
// core has one; and its static methods, the class's own.
function skippedClass(ctx: Ctx, decl: ts.ClassDeclaration, reason: string): C.Decl[] {
  const ch = ctx.checker;
  const sym = ch.getSymbolAtLocation(decl.name!)!;
  const cls = ctx.globals.typeName(sym);
  const src = { file: ctx.report.file(decl.getSourceFile().fileName), line: lineOf(decl) };
  const out: C.Decl[] = [];
  ctx.report.skips.push({ name: decl.name!.text, src: ctx.report.where(decl), reason });
  const klass = classDecl(ctx, decl, ch.getDeclaredTypeOfSymbol(sym), cls);
  const original = withOriginal(ctx, decl.name!.text, () => originalClass(ctx, decl));
  if (!original) return [{ d: "skipped", name: decl.name!.text, reason, src }];
  out.push({ ...klass, original });
  const methods = ch.getPropertiesOfType(ch.getDeclaredTypeOfSymbol(sym)).filter((p) => p.flags & ts.SymbolFlags.Method).map((p) => p.name);
  let ty: C.Ty | undefined;
  try {
    const sig = ch.getSignaturesOfType(ch.getTypeOfSymbol(sym), ts.SignatureKind.Construct)[0];
    ty = sig && ctx.types.signature(sig);
  } catch (e) {
    if (!(e instanceof Unsupported)) throw e;
  }
  if (!(ts.getCombinedModifierFlags(decl) & ts.ModifierFlags.Abstract))
    out.push({ d: "skipped", name: `${cls}%new`, ...(ty ? { ty } : {}), reason, src, original: originalClassNew(ctx, cls, methods, accessors(ch, sym, ts.SymbolFlags.GetAccessor), accessors(ch, sym, ts.SymbolFlags.SetAccessor)) });
  for (const m of decl.members)
    if (ts.isMethodDeclaration(m) && isStatic(m) && ts.isIdentifier(m.name) && m.body) {
      const name = `${cls}%static%${m.name.text}`;
      let mty: C.Ty | undefined;
      try {
        const sig = ch.getSignatureFromDeclaration(m);
        mty = sig && ctx.types.signature(sig);
      } catch (e) {
        if (!(e instanceof Unsupported)) throw e;
      }
      out.push({ d: "skipped", name, ...(mty ? { ty: mty } : {}), reason, src: { ...src, line: lineOf(m) }, original: originalStatic(ctx, cls, m.name.text) });
    }
  return out;
}

// The class itself, for the backend: its parent, and its instances' keys
// that are not data.
function classDecl(ctx: Ctx, decl: ts.ClassDeclaration, instance: ts.Type, cls: string): C.Class {
  const ch = ctx.checker;
  const out: C.Class = { d: "class", name: cls, src: { file: ctx.report.file(decl.getSourceFile().fileName), line: lineOf(decl) } };
  const base = ch.getBaseTypes(instance as ts.InterfaceType)[0];
  if (base) {
    const b = ((base as ts.TypeReference).target ?? base).symbol;
    out.parent = fromLibrary(b) ? { library: b.name } : { class: ctx.globals.typeName(b) };
  }
  const props = ch.getPropertiesOfType(instance);
  const hidden = [
    ...props.filter((p) => p.flags & ts.SymbolFlags.Method || p.name.startsWith("#")).map((p) => p.name),
    ...props.filter((p) => p.flags & ts.SymbolFlags.GetAccessor).map((p) => `get%${p.name}`),
    ...props.filter((p) => p.flags & ts.SymbolFlags.SetAccessor).map((p) => `set%${p.name}`),
  ];
  if (hidden.length) out.hidden = hidden;
  // Its own getters and setters, which its printed class has for code
  // outside the core.
  const own = (get: boolean) => decl.members.filter((m) => (get ? ts.isGetAccessor(m) : ts.isSetAccessor(m)) && !isStatic(m) && !!m.name && ts.isIdentifier(m.name))
    .map((m) => (m.name as ts.Identifier).text);
  if (own(true).length) out.getters = own(true);
  if (own(false).length) out.setters = own(false);
  return out;
}

// An instance of a class with a getter or setter x, used at an object type
// that is not one of the class's own and has a field x. Its slot is get%x,
// not x, so the checker would refuse it, and the whole program with it;
// refusing here skips only the function.
function refuseGetterAsField(ch: ts.TypeChecker, decl: ts.Type[], expected: ts.Type): void {
  const classOf = (t: ts.Type) => {
    const sym = ((t as ts.TypeReference).target ?? t).symbol;
    const d = sym?.declarations?.find(ts.isClassDeclaration);
    return d && !d.getSourceFile().isDeclarationFile ? sym : undefined;
  };
  for (const m of decl) {
    const cls = classOf(m);
    if (!cls) continue;
    const accessors = ch.getPropertiesOfType(m).filter((p) => p.flags & (ts.SymbolFlags.GetAccessor | ts.SymbolFlags.SetAccessor));
    if (!accessors.length) continue;
    const chain = classChain(ch, m).map((c) => c.symbol);
    for (const e of members(expected)) {
      if (!(e.flags & ts.TypeFlags.Object)) continue;
      const ec = classOf(e);
      if (ec && chain.includes(ec)) continue;
      const hit = accessors.find((a) => ch.getPropertyOfType(e, a.name));
      if (hit) throw new Unsupported(`an instance with a getter or setter ${hit.name} used as a type with a field ${hit.name}`);
    }
  }
}

// The names of a class's instance getters or setters, own and inherited.
function accessors(ch: ts.TypeChecker, cls: ts.Symbol, flag: ts.SymbolFlags): string[] {
  return ch.getPropertiesOfType(ch.getDeclaredTypeOfSymbol(cls)).filter((p) => p.flags & flag).map((p) => p.name);
}

// Whether a file opts out of type checking with // @ts-nocheck before its
// first statement.
function hasNoCheck(file: ts.SourceFile): boolean {
  const head = file.text.slice(0, file.statements[0]?.getStart() ?? file.text.length);
  return /@ts-nocheck/.test(head);
}

// Every function, class, and top-level statement of an unchecked file, skipped.
function uncheckedFile(ctx: Ctx, file: ts.SourceFile): C.Decl[] {
  const reason = "in a file with // @ts-nocheck, which tsc does not check";
  const out: C.Decl[] = [];
  const skip = (name: string, node: ts.Node, get?: () => C.Original) => {
    ctx.report.skips.push({ name, src: ctx.report.where(node), reason });
    const original = get && withOriginal(ctx, name, get);
    out.push({ d: "skipped", name, reason, src: { file: ctx.report.file(file.fileName), line: lineOf(node) }, ...(original ? { original } : {}) });
  };
  const top: ts.Statement[] = [];
  for (const s of file.statements) {
    if (ts.isFunctionDeclaration(s) && s.body) skip(ctx.globals.declare(s, s.name?.text ?? `default%${stem(file.fileName)}`, file.fileName), s, () => originalFunction(ctx, s));
    else if (ts.isClassDeclaration(s) && s.name) out.push(...skippedClass(ctx, s, reason));
    else if (!(ts.isTypeAliasDeclaration(s) || ts.isInterfaceDeclaration(s) || ts.isImportDeclaration(s)
      || ts.isExportDeclaration(s) || ts.isEmptyStatement(s) || ts.isEnumDeclaration(s) || ts.isFunctionDeclaration(s))) top.push(s);
  }
  if (top.length > 0) skip(ctx.globals.declare(file, `main%${stem(file.fileName)}`, file.fileName), file.statements[0], () => originalMain(ctx, top, ctx.defaults));
  return out;
}

// A // @ts-ignore or // @ts-expect-error comment switches off tsc's check of
// the next line, so the D7 gate says nothing about it: refused.
function suppressed(node: ts.Node): void {
  if (/@ts-(ignore|expect-error)/.test(node.getFullText())) throw new Unsupported("a @ts-ignore or @ts-expect-error comment", node);
}

function lineOf(node: ts.Node): number {
  const sf = node.getSourceFile();
  return sf.getLineAndCharacterOfPosition(node.getStart()).line + 1;
}

// --- one function --------------------------------------------------------------------

class FunctionTranslator {
  private checker: ts.TypeChecker;
  private types: Types;
  private retTs: ts.Type;
  private retTy: C.Ty;
  // The result type of a local function this code builds: a join, a loop, the
  // rest of a block. It is retTy, except inside a try block, whose code ends
  // in undefined or a tracked exception.
  private resultTy: C.Ty;
  private cells: Set<ts.Symbol>;
  private readArrays = new Map<ts.Symbol, C.Ty>();
  hasReadView(): boolean { return this.readArrays.size > 0; }
  originalParam(p: ts.ParameterDeclaration): C.Ty | undefined {
    const sym = ts.isIdentifier(p.name) && this.checker.getSymbolAtLocation(p.name);
    return sym && this.readArrays.has(sym) ? this.types.ty(this.checker.getTypeOfSymbol(sym)) : undefined;
  }
  private cellViews = new Map<ts.Symbol, C.Ty>();
  private leafFields = new Map<ts.ObjectLiteralExpression, Set<string>>();
  // Locals declared without an initializer: undefined until assigned.
  private uninit = new Set<ts.Symbol>();
  // The core name and type of this, inside a method or an arrow within one.
  private thisBinding?: { core: string; ts: ts.Type };
  // While translating a constructor before the instance exists: each this.f
  // is a local of the field's symbol.
  private ctorFields = false;
  // In a static method, static block, or static field initializer: the
  // class, which this is there.
  staticThis?: ts.Symbol;
  // The constructor's statements that run on the instance, if any (fieldsLam).
  init?: { stmts: ts.Statement[]; carried: ts.Symbol[] };
  // While translating an optional chain, a?.b.c: the base already tested
  // non-nullish, the ?. points already handled, and the chains being
  // translated plainly.
  private override = new Map<ts.Node, R>();
  private plainChain = new Set<ts.Node>();
  private chainDone = new Set<ts.Node>();

  // [node] is a function, or a file's top-level statements. A closure gets a
  // translator of its own, sharing [fresh] so names never repeat. [method]
  // makes [node] a method, whose function takes the instance first.
  constructor(private ctx: Ctx, private node: FunctionNode | ts.Statement[], private fresh = new Fresh(),
    private method?: Method, inheritedThis?: { core: string; ts: ts.Type }) {
    this.checker = ctx.checker;
    this.types = ctx.types;
    this.thisBinding = inheritedThis;
    if (Array.isArray(node)) {
      this.retTs = this.checker.getVoidType();
    } else {
      const sig = this.checker.getSignatureFromDeclaration(node);
      if (!sig) throw new Unsupported("function without a signature", node);
      this.retTs = this.checker.getReturnTypeOfSignature(sig);
      // A contextually typed literal may be constructed with immutable
      // fields. Its widened inferred type would promise writable fields.
      if ((ts.isArrowFunction(node) || ts.isFunctionExpression(node)) && !node.type) {
        const last = ts.isBlock(node.body) ? node.body.statements.at(-1) : node.body;
        const result = last && (ts.isReturnStatement(last) ? last.expression : ts.isExpression(last) ? last : undefined);
        const literal = result && skipParens(result);
        if (literal && ts.isObjectLiteralExpression(literal) && this.checker.getContextualType(literal)) {
          const built = this.constructionType(literal);
          if (this.checker.isTypeAssignableTo(this.retTs, built)) this.retTs = built;
        }
      }
    }
    this.retTy = this.inClass(() => this.types.ty(this.retTs));
    this.resultTy = this.retTy;
    this.cells = cellsOf(node, this.checker);
    if (this.cells.size && !Array.isArray(node) && node.body) this.inferLeafCells(node.body);
  }

  // A captured optional reference may only ever hold one locally allocated
  // leaf (or undefined). Propose a smaller *invariant* for both allocations.
  // This is only annotation inference. Core checks all stores, including
  // stores through aliases, and every use of the proposed row as usual.
  private inferLeafCells(body: ts.Node): void {
    const ch = this.checker;
    for (const cell of this.cells) {
      const decl = cell.valueDeclaration;
      if (!decl || !ts.isVariableDeclaration(decl) || !decl.type || !decl.initializer ||
          !(ch.getTypeAtLocation(decl.initializer).flags & ts.TypeFlags.Undefined)) continue;
      const tsTypes = members(ch.getTypeOfSymbol(cell));
      const target = tsTypes.find(t => t.flags & ts.TypeFlags.Object);
      if (!target || tsTypes.length !== 2 || !tsTypes.some(t => t.flags & ts.TypeFlags.Undefined)) continue;
      const stores = new Set<ts.Symbol>();
      const writes = new Map<ts.Symbol, Set<string>>();
      let unsafe = false;
      const visit = (n: ts.Node): void => {
        if (ts.isBinaryExpression(n) && isAssignmentOp(n.operatorToken.kind)) {
          const lhs = skipParens(n.left);
          if (ts.isIdentifier(lhs) && ch.getSymbolAtLocation(lhs) === cell &&
              !(ch.getTypeAtLocation(n.right).flags & ts.TypeFlags.Undefined)) {
            const rhs = ts.isIdentifier(n.right) && ch.getSymbolAtLocation(n.right);
            if (rhs) stores.add(rhs); else unsafe = true;
          }
          if (ts.isPropertyAccessExpression(lhs) && ts.isIdentifier(lhs.expression)) {
            const obj = ch.getSymbolAtLocation(lhs.expression);
            if (obj) {
              if (!writes.has(obj)) writes.set(obj, new Set());
              writes.get(obj)!.add(lhs.name.text);
            }
          }
        }
        ts.forEachChild(n, visit);
      };
      visit(body);
      if (unsafe || stores.size !== 1) continue;
      const [obj] = stores;
      const d = obj.valueDeclaration;
      if (!d || !ts.isVariableDeclaration(d) || !ts.isVariableDeclarationList(d.parent) ||
          !(d.parent.flags & ts.NodeFlags.Const) || !d.initializer || !ts.isObjectLiteralExpression(d.initializer) ||
          ch.getTypeOfSymbol(obj) !== target) continue;
      const literal = d.initializer;
      const absent = new Set<string>();
      const props = ch.getPropertiesOfType(target);
      for (const p of props) {
        if (!(p.flags & ts.SymbolFlags.Optional) || writes.get(obj)?.has(p.name) || writes.get(cell)?.has(p.name)) continue;
        const recursive = members(ch.getTypeOfSymbol(p)).some(t => t === target ||
          (ch.isArrayType(t) && ch.getTypeArguments(t as ts.TypeReference)[0] === target));
        if (!recursive) continue;
        const field = literal.properties.find(f => f.name && f.name.getText() === p.name);
        if (!field || (ts.isPropertyAssignment(field) && ch.getTypeAtLocation(field.initializer).flags & ts.TypeFlags.Undefined))
          absent.add(p.name);
      }
      if (!absent.size) continue;
      const fields = props.map(p => ({ key: C.name(p.name), mode: fieldMode(p),
        ty: absent.has(p.name) ? C.undefinedTy : this.types.ty(ch.getTypeOfSymbol(p)) }));
      this.cellViews.set(cell, C.or([C.undefinedTy, C.and([C.anon, { t: "row", open: true, fields }])]));
      this.leafFields.set(literal, absent);
    }
  }

  // Inside a class, the type this stands for the instance.
  private inClass<T>(f: () => T): T {
    return this.method ? this.types.withThis(this.method.self, f) : f();
  }

  lam(outer: Env): C.Lam {
    return this.inClass(() => this.lamBody(outer));
  }

  private lamBody(outer: Env): C.Lam {
    const node = this.node;
    const env = outer.clone();
    // A function runs later than it is built, after writes this code cannot
    // see, so no snapshot carries into it.
    env.snaps = [];
    const seq = new Seq(this.fresh);
    const end: Cont = { run: () => C.val(C.undef), cheap: true, end: true };
    if (Array.isArray(node)) {
      this.hoistVars(node, env, seq);
      return { v: "lam", params: [], ret: this.retTy, body: seq.done(this.block(node, 0, env, end, {})) };
    }
    // The core cannot suspend a function. (Its original code still runs.)
    if (ts.canHaveModifiers(node) && ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword))
      throw new Unsupported("an async function", node);
    if (!ts.isConstructorDeclaration(node) && node.asteriskToken) throw new Unsupported("a generator", node);
    if (!this.method && !this.thisBinding && !this.staticThis && usesThis(node)) throw new Unsupported("this outside a class method", node);
    // A contextually typed arrow can introduce binders without writing <T>.
    // With no value parameters tsc may put them on the contextual signature only.
    const tparams = [...(this.method?.classTparams ?? []), ...(node.typeParameters?.map((p) => p.name.text) ?? [])];
    if (!node.typeParameters && (ts.isArrowFunction(node) || ts.isFunctionExpression(node))) {
      const signature = this.checker.getSignatureFromDeclaration(node);
      const contextual = this.checker.getContextualType(node)?.getCallSignatures();
      const inferred = signature?.typeParameters ?? (contextual?.length === 1 ? contextual[0].typeParameters : undefined);
      if (inferred) tparams.push(...inferred.map((p) => p.symbol.name));
    }
    const params: { x: string; ty: C.Ty }[] = [];
    if (this.method) {
      const x = this.fresh.local("this");
      this.thisBinding = { core: x, ts: this.method.instance };
      params.push({ x, ty: this.method.self });
    }
    params.push(...node.parameters.map((p) => this.param(p, env, seq)));
    if (node.body) this.hoistVars([node.body], env, seq);
    let body: C.Expr;
    if (!node.body) throw new Unsupported("function without a body", node);
    if (ts.isBlock(node.body)) {
      body = this.block(node.body.statements, 0, env, end, {});
    } else {
      const s = new Seq(this.fresh);
      const r = this.expr(node.body, env, s);
      body = s.done(C.val(this.use(r, this.retTs, s)));
    }
    const lam: C.Lam = { v: "lam", params, ret: this.retTy, body: seq.done(body) };
    if (tparams.length) lam.tparams = tparams;
    if (node.parameters.at(-1)?.dotDotDotToken) lam.rest = true;
    return lam;
  }

  // Cls%fields: the constructor, up to the point where it uses the instance
  // (main_named restricts a Python __init__ to assigning fields). It runs the
  // parent's fields function on the arguments to super(...), then the field
  // initializers, then the constructor's statements, in which each this.f is
  // a local, as the instance does not exist yet. It returns every field's
  // value in a closed row. A field the core cannot see assigned on every path
  // is cast where the row is built, as a let without an initializer is.
  //
  // The statements from the first that uses this otherwise, as to call a
  // method, are Cls%init, which Cls%new runs on the instance once it exists
  // (initLam). The locals they use are passed to it through the row.
  fieldsLam(decl: ts.ClassDeclaration, ctor: ts.ConstructorDeclaration | undefined, m: Method): C.Lam {
    return this.types.withThis(m.self, () => {
      const ch = this.checker;
      const env = new Env();
      const seq = new Seq(this.fresh);
      const base = ch.getBaseTypes(m.instance as ts.InterfaceType)[0];
      const stmts = [...(ctor?.body?.statements ?? [])];
      let params: { x: string; ty: C.Ty }[];
      let superArgs: C.Value[] = [];
      if (ctor) {
        params = ctor.parameters.map((p) => this.param(p, env, seq));
        if (ctor.body) this.hoistVars([ctor.body], env, seq);
      } else if (base) {
        // No constructor in a subclass: the parent's, unchanged.
        const sig = ch.getSignaturesOfType(ch.getTypeOfSymbol(ch.getSymbolAtLocation(decl.name!)!), ts.SignatureKind.Construct)[0];
        params = (sig?.parameters ?? []).map((p) => ({ x: this.fresh.local(p.name), ty: this.types.ty(ch.getTypeOfSymbol(p)) }));
        superArgs = params.map((p) => C.v(p.x));
      } else {
        params = [];
      }
      const fields = new Map<string, ts.Symbol>();
      let libCtor: LibCtor | undefined;
      // A field's value so far: a local of the field's symbol.
      const setField = (sym: ts.Symbol, v: C.Value) => {
        fields.set(sym.name, sym);
        const x = v.v === "var" ? v.x : (seq.bind(C.val(v)) as { x: string }).x;
        env.locals.set(sym, { core: x, known: members(ch.getTypeOfSymbol(sym)) });
      };
      if (base) {
        const baseSym = ((base as ts.TypeReference).target ?? base).symbol;
        let superCall: ts.CallExpression | undefined;
        if (ctor) {
          const first = stmts.shift();
          const call = first && ts.isExpressionStatement(first) ? skipParens(first.expression) : undefined;
          if (!call || !ts.isCallExpression(call) || call.expression.kind !== ts.SyntaxKind.SuperKeyword)
            throw new Unsupported("a subclass constructor that does not begin with super(...)", first ?? ctor);
          superCall = call;
        }
        if (fromLibrary(baseSym)) {
          libCtor = this.libraryBase(decl, base, superCall, params, env, seq);
        } else {
          const parentCtor = baseSym.declarations?.find(ts.isClassDeclaration)?.members.find(ts.isConstructorDeclaration);
          if (parentCtor && ctorSplit(ch, ctorStatements(parentCtor)) >= 0)
            throw new Unsupported("a subclass of a class whose constructor uses this", decl);
          if (superCall) {
            const rs = superCall.arguments.map((a) => this.expr(a, env, seq));
            superArgs = this.packArgs(ch.getResolvedSignature(superCall)!, rs, seq);
          }
          const parent = this.ctx.globals.typeName(baseSym);
          const targs = ch.getTypeArguments(base as ts.TypeReference).slice(0, ((base as ts.TypeReference).target as ts.InterfaceType)?.typeParameters?.length ?? 0);
          let f: C.Value = C.v(`${parent}%fields`);
          if (targs.length) f = seq.bind({ e: "tapp", v: f, tys: targs.map((t) => this.types.ty(t)) });
          const pf = seq.bind(superCall ? this.appFor(ch.getResolvedSignature(superCall)!, f, superArgs) : C.app(f, superArgs));
          for (const p of ch.getPropertiesOfType(base))
            if (p.flags & ts.SymbolFlags.Property && !fromLibraryDecl(p)) setField(p, seq.bind({ e: "read", v: pf, key: C.name(p.name) }));
          const lib = this.ctx.libraryCtors.get(parent);
          if (lib) libCtor = { ...lib, args: lib.args.map((_, i) => seq.bind({ e: "read", v: pf, key: C.name(`super%${i}`) })) };
          else if (classChain(ch, base).some((c) => fromLibrary(c.symbol)))
            throw new Unsupported("a subclass of a class with a library base whose constructor was not translated first", decl);
        }
      }
      if (libCtor) this.ctx.libraryCtors.set(this.ctx.globals.typeName(m.instance.symbol), libCtor);
      if (ctor)
        for (const p of ctor.parameters)
          if (ts.isIdentifier(p.name) && ts.getCombinedModifierFlags(p) & ts.ModifierFlags.ParameterPropertyModifier) {
            const prop = ch.getSymbolsOfParameterPropertyDeclaration(p, p.name.text)[1];
            if (prop) fields.set(prop.name, prop);
          }
      for (const member of decl.members) {
        if (!ts.isPropertyDeclaration(member) || ts.getCombinedModifierFlags(member) & ts.ModifierFlags.Static) continue;
        if (memberName(member.name) === undefined) continue;
        const sym = ch.getSymbolAtLocation(member.name)!;
        fields.set(sym.name, sym);
        if (member.initializer) {
          this.assignR(member.name as ts.Identifier, sym, this.expr(member.initializer, env, seq), env, seq, true);
        } else if (!env.locals.has(sym)) {
          // Undefined until the constructor assigns it.
          this.uninit.add(sym);
          const x = this.fresh.local(sym.name);
          seq.named(x, C.val(C.undef));
          env.locals.set(sym, { core: x, known: [ch.getUndefinedType()] });
        }
      }
      const split = ctorSplit(ch, stmts);
      const before = split < 0 ? stmts : stmts.slice(0, split);
      const after = split < 0 ? [] : stmts.slice(split);
      checkConstructor(ch, before, after, [...fields.values()]);
      // A library base's own fields are on the object its constructor builds.
      const fieldProps = ch.getPropertiesOfType(m.instance).filter((p) => p.flags & ts.SymbolFlags.Property && !fromLibraryDecl(p));
      const carried = after.length ? carriedLocals(ch, after, ctor!) : [];
      const fieldTy = (p: ts.Symbol) => this.types.ty(ch.getTypeOfSymbol(p));
      const rowFields: C.Field[] = [
        ...fieldProps.map((p) => ({ key: C.name(p.name), mode: "imm" as C.Mode, ty: fieldTy(p) })),
        ...carried.map((sym, i) => ({ key: C.name(initKey(carried, i)), mode: "imm" as C.Mode, ty: this.localTy(sym) })),
        ...(libCtor?.params ?? []).map((ty, i) => ({ key: C.name(`super%${i}`), mode: "imm" as C.Mode, ty })),
      ];
      const ret: C.Ty = C.and([C.anon, { t: "row", open: false, fields: rowFields }]);
      this.resultTy = ret;
      const assignedAfter = new Set<ts.Symbol>();
      const visitAfter = (n: ts.Node): void => {
        const id = assignedIdentifier(n);
        const sym = id && ts.isPropertyAccessExpression(id.parent) && ch.getSymbolAtLocation(id);
        if (sym) assignedAfter.add(sym);
        ts.forEachChild(n, visitAfter);
      };
      after.forEach(visitAfter);
      const end: Cont = {
        run: (e) => {
          // The instance is built with every field, so one the statements
          // after assign must be assigned by now.
          for (const sym of assignedAfter)
            if (this.uninit.has(sym)) throw new Unsupported(`this.${sym.name} assigned only after the constructor uses this`, ctor);
          const s2 = new Seq(this.fresh);
          const inits: C.Init[] = fieldProps.map((p) => {
            const sym = fields.get(p.name);
            const local = sym && e.locals.get(sym);
            let v: C.Value = local ? C.v(local.core) : C.undef;
            const declared = ch.getTypeOfSymbol(p);
            const known = local ? local.known : [ch.getUndefinedType()];
            if (!known.every((k) => ch.isTypeAssignableTo(k, declared)))
              v = s2.bind({ e: "cast", ty: C.not(C.undefinedTy), v });
            return { key: C.name(p.name), mode: "imm", ty: fieldTy(p), v };
          });
          carried.forEach((sym, i) => {
            const local = e.locals.get(sym);
            if (!local || local.cell) throw new Unsupported(`a constructor whose later statements use ${sym.name}`, ctor);
            inits.push({ key: C.name(initKey(carried, i)), mode: "imm", ty: this.localTy(sym), v: C.v(local.core) });
          });
          libCtor?.args.forEach((v, i) => inits.push({ key: C.name(`super%${i}`), mode: "imm", ty: libCtor!.params[i], v }));
          return s2.done({ e: "new", tok: "", fields: inits });
        },
        cheap: false,
      };
      // After a statement of the body itself assigns a field, the field is
      // assigned on every path, so a later join need not admit undefined.
      const run = (i: number, e: Env): C.Expr => {
        if (i >= before.length) return end.run(e);
        const st = before[i];
        return this.stmt(st, e, {
          run: (e2) => {
            const lhs = ts.isExpressionStatement(st) ? assignedIdentifier(skipParens(st.expression)) : undefined;
            const sym = lhs && ch.getSymbolAtLocation(lhs);
            if (sym && [...fields.values()].includes(sym)) this.uninit.delete(sym);
            return run(i + 1, e2);
          },
          cheap: false,
        }, {});
      };
      this.ctorFields = true;
      let body: C.Expr;
      try {
        body = run(0, env);
      } finally {
        this.ctorFields = false;
      }
      this.init = after.length ? { stmts: after, carried } : undefined;
      const lam: C.Lam = { v: "lam", params, ret, body: seq.done(body) };
      if (m.classTparams.length) lam.tparams = m.classTparams;
      if (ctor?.parameters.at(-1)?.dotDotDotToken) lam.rest = true;
      return lam;
    });
  }

  // Cls%init: a constructor's statements from the first that uses the
  // instance, on the instance, with the locals they use from before.
  initLam(init: { stmts: ts.Statement[]; carried: ts.Symbol[] }, m: Method): C.Lam {
    return this.types.withThis(m.self, () => {
      const env = new Env();
      const seq = new Seq(this.fresh);
      const x = this.fresh.local("this");
      this.thisBinding = { core: x, ts: m.instance };
      const params = [{ x, ty: m.self }];
      for (const sym of init.carried) {
        const p = this.fresh.local(sym.name);
        env.locals.set(sym, { core: p, known: this.localTypes(sym) });
        params.push({ x: p, ty: this.localTy(sym) });
      }
      this.resultTy = C.undefinedTy;
      const end: Cont = { run: () => C.val(C.undef), cheap: true, end: true };
      const lam: C.Lam = { v: "lam", params, ret: C.undefinedTy, body: seq.done(this.block(init.stmts, 0, env, end, {})) };
      if (m.classTparams.length) lam.tparams = m.classTparams;
      return lam;
    });
  }

  // A class extending a library class, such as class MyError extends Error
  // or class Counter extends Map: "a class with a library base carries the
  // base's brands" (main_named, Python front end). Its instances are the
  // objects the library constructor builds, with the class's fields added
  // (NewWith), so they have the library's hidden state. Here: that
  // constructor's primitive, and super(...)'s arguments, or with no
  // constructor, the class's own.
  private libraryBase(decl: ts.ClassDeclaration, base: ts.Type, superCall: ts.CallExpression | undefined,
    params: { x: string; ty: C.Ty }[], env: Env, seq: Seq): LibCtor {
    const ch = this.checker;
    if (!isLibraryClass(base)) throw new Unsupported("a class extending a library type that is not a class", decl);
    let sig: ts.Signature | undefined;
    let rs: R[];
    if (superCall) {
      sig = ch.getResolvedSignature(superCall);
      rs = superCall.arguments.map((a) => this.expr(a, env, seq));
    } else {
      sig = ch.getSignaturesOfType(ch.getTypeOfSymbol(ch.getSymbolAtLocation(decl.name!)!), ts.SignatureKind.Construct)[0];
      rs = params.map((p, i) => ({ v: C.v(p.x), decl: members(ch.getTypeOfSymbol(sig!.parameters[i])) }));
    }
    const d = sig?.declaration;
    if (!sig || !d || !ts.isConstructSignatureDeclaration(d)) throw new Unsupported("a library base class whose constructor is not found", decl);
    const all = constructSignatures(ch, d);
    const target = ((base as ts.TypeReference).target ?? base) as ts.InterfaceType;
    const name = `${this.ctx.globals.typeName(target.symbol)}.new${all.length > 1 ? `#${all.indexOf(d)}` : ""}`;
    if (!this.ctx.prims.has(name)) this.ctx.prims.set(name, { ...this.libSig(d, undefined, []), host: { k: "new", name: target.symbol.name } });
    const prim = this.ctx.prims.get(name)!;
    // Its type arguments: the call's, or the base type's.
    const own = ch.getSignatureFromDeclaration(d)?.typeParameters?.length ?? 0;
    const resolved = superCall ? ch.getTypeArgumentsForResolvedSignature(sig) ?? [] : [];
    const targs = (resolved.length === own ? resolved : ch.getTypeArguments(base as ts.TypeReference).slice(0, own)).map((t) => this.types.ty(t));
    if (targs.length !== own) throw new Unsupported("a library base class whose type arguments are not known", decl);
    const args: C.Value[] = [];
    const tys: C.Ty[] = [];
    rs.forEach((r, i) => {
      const p = sig!.parameters[Math.min(i, sig!.parameters.length - 1)];
      const pd = p?.valueDeclaration;
      const isRest = !!(pd && ts.isParameter(pd) && pd.dotDotDotToken);
      const pTs = p ? ch.getTypeOfSymbol(p) : ch.getUnknownType();
      const expected = isRest && ch.isArrayType(pTs) ? ch.getTypeArguments(pTs as ts.TypeReference)[0] : pTs;
      if (i >= prim.params.length && !prim.rest) throw new Unsupported(`more arguments than ${name} takes`, superCall ?? decl);
      args.push(this.use(r, expected, seq));
      tys.push(this.types.ty(expected));
    });
    while (args.length < prim.params.length) {
      args.push(C.undef);
      tys.push(C.undefinedTy);
    }
    return { prim: name, targs, args, params: tys };
  }

  // Cls%new: the instance row. Its fields come from Cls%fields; its brands
  // are the class's and every ancestor's; each method slot holds a closure
  // calling the most-derived implementation with the instance, which reaches
  // the closure through a cell set once the row exists (no method can run
  // before then, since a constructor only assigns fields).
  newLam(decl: ts.ClassDeclaration, m: Method, fields: C.Lam, init?: ts.Symbol[]): C.Lam {
    return this.types.withThis(m.self, () => {
      const ch = this.checker;
      const seq = new Seq(this.fresh);
      const params = fields.params.map((p) => ({ x: this.fresh.local(p.x.replace(/%.*$/, "")), ty: p.ty }));
      const tvars = m.classTparams.map(C.tvar);
      const cls = this.ctx.globals.typeName(m.instance.symbol);
      let ff: C.Value = C.v(`${cls}%fields`);
      if (tvars.length) ff = seq.bind({ e: "tapp", v: ff, tys: tvars });
      const f = seq.bind({ ...C.app(ff, params.map((p) => C.v(p.x))), ...(fields.rest ? { spread: true } : {}) } as C.Expr);
      // A library base's constructor arguments, read first, as its
      // constructor runs first.
      const lib = this.ctx.libraryCtors.get(cls);
      const libArgs = lib ? lib.args.map((_, i) => seq.bind({ e: "read", v: f, key: C.name(`super%${i}`) })) : [];
      const cell = this.fresh.temp("self");
      seq.named(cell, { e: "new", tok: "", fields: [{ key: C.name(C.contents), mode: "mut", ty: C.or([m.self, C.undefinedTy]), v: C.undef }] });
      const chain = classChain(ch, m.instance);
      // On a library constructor's object, the library's brands and members
      // are already there.
      const inits: C.Init[] = chain.filter((c) => !(lib && fromLibrary(c.symbol))).map((c) => {
        const name = this.ctx.globals.typeName(c.symbol);
        return { key: brand(name).key, mode: "imm" as C.Mode, ty: brand(name).ty, v: seq.bind({ e: "new", tok: name, fields: [] }) };
      });
      for (const p of ch.getPropertiesOfType(m.instance)) {
        if (lib && fromLibraryDecl(p)) continue;
        const pTs = ch.getTypeOfSymbol(p);
        if (p.flags & ts.SymbolFlags.Property) {
          if (!fromLibraryDecl(p))
            inits.push({ key: C.name(p.name), mode: isClassReadonly(p) ? "imm" : "mut", ty: this.types.ty(pTs), v: seq.bind({ e: "read", v: f, key: C.name(p.name) }) });
          continue;
        }
        for (const kind of ["get", "set"] as const) {
          // A getter's slot, get%x: () -> T; a setter's, set%x: (T) -> undefined.
          if (!(p.flags & (kind === "get" ? ts.SymbolFlags.GetAccessor : ts.SymbolFlags.SetAccessor))) continue;
          const isKind = kind === "get" ? ts.isGetAccessor : ts.isSetAccessor;
          const impl = chain.find((c) => c.symbol.declarations?.find(ts.isClassDeclaration)?.members.some((mm) =>
            isKind(mm) && !!mm.body && memberName(mm.name) === p.name && !isStatic(mm)));
          if (!impl) throw new Unsupported(`${kind}ter ${p.name} with no implementation`, decl);
          const t = this.types.ty(pTs);
          const ys = kind === "get" ? [] : [{ x: this.fresh.local(p.name), ty: t }];
          const body = new Seq(this.fresh);
          const cur = body.bind({ e: "read", v: C.v(cell), key: C.name(C.contents) });
          const me = body.bind({ e: "cast", ty: C.not(C.undefinedTy), v: cur });
          const targs = implTypeArgs(ch, m.instance, impl).map((a) => this.types.ty(a));
          let g: C.Value = C.v(`${this.ctx.globals.typeName(impl.symbol)}%${kind}%${p.name}`);
          if (targs.length) g = body.bind({ e: "tapp", v: g, tys: targs });
          const ret = kind === "get" ? t : C.undefinedTy;
          const lam: C.Lam = { v: "lam", params: ys, ret, body: body.done(C.app(g, [me, ...ys.map((y) => C.v(y.x))])) };
          inits.push({ key: C.name(`${kind}%${p.name}`), mode: "imm", ty: { t: "arrow", params: ys.map((y) => y.ty), ret }, v: seq.bind(C.val(lam), "m") });
        }
        if (!(p.flags & ts.SymbolFlags.Method)) continue;
        const impl = chain.find((c) => {
          const d = c.symbol.declarations?.find(ts.isClassDeclaration);
          return d?.members.some((mm) => ts.isMethodDeclaration(mm) && !!mm.body && memberName(mm.name) === p.name
            && !(ts.getCombinedModifierFlags(mm) & ts.ModifierFlags.Static));
        });
        if (!impl) throw new Unsupported(`method ${p.name} with no implementation`, decl);
        const sig = pTs.getCallSignatures()[0];
        if (!sig || pTs.getCallSignatures().length > 1) throw new Unsupported("an overloaded method", decl);
        const own = sig.typeParameters?.map((t) => t.symbol.name) ?? [];
        // The closure has exactly the slot's type, so its parameters admit
        // what a caller of the slot may pass, undefined for an optional one.
        const slotTy = this.types.ty(pTs);
        const arrow = slotTy.t === "forall" ? slotTy.body : slotTy;
        if (arrow.t !== "arrow") throw new Unsupported(`method ${p.name} whose type is not a function type`, decl);
        const ys = sig.parameters.map((q, i) => ({ x: this.fresh.local(q.name), ty: arrow.params[i] }));
        const body = new Seq(this.fresh);
        const cur = body.bind({ e: "read", v: C.v(cell), key: C.name(C.contents) });
        const me = body.bind({ e: "cast", ty: C.not(C.undefinedTy), v: cur });
        const implArgs = [...implTypeArgs(ch, m.instance, impl).map((t) => this.types.ty(t)), ...own.map(C.tvar)];
        let g: C.Value = C.v(`${this.ctx.globals.typeName(impl.symbol)}%${p.name}`);
        if (implArgs.length) g = body.bind({ e: "tapp", v: g, tys: implArgs });
        const rest = hasRest(sig);
        const lam: C.Lam = { v: "lam", params: ys, ret: arrow.ret, body: body.done({ ...C.app(g, [me, ...ys.map((y) => C.v(y.x))]), ...(rest ? { spread: true } : {}) } as C.Expr) };
        if (own.length) lam.tparams = own;
        if (rest) lam.rest = true;
        inits.push({ key: C.name(p.name), mode: "imm", ty: slotTy, v: seq.bind(C.val(lam), "m") });
      }
      // Fields in the order JavaScript defines them, as printing shows them.
      const order = fieldOrder(ch, m.instance);
      const rank = (i: C.Init) => (i.key.name !== undefined ? order.indexOf(i.key.name) : -1);
      const fieldInits = inits.filter((i) => rank(i) >= 0).sort((a, b) => rank(a) - rank(b));
      const isBrand = (i: C.Init) => i.key.name?.startsWith("is%") ?? false;
      inits.splice(0, inits.length, ...inits.filter(isBrand), ...fieldInits, ...inits.filter((i) => rank(i) < 0 && !isBrand(i)));
      const row = lib
        ? seq.bind({
          e: "newWith", prim: lib.prim, ...(lib.targs.length ? { targs: lib.targs } : {}),
          args: libArgs, fields: inits,
        })
        : seq.bind({ e: "new", tok: "", fields: inits });
      seq.named("_", { e: "write", v: C.v(cell), key: C.name(C.contents), rhs: row });
      if (init) {
        // The rest of the constructor, on the instance.
        const locals = init.map((_, i) => seq.bind({ e: "read", v: f, key: C.name(initKey(init, i)) }));
        let g: C.Value = C.v(`${cls}%init`);
        if (tvars.length) g = seq.bind({ e: "tapp", v: g, tys: tvars });
        seq.named("_", C.app(g, [row, ...locals]));
      }
      const lam: C.Lam = { v: "lam", params, ret: m.self, body: seq.done(C.val(row)) };
      if (m.classTparams.length) lam.tparams = m.classTparams;
      if (fields.rest) lam.rest = true;
      return lam;
    });
  }

  // A parameter. An optional one, p?: T, has type T | undefined. A default,
  // p = e, is also T | undefined to callers, and is replaced on entry:
  //   let p%1 = match p with undefined -> e | _ -> p
  // A rest parameter is an array; callers pack it.
  // Propose read-only array arms for a union inspected by Array.isArray,
  // or for entries of a dictionary enumerated by Object.keys. Do not
  // recurse into array elements. The body (including callbacks, local
  // joins and outgoing calls) must type-check against these capabilities.
  private readView(p: ts.ParameterDeclaration, sym: ts.Symbol, declared: ts.Type): C.Ty | undefined {
    if (!ts.isFunctionDeclaration(p.parent) || !p.parent.body || p.initializer || this.cells.has(sym)) return;
    const ch = this.checker;
    const dict = dictInfo(ch, declared);
    const t = dict?.type ?? declared;
    if (!t.isUnion() || !t.types.some(a => ch.isArrayType(a))) return;
    let reads = false, writes = false;
    const visit = (n: ts.Node): void => {
      if (ts.isIdentifier(n) && ch.getSymbolAtLocation(n) === sym) {
        const u = n.parent;
        if (ts.isCallExpression(u) && u.arguments[0] === n && ts.isPropertyAccessExpression(u.expression)) {
          const obj = u.expression.expression;
          if (ts.isIdentifier(obj) && obj.text === (dict ? "Object" : "Array") &&
              u.expression.name.text === (dict ? "keys" : "isArray") && isLibSymbol(this.symbol(obj))) reads = true;
        }
        if (ts.isElementAccessExpression(u) && u.expression === n &&
            ts.isBinaryExpression(u.parent) && u.parent.left === u && isAssignmentOp(u.parent.operatorToken.kind)) writes = true;
        if (ts.isPropertyAccessExpression(u) && u.expression === n &&
            !["map", "filter", "join", "length"].includes(u.name.text)) writes = true;
      }
      ts.forEachChild(n, visit);
    };
    visit(p.parent.body);
    if (!reads || writes) return;
    const ty = this.types.ty(t);
    if (ty.t !== "or" || !ty.args.some(a => a.t === "pred" && a.name === "Array")) return;
    this.types.library("ReadonlyArray");
    const view = C.or(ty.args.map(a => a.t === "pred" && a.name === "Array" ? C.pred("ReadonlyArray", a.args) : a));
    if (dict) {
      this.types.library("ReadonlyDict");
      return C.pred("ReadonlyDict", [view]);
    }
    return view;
  }

  private param(p: ts.ParameterDeclaration, env: Env, seq: Seq): { x: string; ty: C.Ty } {
    if (!ts.isIdentifier(p.name)) {
      // ({ a, b }: T): a fresh parameter, destructured on entry.
      if (p.dotDotDotToken) throw new Unsupported("destructured rest parameter", p);
      const declared = this.checker.getTypeAtLocation(p);
      const x = this.fresh.temp("p");
      let r: R = { v: C.v(x), decl: members(declared) };
      if (p.initializer) r = this.defaulted(r, p.initializer, declared, env, seq);
      this.bindPattern(p.name, r, env, seq, true);
      return { x, ty: p.initializer ? C.or([this.types.ty(declared), C.undefinedTy]) : this.types.ty(declared) };
    }
    const sym = this.symbol(p.name);
    const declared = this.checker.getTypeOfSymbol(sym);
    const x = this.fresh.local(p.name.text);
    const view = this.readView(p, sym, declared);
    if (view) this.readArrays.set(sym, view);
    const ty = view ?? (p.initializer ? C.or([this.types.ty(declared), C.undefinedTy]) : this.types.ty(declared));
    let current: C.Value = C.v(x);
    if (p.initializer) {
      const s = new Seq(this.fresh);
      const r = this.expr(p.initializer, env, s);
      const fallback = s.done(C.val(this.use(r, declared, s)));
      const x1 = this.fresh.local(p.name.text);
      seq.named(x1, { e: "match", v: C.v(x), arms: [
        { p: { p: "type", ty: C.undefinedTy }, body: fallback },
        { p: { p: "wild" }, body: C.val(C.v(x)) },
      ] });
      current = C.v(x1);
    }
    // A parameter property, constructor(readonly key: string), has a
    // parameter symbol and a property symbol; a use in the body may resolve
    // to either.
    const syms = ts.isParameterPropertyDeclaration(p, p.parent)
      ? this.checker.getSymbolsOfParameterPropertyDeclaration(p, p.name.text)
      : [sym];
    if (this.cells.has(sym)) {
      const c = this.fresh.local(p.name.text);
      seq.named(c, this.newCell(sym, current));
      for (const s of syms) env.locals.set(s, { core: c, known: members(declared), cell: true });
    } else {
      const readElement = view?.t === "pred" && view.name === "ReadonlyDict" ? view.args?.[0] : undefined;
      for (const s of syms) env.locals.set(s, { core: (current as { x: string }).x, known: members(declared), readElement });
    }
    return { x, ty };
  }

  private newCell(sym: ts.Symbol, v: C.Value): C.Expr {
    return { e: "new", tok: "", fields: [{ key: C.name(C.contents), mode: "mut", ty: this.localTy(sym), v }] };
  }

  // --- statements ---------------------------------------------------------------------

  private block(ss: readonly ts.Statement[], i: number, env: Env, k: Cont, j: Jumps): C.Expr {
    if (i >= ss.length) return k.run(env);
    const rest: Cont = i === ss.length - 1 ? k : { run: (e) => this.block(ss, i + 1, e, k, j), cheap: false };
    return this.stmt(ss[i], env, rest, j);
  }

  private stmt(s: ts.Statement, env: Env, rest: Cont, j: Jumps): C.Expr {
    if (ts.isExportAssignment(s)) {
      // export default e: e's value when this runs, kept in a cell.
      const cell = this.ctx.defaults.get(s);
      if (s.isExportEquals || !cell) throw new Unsupported(s.isExportEquals ? "export =" : "export default of this type", s);
      const seq = new Seq(this.fresh);
      const r = this.expr(s.expression, env, seq);
      const v = this.use(r, this.checker.getTypeAtLocation(s.expression), seq);
      seq.named("_", { e: "write", v: C.v(cell), key: C.name(C.contents), rhs: v });
      env.afterWrite(C.contents);
      return seq.done(rest.run(env));
    }
    if (ts.isVariableStatement(s)) {
      const seq = new Seq(this.fresh);
      this.varDecls(s.declarationList, env, seq);
      return seq.done(rest.run(env));
    }
    if (ts.isExpressionStatement(s)) return this.exprStmt(s.expression, env, rest);
    if (ts.isIfStatement(s)) return this.ifStmt(s, env, rest, j);
    if (ts.isWhileStatement(s)) return this.loop(s.expression, s.statement, undefined, env, rest, j, false);
    if (ts.isDoStatement(s)) return this.loop(s.expression, s.statement, undefined, env, rest, j, true);
    if (ts.isForStatement(s)) return this.forStmt(s, env, rest, j);
    if (ts.isForOfStatement(s)) return this.forOf(s, env, rest, j);
    if (ts.isSwitchStatement(s)) return this.switchStmt(s, env, rest, j);
    if (ts.isLabeledStatement(s)) {
      // A label on a loop names its break and continue; on any other
      // statement, break label goes to what follows it.
      const label = s.label.text;
      const inner = s.statement;
      if (ts.isIterationStatement(inner, false)) return this.stmt(inner, env, rest, { ...j, pending: label } as Jumps);
      const labels = new Map(j.labels ?? []).set(label, { brk: rest });
      return this.stmt(inner, env, rest, { ...j, labels });
    }
    if (ts.isReturnStatement(s)) {
      const ret = j.ret ?? ((v: C.Value) => C.val(v));
      if (!s.expression) return ret(C.undef);
      const seq = new Seq(this.fresh);
      const r = this.expr(s.expression, env, seq);
      return seq.done(ret(this.use(r, this.retTs, seq)));
    }
    if (ts.isBreakStatement(s) || ts.isContinueStatement(s)) {
      const named = s.label && j.labels?.get(s.label.text);
      if (s.label && !named) throw new Unsupported("break or continue to a label this translation cannot reach", s);
      const target = named ? (ts.isBreakStatement(s) ? named.brk : named.cont) : ts.isBreakStatement(s) ? j.brk : j.cont;
      if (!target) throw new Unsupported("break or continue outside a loop", s);
      return target.run(env);
    }
    if (ts.isBlock(s)) return this.block(s.statements, 0, env, rest, j);
    if (ts.isEmptyStatement(s)) return rest.run(env);
    if (ts.isFunctionDeclaration(s)) return this.nestedFunction(s, env, rest);
    if (ts.isThrowStatement(s)) {
      const seq = new Seq(this.fresh);
      const r = this.expr(s.expression, env, seq);
      return seq.done({ e: "raise", v: r.v });
    }
    if (ts.isTryStatement(s)) return this.tryStmt(s, env, rest, j);
    if (ts.isForInStatement(s)) throw new Unsupported("for...in", s);
    if (ts.isClassDeclaration(s) && ts.isSourceFile(s.parent)) return this.staticInits(s, env, rest);
    // One moved to the top level is translated there.
    if (ts.isClassDeclaration(s) && this.ctx.hoisted.has(s)) return rest.run(env);
    if (ts.isClassDeclaration(s)) throw new Unsupported("a class declared inside a function that uses its locals or has static fields", s);
    throw new Unsupported(ts.SyntaxKind[s.kind], s);
  }

  // A top-level class declaration, in its file's main: its static field
  // initializers and static blocks run in order, and each field's value is
  // written to its global. In both, this is the class.
  private staticInits(c: ts.ClassDeclaration, env: Env, rest: Cont): C.Expr {
    const ch = this.checker;
    const saved = this.staticThis;
    this.staticThis = ch.getSymbolAtLocation(c.name!);
    const parts = c.members.filter((m) => ts.isClassStaticBlockDeclaration(m) || (ts.isPropertyDeclaration(m) && isStatic(m) && !!m.initializer));
    const go = (i: number, e: Env): C.Expr => {
      if (i >= parts.length) {
        this.staticThis = saved;
        return rest.run(e);
      }
      const m = parts[i];
      if (ts.isClassStaticBlockDeclaration(m)) return this.block(m.body.statements, 0, e.clone(), { run: () => go(i + 1, e), cheap: false }, {});
      const f = m as ts.PropertyDeclaration;
      if (memberName(f.name) === undefined) throw new Unsupported("a static field with a computed name", m);
      const seq = new Seq(this.fresh);
      const r = this.expr(f.initializer!, e, seq);
      this.assignR(f.name as ts.Identifier, ch.getSymbolAtLocation(f.name)!, r, e, seq, true);
      return seq.done(go(i + 1, e));
    };
    return go(0, env);
  }

  // m.x, with m a namespace import of a program file: the symbol of x.
  private namespaceMember(e: ts.PropertyAccessExpression): ts.Symbol | undefined {
    const m = this.resolved(e.expression);
    const file = m && m.flags & ts.SymbolFlags.ValueModule ? m.valueDeclaration : undefined;
    if (!file || !ts.isSourceFile(file) || file.isDeclarationFile) return undefined;
    return this.resolved(e.name);
  }

  // The symbol a name refers to, through an import.
  private resolved(n: ts.Node): ts.Symbol | undefined {
    const sym = this.checker.getSymbolAtLocation(n);
    return sym && sym.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(sym) : sym;
  }

  // C.f, a static field of a class in the program: its global's symbol.
  private staticField(e: ts.PropertyAccessExpression): ts.Symbol | undefined {
    const cls = e.expression.kind === ts.SyntaxKind.ThisKeyword ? this.staticThis
      : ts.isIdentifier(e.expression) ? this.resolved(e.expression) : undefined;
    if (!cls || !(cls.flags & ts.SymbolFlags.Class) || fromLibrary(cls)) return undefined;
    const sym = this.checker.getSymbolAtLocation(e.name);
    return sym && this.ctx.globalVars.has(sym) ? sym : undefined;
  }

  // let, const, and var declarations. A var was declared at the top of its
  // function (hoistVars), so here it is only assigned.
  private varDecls(list: ts.VariableDeclarationList, env: Env, seq: Seq): void {
    const isVar = !(list.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const));
    for (const d of list.declarations) {
      if (!d.initializer) {
        if (isVar) continue;
        if (!ts.isIdentifier(d.name)) throw new Unsupported("destructuring without an initializer", d);
        this.declareUninitialized(d.name, env, seq);
        continue;
      }
      const r = this.expr(d.initializer, env, seq);
      this.bindPattern(d.name, r, env, seq, !isVar);
    }
  }

  // var is scoped to its function and holds undefined until assigned, as a
  // Python local is scoped to its function; each var name is declared on entry.
  private hoistVars(roots: readonly ts.Node[], env: Env, seq: Seq): void {
    const names: ts.Identifier[] = [];
    const collect = (n: ts.BindingName) => {
      if (ts.isIdentifier(n)) names.push(n);
      else for (const el of n.elements) if (!ts.isOmittedExpression(el)) collect(el.name);
    };
    const visit = (n: ts.Node): void => {
      if (ts.isVariableDeclarationList(n) && !(n.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const)))
        for (const d of n.declarations) collect(d.name);
      if (isFunctionNode(n)) return;
      ts.forEachChild(n, visit);
    };
    for (const r of roots) (ts.isBlock(r) || ts.isSourceFile(r) ? ts.forEachChild(r, visit) : visit(r));
    for (const id of names) {
      const sym = this.symbol(id);
      if (!env.locals.has(sym)) this.declareUninitialized(id, env, seq);
    }
  }

  // let x: T; holds undefined until assigned, in JavaScript as here (main_named's
  // C front end starts such a local at zero, C's closest equivalent). tsc
  // checks that every read follows an assignment; where the core cannot see
  // that, as after a join, the read is cast.
  private declareUninitialized(id: ts.Identifier, env: Env, seq: Seq): void {
    const sym = this.symbol(id);
    if (this.ctx.globalVars.has(sym)) return;  // a global cell starts undefined anyway
    this.uninit.add(sym);
    const undefTs = [this.checker.getUndefinedType()];
    const x = this.fresh.local(id.text);
    if (this.cells.has(sym)) {
      seq.named(x, this.newCell(sym, C.undef));
      env.locals.set(sym, { core: x, known: this.localTypes(sym), cell: true });
      env.addSnap({ root: x, fields: [C.contents], value: C.undef, known: undefTs, immutable: false });
    } else {
      seq.named(x, C.val(C.undef));
      env.locals.set(sym, { core: x, known: undefTs });
    }
  }

  // The types a local can hold: its declared type, and undefined as well if it
  // was declared without an initializer.
  private localTypes(sym: ts.Symbol): ts.Type[] {
    const declared = members(this.checker.getTypeOfSymbol(sym));
    return this.uninit.has(sym) ? [...declared, this.checker.getUndefinedType()] : declared;
  }

  // An explicit Wrapper<any> can erase a callable known at allocation.
  // Recover it only from a precise initializer of that same constructor.
  // Local joins, loop entries, back edges and cell stores check the proposal.
  private callableInvariant(sym: ts.Symbol, t: C.Ty): C.Ty {
    const d = sym.valueDeclaration;
    if (t.t !== "pred" || !t.args || !d || !ts.isVariableDeclaration(d) || !d.type || !d.initializer ||
        !t.args.some(a => a.t === "not" && a.a.t === "token" && a.a.tok === C.teToken)) return t;
    const initial = this.checker.getTypeAtLocation(d.initializer);
    const parameters = initial.aliasTypeArguments ?? (initial.flags & ts.TypeFlags.Object &&
      (initial as ts.ObjectType).objectFlags & ts.ObjectFlags.Reference
      ? this.checker.getTypeArguments(initial as ts.TypeReference) : []);
    if (!parameters.some(a => a.getCallSignatures().length === 1)) return t;
    const src = this.types.ty(initial);
    if (src.t !== "pred" || src.name !== t.name || !src.args || src.args.length !== t.args.length) return t;
    const args = t.args.map((a, i) => a.t === "not" && a.a.t === "token" && a.a.tok === C.teToken &&
      src.args![i].t === "arrow" ? src.args![i] : a);
    return C.pred(t.name, args);
  }

  private localTy(sym: ts.Symbol): C.Ty {
    const t = this.cellViews.get(sym) ?? this.readArrays.get(sym) ?? this.types.ty(this.checker.getTypeOfSymbol(sym));
    return this.uninit.has(sym) ? C.or([t, C.undefinedTy]) : this.callableInvariant(sym, t);
  }

  // x = e, for a declaration or a reassignment. A global or a cell is
  // written; any other local gets a fresh name.
  // x = r, for a declaration or a reassignment. A global or a cell is
  // written; any other local gets a fresh name. Returns the value written.
  private assignR(id: ts.Identifier, sym: ts.Symbol, r: R, env: Env, seq: Seq, declaring: boolean): C.Value {
    const declared = this.checker.getTypeOfSymbol(sym);
    const global = this.ctx.globalVars.get(sym);
    const local = env.locals.get(sym);
    if (!declaring && !global && !local) throw new Unsupported("assignment to a variable from an enclosing scope", id);
    const { value, known } = this.useKnown(r, declared, seq);
    if (global) {
      seq.named("_", { e: "write", v: C.v(global), key: C.name(C.contents), rhs: value });
      env.afterWrite(C.contents);
      return value;
    }
    if (local?.cell) {
      seq.named("_", { e: "write", v: C.v(local.core), key: C.name(C.contents), rhs: value });
      env.afterWrite(C.contents);
      env.addSnap({ root: local.core, fields: [C.contents], value, known, immutable: false });
      return value;
    }
    if (declaring && this.cells.has(sym)) {
      const c = this.fresh.local(id.text);
      seq.named(c, this.newCell(sym, value));
      env.locals.set(sym, { core: c, known: members(declared), cell: true });
      env.addSnap({ root: c, fields: [C.contents], value, known, immutable: false });
      return value;
    }
    const x = this.fresh.local(id.text);
    seq.named(x, C.val(value));
    env.locals.set(sym, { core: x, known });
    return C.v(x);
  }

  private exprStmt(e0: ts.Expression, env: Env, rest: Cont): C.Expr {
    const seq = new Seq(this.fresh);
    this.expr(e0, env, seq);
    return seq.done(rest.run(env));
  }

  // --- assignment ---------------------------------------------------------------------

  private target(lhs0: ts.Expression, env: Env, seq: Seq): Target {
    const ch = this.checker;
    const lhs = skipParens(lhs0);
    if (ts.isIdentifier(lhs)) return { k: "name", id: lhs, sym: this.symbol(lhs) };
    if (ts.isPropertyAccessExpression(lhs) && this.ctorFields && lhs.expression.kind === ts.SyntaxKind.ThisKeyword) {
      const sym = ch.getSymbolAtLocation(lhs.name);
      if (!sym || !env.locals.has(sym)) throw new Unsupported(`writing this.${lhs.name.text} before the instance exists`, lhs);
      return { k: "name", id: lhs.name as ts.Identifier, sym };
    }
    if (ts.isPropertyAccessExpression(lhs) && this.accessor(lhs)) {
      // The setter's slot is read first, as reading it has no effect, so the
      // write prints as o.x = e.
      const acc = this.accessor(lhs)!;
      if (acc.cls) return { k: "accessor", node: lhs, acc };
      const obj = this.expr(lhs.expression, env, seq);
      if (!(acc.sym.flags & ts.SymbolFlags.SetAccessor)) return { k: "accessor", node: lhs, obj, acc };
      const recv = this.receiver(obj, lhs.name.text, seq);
      if (recv.presence) throw new Unsupported("a setter of a value the core knows only by its tag", lhs);
      const set = seq.bind({ e: "read", v: recv.value, key: C.name(`set%${lhs.name.text}`) });
      return { k: "accessor", node: lhs, obj: { ...obj, v: recv.value }, acc, set };
    }
    if (ts.isPropertyAccessExpression(lhs)) {
      const st = this.staticField(lhs);
      if (st && ts.isIdentifier(lhs.name)) return { k: "name", id: lhs.name, sym: st };
      if (lhs.name.text === "length" && ch.isArrayType(ch.getTypeAtLocation(lhs.expression)))
        throw new Unsupported("assignment to an array's length", lhs);
      const objTs = ch.getTypeAtLocation(lhs.expression);
      const d = dictInfo(ch, objTs);
      if (d) return { k: "dict", node: lhs, obj: this.expr(lhs.expression, env, seq), key: { v: "str", s: lhs.name.text }, objTs, elem: d.type };
      return { k: "field", node: lhs, obj: this.expr(lhs.expression, env, seq) };
    }
    if (ts.isElementAccessExpression(lhs)) {
      const objTs = ch.getTypeAtLocation(lhs.expression);
      const index = skipParens(lhs.argumentExpression);
      const d = dictInfo(ch, objTs);
      if (d) {
        const obj = this.expr(lhs.expression, env, seq);
        const key = this.dictKey(index, env, seq);
        return { k: "dict", node: lhs, obj, key, objTs, elem: d.type };
      }
      const keys = this.knownKeys(index, objTs);
      if (keys) return { k: "keyed", node: lhs, obj: this.expr(lhs.expression, env, seq), key: this.bound(this.expr(index, env, seq), seq), keys };
      if (ch.isTupleType(objTs) && ts.isNumericLiteral(index))
        return { k: "slot", node: lhs, obj: this.expr(lhs.expression, env, seq), pos: Number(index.text), objTs };
      if (!ch.isArrayType(objTs)) throw new Unsupported("assignment to a computed key", lhs);
      const arr = this.expr(lhs.expression, env, seq);
      const idx = this.expr(index, env, seq);
      return { k: "element", node: lhs, arr, index: idx, arrTs: objTs, elem: ch.getTypeArguments(objTs as ts.TypeReference)[0] };
    }
    throw new Unsupported("assignment to this target", lhs);
  }

  // The target's current value, for x += e and x++.
  private readTarget(t: Target, env: Env, seq: Seq): R {
    switch (t.k) {
      case "name": return this.readSymbol(t.sym, t.id, env, seq);
      case "field": return this.readField(t.node, t.obj, seq);
      case "accessor": return this.getter(t.node, t.acc, t.obj, env, seq);
      case "element": return this.readElementOf(t.node, t.arr, t.index, t.arrTs, seq);
      case "slot": {
        const v = seq.bind({ e: "read", v: this.use(t.obj, t.objTs, seq), key: { pos: t.pos } });
        return { v, decl: [this.checker.getTypeAtLocation(t.node)] };
      }
      case "dict": return this.dictGet(t.node, t.obj, t.key, t.objTs, t.elem, env, seq);
      case "keyed": return this.keyedRead(t.node, t.obj, t.key, t.keys, seq);
    }
  }

  // Write r to the target, returning the value written. A write to a field
  // drops the snapshots through it and is itself a snapshot of the path.
  private writeTarget(t: Target, r: R, env: Env, seq: Seq): C.Value {
    const ch = this.checker;
    switch (t.k) {
      case "name": return this.assignR(t.id, t.sym, r, env, seq, false);
      case "accessor": {
        // A write through a setter: a call of the slot set%x, or of the
        // class's static setter.
        const x = t.node.name.text;
        if (!(t.acc.sym.flags & ts.SymbolFlags.SetAccessor)) throw new Unsupported("a write to a property with only a getter", t.node);
        const value = this.use(r, ch.getTypeOfSymbol(t.acc.sym), seq);
        seq.named("_", C.app(t.acc.cls ? C.v(`${t.acc.cls}%static%set%${x}`) : t.set!, [value]));
        env.afterCall();
        return value;
      }
      case "field": {
        const f = t.node.name.text;
        const recv = this.receiver(t.obj, f, seq);
        const { value, known } = this.useKnown(r, this.declaredProperty(t.node), seq);
        seq.named("_", { e: "write", v: recv.value, key: C.name(f), rhs: value });
        env.afterWrite(f);
        const path = this.pathOf(t.node, env);
        if (path) env.addSnap({ root: path.root, fields: path.fields, value, known, immutable: false });
        return value;
      }
      case "element": {
        const value = this.use(r, t.elem, seq);
        const args = [this.use(t.arr, t.arrTs, seq), this.use(t.index, ch.getNumberType(), seq), value];
        seq.named("_", this.primApp("array.set", [this.types.ty(t.elem)], args, seq));
        return value;
      }
      case "slot": {
        const value = this.use(r, ch.getTypeAtLocation(t.node), seq);
        seq.named("_", { e: "write", v: this.use(t.obj, t.objTs, seq), key: { pos: t.pos }, rhs: value });
        return value;
      }
      case "dict": {
        const value = this.use(r, t.elem, seq);
        const args = [this.use(t.obj, t.objTs, seq), t.key, value];
        seq.named("_", this.primApp("dict.set", [this.types.ty(t.elem)], args, seq));
        return value;
      }
      case "keyed": {
        // One arm per key the index can be, each writing its field; any of
        // those fields may have changed.
        const value = this.bound({ v: this.use(r, ch.getTypeAtLocation(t.node), seq), decl: [] }, seq).v;
        seq.named("_", {
          e: "match", v: t.key.v,
          arms: t.keys.map((key) => {
            const s2 = new Seq(this.fresh);
            const recv = this.receiver(t.obj, key, s2);
            return { p: { p: "type", ty: { t: "lit", str: key } } as C.Pattern, body: s2.done({ e: "write", v: recv.value, key: C.name(key), rhs: value }) };
          }),
        });
        for (const key of t.keys) env.afterWrite(key);
        return value;
      }
    }
  }

  // An assignment, x op= e, or x++ in any position; returns the value of the
  // expression. In statement position the target is updated in order; inside
  // a larger expression, a local target is a cell (see cellsOf), as
  // main_named's C front end does for "a local assigned inside an expression".
  private assignment(e: ts.Expression, env: Env, seq: Seq): R {
    const ch = this.checker;
    const K = ts.SyntaxKind;
    const here = ch.getTypeAtLocation(e);
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind;
      const lhs = skipParens(e.left);
      if (op === K.EqualsToken && (ts.isArrayLiteralExpression(lhs) || ts.isObjectLiteralExpression(lhs))) {
        const r = this.expr(e.right, env, seq);
        this.assignPattern(lhs, r, env, seq);
        return r;
      }
      this.checkPosition(e, lhs);
      const t = this.target(lhs, env, seq);
      if (op === K.EqualsToken) {
        const r = this.expr(e.right, env, seq);
        return { v: this.writeTarget(t, r, env, seq), decl: [here] };
      }
      const base = COMPOUND[op];
      if (base === undefined) throw new Unsupported(`compound assignment ${ts.tokenToString(op)}`, e);
      const cur = this.readTarget(t, env, seq);
      const rr = this.expr(e.right, env, seq);
      const res = this.arith(base, e, cur, ch.getTypeAtLocation(lhs), rr, ch.getTypeAtLocation(e.right), here, seq);
      return { v: this.writeTarget(t, res, env, seq), decl: [here] };
    }
    // ++x, x++, --x, x--: JavaScript converts x to a number first, and x++ is
    // worth the converted old value.
    const u = e as ts.PrefixUnaryExpression | ts.PostfixUnaryExpression;
    this.checkPosition(e, skipParens(u.operand));
    const t = this.target(u.operand, env, seq);
    const cur = this.readTarget(t, env, seq);
    const n = ch.getNumberType();
    const old = this.use(cur, n, seq);
    const next = this.prim(u.operator === K.PlusPlusToken ? "num.add" : "num.sub", [old, { v: "num", n: 1 }], seq);
    this.writeTarget(t, { v: next, decl: [n] }, env, seq);
    return { v: ts.isPrefixUnaryExpression(e) ? next : old, decl: [n] };
  }

  // A local assigned inside a larger expression must be a cell, so that a
  // branch of && or ?: cannot leave it renamed on one path only.
  private checkPosition(e: ts.Expression, lhs: ts.Expression): void {
    if (!ts.isIdentifier(lhs) || isStatementPosition(e)) return;
    const sym = this.symbol(lhs);
    if (!this.cells.has(sym) && !this.ctx.globalVars.has(sym))
      throw new Unsupported("assignment inside an expression to a variable of an enclosing function", e);
  }

  // [a, b] = r and ({ a, b } = r): each target assigned in turn.
  private assignPattern(lhs: ts.ArrayLiteralExpression | ts.ObjectLiteralExpression, r: R, env: Env, seq: Seq): void {
    const ch = this.checker;
    const valueTs = ch.getTypeAtLocation(lhs);
    const whole = this.settled(r, seq);
    if (ts.isArrayLiteralExpression(lhs)) {
      lhs.elements.forEach((el, i) => {
        if (ts.isOmittedExpression(el)) return;
        if (ts.isSpreadElement(el)) throw new Unsupported("rest in a destructuring assignment", el);
        const item = this.elementOf(whole, valueTs, i, el, seq);
        this.assignInto(el, item, env, seq);
      });
      return;
    }
    for (const p of lhs.properties) {
      if (ts.isShorthandPropertyAssignment(p)) {
        if (p.objectAssignmentInitializer) throw new Unsupported("default in a destructuring assignment", p);
        this.assignInto(p.name, this.fieldOf(whole, valueTs, p.name.text, p.name, seq), env, seq);
      } else if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name))) {
        this.assignInto(p.initializer, this.fieldOf(whole, valueTs, p.name.text, p.name, seq), env, seq);
      } else {
        throw new Unsupported("this destructuring assignment", p);
      }
    }
  }

  private assignInto(target: ts.Expression, r: R, env: Env, seq: Seq): void {
    const t = skipParens(target);
    if (ts.isArrayLiteralExpression(t) || ts.isObjectLiteralExpression(t)) return this.assignPattern(t, r, env, seq);
    if (ts.isBinaryExpression(t)) throw new Unsupported("default in a destructuring assignment", t);
    this.writeTarget(this.target(t, env, seq), r, env, seq);
  }

  // --- destructuring -------------------------------------------------------------------

  // const { a, b: [c, d] } = r: each name bound to the part it names, read
  // once. A default, { a = 1 }, replaces undefined, as for a parameter.
  private bindPattern(name: ts.BindingName, r: R, env: Env, seq: Seq, declaring: boolean): void {
    if (ts.isIdentifier(name)) {
      this.assignR(name, this.symbol(name), r, env, seq, declaring);
      return;
    }
    const ch = this.checker;
    const valueTs = ch.getTypeAtLocation(name);
    const whole = this.settled(r, seq);
    name.elements.forEach((el, i) => {
      if (ts.isOmittedExpression(el)) return;
      if (el.dotDotDotToken) throw new Unsupported("rest in destructuring", el);
      let part: R;
      if (ts.isObjectBindingPattern(name)) {
        const key = el.propertyName ?? el.name;
        if (!ts.isIdentifier(key) && !ts.isStringLiteral(key)) throw new Unsupported("computed key in destructuring", el);
        part = this.fieldOf(whole, valueTs, key.text, el, seq);
      } else {
        part = this.elementOf(whole, valueTs, i, el, seq);
      }
      if (el.initializer) part = this.defaulted(part, el.initializer, ch.getTypeAtLocation(el.name), env, seq);
      this.bindPattern(el.name, part, env, seq, declaring);
    });
  }

  // A value bound to a variable, so its parts can be read from it.
  private bound(r: R, seq: Seq): R {
    return r.v.v === "var" ? r : { ...r, v: seq.bind(C.val(r.v)) };
  }

  // A value about to be taken apart: cast once to tsc's narrower type, if it
  // has one, rather than once per part.
  private settled(r: R, seq: Seq): R {
    if (!r.narrow) return this.bound(r, seq);
    return { v: this.cast(r, seq), decl: members(r.narrow) };
  }

  // Field f of an object being destructured.
  private fieldOf(whole: R, valueTs: ts.Type, f: string, node: ts.Node, seq: Seq): R {
    const ch = this.checker;
    if ((ch.getPropertyOfType(valueTs, f)?.flags ?? 0) & ts.SymbolFlags.Method) throw new Unsupported("a method used as a value", node);
    const recv = this.receiver(whole, f, seq);
    const prop = ch.getPropertyOfType(valueTs, f);
    const fieldTs = prop ? ch.getTypeOfSymbol(prop) : ch.getUnknownType();
    const v = seq.bind({ e: "read", v: recv.value, key: C.name(f) });
    if (!recv.presence) return { v, decl: members(fieldTs) };
    const r: R = { v, decl: [ch.getUnknownType()], narrow: fieldTs };
    r.entry = this.ctx.report.narrow(node, ch.getUnknownType(), fieldTs, "presence");
    return r;
  }

  // Element i of a tuple or an array being destructured. An array may be
  // shorter, so its element is T | undefined until a use needs T.
  private elementOf(whole: R, valueTs: ts.Type, i: number, node: ts.Node, seq: Seq): R {
    const ch = this.checker;
    if (ch.isTupleType(valueTs)) {
      const elems = ch.getTypeArguments(valueTs as ts.TypeReference);
      const v = seq.bind({ e: "read", v: this.use(whole, valueTs, seq), key: { pos: i } });
      return { v, decl: members(elems[i] ?? ch.getUndefinedType()) };
    }
    if (!ch.isArrayType(valueTs)) throw new Unsupported("destructuring a value that is not a tuple or an array", node);
    const elem = ch.getTypeArguments(valueTs as ts.TypeReference)[0];
    const v = this.primCall("array.get", [this.types.ty(elem)], [this.use(whole, valueTs, seq), { v: "num", n: i }], seq);
    const r: R = { v, decl: [...members(elem), ch.getUndefinedType()], narrow: elem };
    r.entry = this.ctx.report.narrowText(node, `${ch.typeToString(elem)} | undefined`, ch.typeToString(elem));
    return r;
  }

  // r, or the default when r is undefined:
  //   match r with undefined -> e | _ -> r
  private defaulted(r: R, init: ts.Expression, targetTs: ts.Type, env: Env, seq: Seq): R {
    const s = new Seq(this.fresh);
    const d = this.expr(init, env, s);
    const fallback = s.done(C.val(this.use(d, targetTs, s)));
    const v = seq.bind({ e: "match", v: r.v, arms: [
      { p: { p: "type", ty: C.undefinedTy }, body: fallback },
      { p: { p: "wild" }, body: C.val(r.v) },
    ] });
    return { v, decl: members(targetTs) };
  }

  // function f() {...} inside a function: a local let rec. It is not hoisted:
  // using f before its declaration is refused.
  private nestedFunction(s: ts.FunctionDeclaration, env: Env, rest: Cont): C.Expr {
    if (!s.name || !s.body) throw new Unsupported("function without a name or body", s);
    const sym = this.symbol(s.name);
    if (this.cells.has(sym)) throw new Unsupported("reassigned function declaration", s);
    const name = this.fresh.local(s.name.text);
    const inner = env.clone();
    inner.locals.set(sym, { core: name, known: [this.checker.getTypeOfSymbol(sym)] });
    const lam = new FunctionTranslator(this.ctx, s, this.fresh).lam(inner);
    env.locals.set(sym, { core: name, known: [this.checker.getTypeOfSymbol(sym)] });
    const ty = this.types.ty(this.checker.getTypeOfSymbol(sym));
    return { e: "letrec", binds: [{ x: name, ty, lam }], body: rest.run(env) };
  }

  // try { a } catch (e) { b } finally { c }:
  //
  //   let %finally = fun () -> c in            -- when there is a finally
  //   leto %o = a in
  //   match %o with
  //   | UE(0 = e) -> b, then the rest          -- the catch block
  //   | TE(0 = %c) -> match %c with            -- a jump out of a
  //       | %Return(0 = v) -> return v
  //       | %Break() -> break | %Continue() -> continue
  //   | _ -> the rest                          -- a ended normally
  //
  // with %finally() called first on every path. A return, break, or continue
  // inside a raises a tracked exception, which let passes on and leto binds,
  // as main_named's C front end does for a return in a loop (App. B). Locals
  // that a assigns are cells (see cellsOf), so b sees assignments made
  // before a throw. With a finally, b also runs inside a leto, so that c runs
  // after b too, however b ends. A jump out of a finally block is refused.
  private tryStmt(s: ts.TryStatement, env: Env, rest: Cont, j: Jumps): C.Expr {
    const fin = s.finallyBlock;
    if (fin && jumpKinds(fin).size > 0) throw new Unsupported("return, break, or continue inside finally", fin);
    const catchBlock = s.catchClause?.block;
    const assigned = catchBlock && !fin ? this.assignedLocals([catchBlock], env) : [];
    const after = this.afterFunction(assigned, env, rest);
    // A try at the end of a function whose result excludes undefined: tsc has
    // proved its block never finishes normally, so finishing it is dead too.
    const blockEnd = this.fallsOff(rest);
    const done: Cont = { run: () => C.val(C.undef), cheap: true, dead: blockEnd };
    const settled = env.clone();
    settled.snaps = [];  // the try block ran some way, so no snapshot survives it

    let finName: string | undefined;
    let wrapFin = (x: C.Expr) => x;
    if (fin) {
      const name = this.fresh.temp("finally");
      const body = this.inside(C.undefinedTy, () => this.stmt(fin, settled.clone(), done, {}));
      wrapFin = (x) => ({ e: "let", x: name, rhs: C.val({ v: "lam", params: [], ret: C.undefinedTy, body }), body: x });
      finName = name;
    }
    const thenFin = (k: () => C.Expr): C.Expr =>
      finName ? { e: "let", x: "_", rhs: C.app(C.v(finName), []), body: k() } : k();

    // A tracked exception's payload names the jump.
    const dispatch = (c: string, kinds: Set<Jump>, e: Env): C.Expr => {
      const arms: { p: C.Pattern; body: C.Expr }[] = [];
      if (kinds.has("return")) {
        const v = this.fresh.temp("v");
        const ret = j.ret ?? ((x: C.Value) => C.val(x));
        arms.push({ p: { p: "fields", tok: "%Return", fields: [{ key: { pos: 0 }, p: { p: "var", x: v } }] }, body: ret(C.v(v)) });
      }
      if (kinds.has("break")) arms.push({ p: { p: "type", ty: { t: "token", tok: "%Break" } }, body: this.jump(j.brk, e) });
      if (kinds.has("continue")) arms.push({ p: { p: "type", ty: { t: "token", tok: "%Continue" } }, body: this.jump(j.cont, e) });
      return { e: "match", v: C.v(c), arms };
    };
    const teArm = (kinds: Set<Jump>, e: Env, runFin: boolean): { p: C.Pattern; body: C.Expr }[] => {
      if (kinds.size === 0) return [];
      const c = this.fresh.temp("c");
      const body = runFin ? thenFin(() => dispatch(c, kinds, e)) : dispatch(c, kinds, e);
      return [{ p: { p: "fields", tok: C.teToken, fields: [{ key: C.ueKey, p: { p: "var", x: c } }] }, body }];
    };

    const tryKinds = jumpKinds(s.tryBlock);
    const tryBody = this.guarded(tryKinds, () => this.stmt(s.tryBlock, env.clone(), done, this.raising(tryKinds)), !blockEnd);
    const outcome = this.fresh.temp("o");
    const arms: { p: C.Pattern; body: C.Expr }[] = [];

    if (s.catchClause) {
      const catchEnv = settled.clone();
      let binder: C.Pattern = { p: "fields", tok: C.ueToken, fields: [] };
      const decl = s.catchClause.variableDeclaration;
      if (decl) {
        if (!ts.isIdentifier(decl.name)) throw new Unsupported("destructuring in catch", decl);
        const sym = this.symbol(decl.name);
        if (this.cells.has(sym)) throw new Unsupported("reassigned catch variable", decl);
        const x = this.fresh.local(decl.name.text);
        catchEnv.locals.set(sym, { core: x, known: [this.checker.getTypeOfSymbol(sym)] });
        binder = { p: "fields", tok: C.ueToken, fields: [{ key: C.ueKey, p: { p: "var", x } }] };
      }
      let handler: C.Expr;
      if (!fin) {
        handler = this.stmt(s.catchClause.block, catchEnv, after.cont, j);
      } else {
        // The catch block runs inside a leto of its own, so finally follows it.
        const catchKinds = jumpKinds(s.catchClause.block);
        const caught = this.guarded(catchKinds, () => this.stmt(s.catchClause!.block, catchEnv, done, this.raising(catchKinds)), !blockEnd);
        const o2 = this.fresh.temp("o");
        const z = this.fresh.temp("z");
        handler = {
          e: "leto", x: o2, rhs: caught,
          body: thenFin(() => ({ e: "match", v: C.v(o2), arms: [
            { p: { p: "fields", tok: C.ueToken, fields: [{ key: C.ueKey, p: { p: "var", x: z } }] }, body: { e: "raise", v: C.v(z) } },
            ...teArm(catchKinds, settled.clone(), false),
            ...(this.fallsOff(rest) ? [] : [{ p: { p: "wild" } as C.Pattern, body: after.cont.run(settled.clone()) }]),
          ] })),
        };
      }
      arms.push({ p: binder, body: handler });
    } else {
      // try/finally with no catch: run finally, then raise the exception again.
      const z = this.fresh.temp("z");
      arms.push({
        p: { p: "fields", tok: C.ueToken, fields: [{ key: C.ueKey, p: { p: "var", x: z } }] },
        body: thenFin(() => ({ e: "raise", v: C.v(z) })),
      });
    }
    arms.push(...teArm(tryKinds, settled.clone(), true));
    // The try block finished normally.
    if (!this.fallsOff(rest)) arms.push({ p: { p: "wild" }, body: thenFin(() => after.cont.run(settled.clone())) });
    return after.wrap(wrapFin({ e: "leto", x: outcome, rhs: tryBody, body: { e: "match", v: C.v(outcome), arms } }));
  }

  private jump(target: Cont | undefined, e: Env): C.Expr {
    if (!target) throw new Unsupported("break or continue outside a loop", undefined);
    return target.run(e);
  }

  // Jumps inside a try or catch block: each raises a tracked exception naming
  // itself. Only the kinds the block uses are present.
  private raising(kinds: Set<Jump>): Jumps {
    // raise_TE v makes the row TE(v) itself (main_named App. C.5), so the
    // payload is raised as it is.
    const raise = (tok: string, fields: C.Init[]): C.Expr => {
      const seq = new Seq(this.fresh);
      const payload = seq.bind({ e: "new", tok, fields });
      return seq.done({ e: "raise", v: payload, tracked: true });
    };
    const out: Jumps = {};
    if (kinds.has("return")) out.ret = (v) => raise("%Return", [{ key: { pos: 0 }, mode: "imm", ty: this.retTy, v }]);
    if (kinds.has("break")) out.brk = { run: () => raise("%Break", []), cheap: false };
    if (kinds.has("continue")) out.cont = { run: () => raise("%Continue", []), cheap: false };
    return out;
  }

  // The payload of a tracked exception for these jumps.
  private ctlTy(kinds: Set<Jump>): C.Ty {
    const tok = (t: string): C.Ty => ({ t: "token", tok: t });
    const parts: C.Ty[] = [];
    if (kinds.has("return"))
      parts.push(C.and([tok("%Return"), { t: "row", open: false, fields: [{ key: { pos: 0 }, mode: "imm", ty: this.retTy }] }]));
    if (kinds.has("break")) parts.push(tok("%Break"));
    if (kinds.has("continue")) parts.push(tok("%Continue"));
    return C.or(parts);
  }

  // Translate a try or catch block: the local functions built inside it end in
  // undefined, if the block can finish normally ([completes]), or, when it
  // jumps, a tracked exception.
  private guarded(kinds: Set<Jump>, f: () => C.Expr, completes = true): C.Expr {
    const te: C.Ty = C.and([{ t: "token", tok: C.teToken }, { t: "row", open: false, fields: [{ key: C.ueKey, mode: "imm", ty: this.ctlTy(kinds) }] }]);
    const normal = completes ? [C.undefinedTy] : [];
    return this.inside(C.or([...normal, ...(kinds.size ? [te] : [])]), f);
  }

  private inside(resultTy: C.Ty, f: () => C.Expr): C.Expr {
    const saved = this.resultTy;
    this.resultTy = resultTy;
    try {
      return f();
    } finally {
      this.resultTy = saved;
    }
  }

  private ifStmt(s: ts.IfStatement, env: Env, rest: Cont, j: Jumps): C.Expr {
    const thenExits = exits(s.thenStatement);
    const elseExits = s.elseStatement ? exits(s.elseStatement) : false;
    // A missing else is its continuation, so a cheap continuation stays cheap.
    const branch = (stmt: ts.Statement | undefined, k: Cont): Cont =>
      stmt ? { run: (e) => this.stmt(stmt, e, k, j), cheap: false } : k;
    if (thenExits && elseExits) return this.cond(s.expression, env, branch(s.thenStatement, unreachable), branch(s.elseStatement, unreachable));
    // One branch always exits, so the rest of the block runs only after the
    // other: it goes there, and that branch's narrowing carries into it.
    if (thenExits) return this.cond(s.expression, env, branch(s.thenStatement, unreachable), branch(s.elseStatement, rest));
    if (elseExits) return this.cond(s.expression, env, branch(s.thenStatement, rest), branch(s.elseStatement, unreachable));
    if (rest.cheap) return this.cond(s.expression, env, branch(s.thenStatement, rest), branch(s.elseStatement, rest));

    // Both branches fall through: the rest becomes a join function over the
    // locals either branch assigns.
    const assigned = this.assignedLocals([s.thenStatement, s.elseStatement], env);
    const joinName = this.fresh.temp("join");
    const ends: Env[] = [];
    const call: Cont = {
      run: (e) => { ends.push(e); return C.app(C.v(joinName), assigned.map((sym) => C.v(e.locals.get(sym)!.core))); },
      cheap: true,
    };
    const match = this.cond(s.expression, env, branch(s.thenStatement, call), branch(s.elseStatement, call));
    const { params, env: joinEnv } = this.entryEnv(assigned, env);
    // A snapshot from before the if survives the join only if no branch
    // invalidated it.
    joinEnv.snaps = env.snaps.filter((sn) => ends.every((e) => e.snaps.includes(sn)));
    const lam: C.Lam = { v: "lam", params, ret: this.resultTy, body: rest.run(joinEnv) };
    return { e: "let", x: joinName, rhs: C.val(lam), body: match };
  }

  // The rest of a block as a function over [assigned], for code that reaches
  // it from several places. A cheap rest is used as it is.
  private afterFunction(assigned: ts.Symbol[], env: Env, rest: Cont): { cont: Cont; wrap: (x: C.Expr) => C.Expr } {
    const args = (e: Env) => assigned.map((sym) => C.v(e.locals.get(sym)!.core));
    if (rest.cheap) return { cont: rest, wrap: (x) => x };
    const name = this.fresh.temp("after");
    const a = this.entryEnv(assigned, env);
    a.env.snaps = [];
    const lam: C.Lam = { v: "lam", params: a.params, ret: this.resultTy, body: rest.run(a.env) };
    return {
      cont: { run: (e) => C.app(C.v(name), args(e)), cheap: true },
      wrap: (x) => ({ e: "let", x: name, rhs: C.val(lam), body: x }),
    };
  }

  // The parameters of a join or loop function, one per assigned local at its
  // declared type, and the environment inside it.
  private entryEnv(assigned: ts.Symbol[], env: Env): { params: { x: string; ty: C.Ty }[]; env: Env } {
    const inner = env.clone();
    const params = assigned.map((sym) => {
      const x = this.fresh.local(sym.name);
      inner.locals.set(sym, { core: x, known: this.localTypes(sym) });
      return { x, ty: this.localTy(sym) };
    });
    return { params, env: inner };
  }

  private forStmt(s: ts.ForStatement, env: Env, rest: Cont, j: Jumps): C.Expr {
    // for (let i ...) gives each iteration its own i (perIteration below).
    const init = s.initializer;
    const perIteration = init && ts.isVariableDeclarationList(init) && init.flags & ts.NodeFlags.Let
      ? init.declarations.flatMap((d) => bindingNames(d.name)).map((id) => this.symbol(id))
      : [];
    const go = (e: Env) => this.loop(s.condition, s.statement, s.incrementor, e, rest, j, false, perIteration);
    if (!s.initializer) return go(env);
    if (ts.isVariableDeclarationList(s.initializer)) {
      const seq = new Seq(this.fresh);
      this.varDecls(s.initializer, env, seq);
      return seq.done(go(env));
    }
    return this.exprStmt(s.initializer, env, { run: go, cheap: false });
  }

  // while (c) body, and for (; c; update) body:
  //
  //   let %after = fun (assigned) -> <rest> in
  //   let rec %loop = fun (assigned) ->
  //     match c with true -> <body, then %loop(...)> | _ -> %after(...)
  //   in %loop(...)
  //
  // do body while (c) runs the body first, and its continue goes to the test.
  //
  // A for loop's let variables are per iteration: JavaScript gives each
  // iteration a copy, made before the update runs, so a closure created in an
  // iteration keeps that iteration's value. A variable a closure captures is
  // a cell (cellsOf); for those, the loop function takes the value and makes
  // a fresh cell on entry, and the update runs on a fresh copy too.
  private loop(c: ts.Expression | undefined, body: ts.Statement, update: ts.Expression | undefined,
    env: Env, rest: Cont, j: Jumps, doWhile: boolean, perIteration: ts.Symbol[] = []): C.Expr {
    const assigned = this.assignedLocals([c, body, update], env);
    const copied = perIteration.filter((sym) => env.locals.get(sym)?.cell);
    const after = this.afterFunction(assigned, env, rest);
    const loopName = this.fresh.temp("loop");
    const l = this.entryEnv(assigned, env);
    // Each iteration may follow writes from the last one, so no snapshot from
    // before the loop is trusted inside it.
    l.env.snaps = [];
    // The call to the next iteration: the copied cells' values, then the
    // assigned locals.
    const callLoop = (e: Env): C.Expr => {
      const s2 = new Seq(this.fresh);
      const vals = copied.map((sym) => s2.bind({ e: "read", v: C.v(e.locals.get(sym)!.core), key: C.name(C.contents) }));
      return s2.done(C.app(C.v(loopName), [...vals, ...assigned.map((sym) => C.v(e.locals.get(sym)!.core))]));
    };
    const fresh = (e: Env, s2: Seq): Env => {
      const e2 = e.clone();
      for (const sym of copied) {
        const v = s2.bind({ e: "read", v: C.v(e.locals.get(sym)!.core), key: C.name(C.contents) });
        const cell = this.fresh.local(sym.name);
        s2.named(cell, this.newCell(sym, v));
        e2.locals.set(sym, { core: cell, known: this.localTypes(sym), cell: true });
      }
      e2.afterWrite(C.contents);
      return e2;
    };
    const again: Cont = { run: callLoop, cheap: copied.length === 0 };
    const check: Cont = { run: (e) => this.cond(c!, e, again, after.cont), cheap: false };
    const next: Cont = doWhile ? check : update
      ? { run: (e) => { const s2 = new Seq(this.fresh); const e2 = fresh(e, s2); return s2.done(this.exprStmt(update, e2, again)); }, cheap: false }
      : again;
    const valueParams = copied.map((sym) => ({ sym, x: this.fresh.temp("v"), ty: this.types.ty(this.checker.getTypeOfSymbol(sym)) }));
    const entry = new Seq(this.fresh);
    for (const p of valueParams) {
      const cell = this.fresh.local(p.sym.name);
      entry.named(cell, this.newCell(p.sym, C.v(p.x)));
      l.env.locals.set(p.sym, { core: cell, known: this.localTypes(p.sym), cell: true });
    }
    const jumps = this.loopJumps(j, after.cont, next);
    const iterate: Cont = { run: (e) => this.stmt(body, e, next, jumps), cheap: false };
    const lamBody = entry.done(c && !doWhile ? this.cond(c, l.env, iterate, after.cont) : iterate.run(l.env));
    const params = [...valueParams.map((p) => ({ x: p.x, ty: p.ty })), ...l.params];
    const lam: C.Lam = { v: "lam", params, ret: this.resultTy, body: lamBody };
    const ty: C.Ty = { t: "arrow", params: params.map((p) => p.ty), ret: this.resultTy };
    return after.wrap({ e: "letrec", binds: [{ x: loopName, ty, lam }], body: callLoop(env) });
  }

  // The jumps inside a loop's body: break and continue are the loop's, and a
  // label on the loop names them too.
  private loopJumps(j: Jumps, brk: Cont, cont: Cont): Jumps {
    const labels = j.pending ? new Map(j.labels ?? []).set(j.pending, { brk, cont }) : j.labels;
    return { ...j, brk, cont, labels, pending: undefined };
  }

  // for (const x of xs), over an array: an indexed loop, as main_named
  // translates Python's for over a list (App. C.2):
  //
  //   let rec %loop = fun (%i, assigned) ->
  //     match num.lt(%i, array.length(xs)) with
  //     | true -> let x = array.get(xs, %i) in <body, then %loop(%i + 1, ...)>
  //     | _ -> %after(...)
  //
  // The element read is cast where a use needs it, since get may return
  // undefined; here it cannot, as %i is below the length.
  private forOf(s: ts.ForOfStatement, env: Env, rest: Cont, j: Jumps): C.Expr {
    const ch = this.checker;
    if (s.awaitModifier) throw new Unsupported("for await", s);
    const iterTs = ch.getTypeAtLocation(s.expression);
    if (!ch.isArrayType(iterTs)) throw new Unsupported("for...of over a value that is not an array", s.expression);
    const init = s.initializer;
    if (!ts.isVariableDeclarationList(init) || init.declarations.length !== 1)
      throw new Unsupported("for...of without a single declaration", init);
    const decl = init.declarations[0];
    const elem = ch.getTypeArguments(iterTs as ts.TypeReference)[0];
    const elemTy = this.types.ty(elem);
    const seq = new Seq(this.fresh);
    const arr = this.bound({ v: this.use(this.expr(s.expression, env, seq), iterTs, seq), decl: [iterTs] }, seq).v;
    const assigned = this.assignedLocals([s.statement], env);
    const after = this.afterFunction(assigned, env, rest);
    const loopName = this.fresh.temp("loop");
    const i = this.fresh.temp("i");
    const l = this.entryEnv(assigned, env);
    l.env.snaps = [];
    const args = (e: Env, index: C.Value) => [index, ...assigned.map((sym) => C.v(e.locals.get(sym)!.core))];
    const next: Cont = {
      run: (e) => {
        const s2 = new Seq(this.fresh);
        const i2 = this.prim("num.add", [C.v(i), { v: "num", n: 1 }], s2);
        return s2.done(C.app(C.v(loopName), args(e, i2)));
      },
      cheap: false,
    };
    const jumps = this.loopJumps(j, after.cont, next);
    const s3 = new Seq(this.fresh);
    const n = this.primCall("array.length", [elemTy], [arr], s3);
    const more = this.prim("num.lt", [C.v(i), n], s3);
    const iterEnv = l.env.clone();
    const s4 = new Seq(this.fresh);
    const x = this.primCall("array.get", [elemTy], [arr, C.v(i)], s4);
    const item: R = { v: x, decl: [...members(elem), ch.getUndefinedType()], narrow: elem };
    item.entry = this.ctx.report.narrowText(decl.name, `${ch.typeToString(elem)} | undefined`, ch.typeToString(elem));
    this.bindPattern(decl.name, item, iterEnv, s4, true);
    const iterate = s4.done(this.stmt(s.statement, iterEnv, next, jumps));
    const lamBody = s3.done({ e: "match", v: more, arms: [
      { p: { p: "type", ty: { t: "lit", bool: true } }, body: iterate },
      { p: { p: "wild" }, body: after.cont.run(l.env.clone()) },
    ] });
    const params = [{ x: i, ty: C.float }, ...l.params];
    const lam: C.Lam = { v: "lam", params, ret: this.resultTy, body: lamBody };
    const ty: C.Ty = { t: "arrow", params: params.map((p) => p.ty), ret: this.resultTy };
    return seq.done(after.wrap({ e: "letrec", binds: [{ x: loopName, ty, lam }], body: C.app(C.v(loopName), args(env, { v: "num", n: 0 })) }));
  }

  // switch (x) { case a: ... }: a chain of matches on x, one per group of
  // cases sharing a body, ending in the default or after the switch. A case
  // body that falls through into the next is a local function both enter, as
  // main_named's C front end handles switch with fall-through; one that
  // always exits is translated in its match arm, where its narrowing holds.
  // break leaves the switch.
  private switchStmt(s: ts.SwitchStatement, env: Env, rest: Cont, j: Jumps): C.Expr {
    const ch = this.checker;
    interface Group { tests: ts.Expression[]; isDefault: boolean; body: ts.Statement[] }
    const groups: Group[] = [];
    let pending: Group = { tests: [], isDefault: false, body: [] };
    s.caseBlock.clauses.forEach((c, idx, all) => {
      if (ts.isDefaultClause(c)) pending.isDefault = true;
      else pending.tests.push(c.expression);
      if (c.statements.length > 0 || idx === all.length - 1) {
        groups.push({ ...pending, body: [...c.statements] });
        pending = { tests: [], isDefault: false, body: [] };
      }
    });
    for (const g of groups)
      for (const t of g.tests)
        if (!isLiteral(skipParens(t)) && !isEnumMember(ch, skipParens(t)))
          throw new Unsupported("switch case that is not a literal", t);
    const assigned = this.assignedLocals(s.caseBlock.clauses.flatMap((c) => [...c.statements]), env);
    const after = this.afterFunction(assigned, env, rest);
    const inner: Jumps = { ...j, brk: after.cont, pending: undefined };
    const n = groups.length;
    const falls = groups.map((g) => !g.body.some(exits));
    const shared = groups.map((_, i) => i > 0 && falls[i - 1]);
    const names = groups.map((_, i) => (shared[i] ? this.fresh.temp("case") : ""));
    const args = (e: Env) => assigned.map((sym) => C.v(e.locals.get(sym)!.core));
    const entry = (i: number): Cont =>
      shared[i]
        ? { run: (e) => C.app(C.v(names[i]), args(e)), cheap: true }
        : { run: (e) => this.block(groups[i].body, 0, e, end(i), inner), cheap: false };
    const end = (i: number): Cont => (falls[i] ? (i + 1 < n ? entry(i + 1) : after.cont) : unreachable);

    // The subject: a local or a path is tested in place, so each match
    // narrows it; anything else is evaluated once.
    const seq = new Seq(this.fresh);
    const subj = skipParens(s.expression);
    const inPlace = (ts.isIdentifier(subj) && env.locals.has(this.symbol(subj))) || !!this.pathOf(subj, env);
    const value = inPlace ? undefined : this.bound(this.expr(subj, env, seq), seq);
    const defaultAt = groups.findIndex((g) => g.isDefault);
    const chain = (k: number): Cont => {
      if (k === n) return defaultAt >= 0 ? entry(defaultAt) : after.cont;
      const g = groups[k];
      if (g.tests.length === 0) return chain(k + 1);
      const lits = g.tests.map((t) => ch.getTypeAtLocation(t));
      const test: Test = {
        subject: subj, negate: false, lits, value,
        pattern: C.or(lits.map((t) => this.types.ty(t))),
        split: (m) => {
          const hits = lits.map((t) => splitBy(ch, m, t));
          const hit = hits.flatMap((h) => h[0]);
          return [hit, hits.every((h) => h[1].length > 0) ? [m] : []];
        },
      };
      return { run: (e) => this.matchTest(test, e, entry(k), chain(k + 1)), cheap: false };
    };
    // The shared bodies are defined first, from the last, so each can call
    // the next.
    let body = chain(0).run(env);
    for (let i = n - 1; i >= 0; i--) {
      if (!shared[i]) continue;
      const e = this.entryEnv(assigned, env);
      e.env.snaps = [];
      const lam: C.Lam = { v: "lam", params: e.params, ret: this.resultTy, body: this.block(groups[i].body, 0, e.env, end(i), inner) };
      body = { e: "let", x: names[i], rhs: C.val(lam), body };
    }
    return seq.done(after.wrap(body));
  }

  // The locals declared outside [nodes], and renamed on assignment, that
  // [nodes] assign. Cells and globals are written in place, so they are not
  // parameters of a join.
  private assignedLocals(nodes: (ts.Node | undefined)[], env: Env): ts.Symbol[] {
    const found: ts.Symbol[] = [];
    const visit = (n: ts.Node): void => {
      const lhs = assignedIdentifier(n);
      if (lhs) {
        const sym = this.checker.getSymbolAtLocation(lhs);
        const local = sym && env.locals.get(sym);
        if (sym && local && !local.cell && !found.includes(sym)) found.push(sym);
      }
      // Destructuring declarations of var names are assignments too.
      if (ts.isVariableDeclarationList(n) && !(n.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const)))
        for (const d of n.declarations)
          for (const id of bindingNames(d.name)) {
            const sym = this.checker.getSymbolAtLocation(id);
            const local = sym && env.locals.get(sym);
            if (sym && local && !local.cell && !found.includes(sym)) found.push(sym);
          }
      if (ts.isArrayLiteralExpression(n) || ts.isObjectLiteralExpression(n)) {
        // [a, b] = ... assigns a and b.
        const parent = n.parent;
        if (ts.isBinaryExpression(parent) && parent.left === n && parent.operatorToken.kind === ts.SyntaxKind.EqualsToken)
          for (const id of patternTargets(n)) {
            const sym = this.checker.getSymbolAtLocation(id);
            const local = sym && env.locals.get(sym);
            if (sym && local && !local.cell && !found.includes(sym)) found.push(sym);
          }
      }
      if (!isFunctionNode(n)) ts.forEachChild(n, visit);
    };
    for (const n of nodes) if (n) visit(n);
    return found;
  }

  // --- conditions -----------------------------------------------------------------------

  // Branch on a condition. &&, || and ! become nested matches; a continuation
  // needed on two paths is bound once as a local function and called twice.
  private cond(e0: ts.Expression, env: Env, onTrue: Cont, onFalse: Cont): C.Expr {
    const e = skipParens(e0);
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken)
      return this.cond(e.operand, env, onFalse, onTrue);
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
      const [wrap, f] = this.share(onFalse, env, e);
      return wrap(this.cond(e.left, env, { run: (e1) => this.cond(e.right, e1, onTrue, f), cheap: false }, f));
    }
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
      const [wrap, t] = this.share(onTrue, env, e);
      return wrap(this.cond(e.left, env, t, { run: (e1) => this.cond(e.right, e1, t, onFalse), cheap: false }));
    }
    const seq = new Seq(this.fresh);
    const test = this.test(e);
    if (test) return this.matchTest(test, env, onTrue, onFalse);
    const t = this.checker.getTypeAtLocation(e);
    if (!this.checker.isTypeAssignableTo(t, this.checker.getBooleanType()) || t.flags & ts.TypeFlags.Any)
      return this.truthy(e, t, env, onTrue, onFalse);
    const r = this.expr(e, env, seq);
    const b = this.use(r, this.checker.getBooleanType(), seq);
    return seq.done({
      e: "match", v: b,
      arms: [
        { p: { p: "type", ty: { t: "lit", bool: true } }, body: onTrue.run(env.clone()) },
        { p: { p: "wild" }, body: onFalse.run(env.clone()) },
      ],
    });
  }

  private matchTest(test: Test, env: Env, onTrue: Cont, onFalse: Cont): C.Expr {
    const seq = new Seq(this.fresh);
    const { value, pattern, onArm } = this.subject(test, env, seq);
    const yes = env.clone(), no = env.clone();
    onArm(yes, true);
    onArm(no, false);
    // The pattern arm is where the test holds; for !== that is the false branch.
    const [hit, miss] = test.negate ? [onFalse, onTrue] : [onTrue, onFalse];
    const arms: { p: C.Pattern; body: C.Expr }[] = [{ p: { p: "type", ty: pattern }, body: hit.run(yes) }];
    if (!this.fallsOff(miss)) arms.push({ p: { p: "wild" }, body: miss.run(no) });
    return seq.done({ e: "match", v: value, arms });
  }

  // Whether continuing with k falls off the end of a function whose result
  // excludes undefined. Such a path gets no arm: "except at the end of a
  // function whose result excludes None, where exhaustiveness decides"
  // (main_named Sec. 7.3). tsc has proved the path is never taken, and the
  // core accepts the match only if it can prove the same.
  private fallsOff(k: Cont): boolean {
    const ch = this.checker;
    return !!k.dead || (!!k.end && this.resultTy === this.retTy && !ch.isTypeAssignableTo(ch.getUndefinedType(), this.retTs));
  }

  private share(k: Cont, env: Env, condition: ts.Expression): [(x: C.Expr) => C.Expr, Cont] {
    if (k.cheap) return [(x) => x, k];
    const name = this.fresh.temp("k");
    const inner = env.clone();
    // The shared code runs after some of the condition has run, so it may
    // follow a call that invalidated a snapshot.
    if (hasCall(condition)) inner.afterCall();
    const lam: C.Lam = { v: "lam", params: [], ret: this.resultTy, body: k.run(inner) };
    return [(x) => ({ e: "let", x: name, rhs: C.val(lam), body: x }), { run: () => C.app(C.v(name), []), cheap: true }];
  }

  // if (x) on a value that is not a boolean. JavaScript's falsy values are
  // false, "", 0, NaN, null, and undefined. Without numbers in x's type, the
  // test is a match on false | "" | 0 | null | undefined, so the core narrows x
  // as tsc does. A number could be NaN, which no literal type names, so then
  // the test calls the trusted primitive prim.truthy, and tsc's narrowing in
  // each branch becomes casts at the uses that need it.
  private needsTruthyPrimitive(t: ts.Type): boolean {
    const F = ts.TypeFlags;
    return members(t).some((m) => !!(m.flags & (F.Any | F.Unknown | F.TypeParameter | F.BigIntLike | F.ESSymbolLike | F.Number)));
  }

  private truthy(e: ts.Expression, t: ts.Type, env: Env, onTrue: Cont, onFalse: Cont, value?: R): C.Expr {
    const ch = this.checker;
    const F = ts.TypeFlags;
    if (!this.needsTruthyPrimitive(t)) {
      const falsyTs = [ch.getFalseType(), ch.getStringLiteralType(""), ch.getNumberLiteralType(0), ch.getNullType(), ch.getUndefinedType()];
      const pattern = C.or([{ t: "lit", bool: false }, { t: "lit", str: "" }, { t: "lit", num: 0 }, C.nullTy, C.undefinedTy]);
      const split = (m: ts.Type): [ts.Type[], ts.Type[]] => {
        const hit = falsyTs.filter((f) => ch.isTypeAssignableTo(f, m) || ch.isTypeAssignableTo(m, f));
        const onlyFalsy = falsyTs.some((f) => ch.isTypeAssignableTo(m, f)) || !!(m.flags & F.Void);
        return [hit.length ? (onlyFalsy ? [m] : hit) : [], onlyFalsy ? [] : [m]];
      };
      return this.matchTest({ subject: e, pattern, split, negate: true, value }, env, onTrue, onFalse);
    }
    const seq = new Seq(this.fresh);
    const r = value ?? this.expr(e, env, seq);
    const b = this.prim("prim.truthy", [r.v], seq);
    return seq.done({
      e: "match", v: b,
      arms: [
        { p: { p: "type", ty: { t: "lit", bool: true } }, body: onTrue.run(env.clone()) },
        { p: { p: "wild" }, body: onFalse.run(env.clone()) },
      ],
    });
  }

  // typeof x === "string", x === "circle", x === null, x == null, and the
  // negated forms.
  private test(e: ts.Expression): Test | undefined {
    if (ts.isCallExpression(e) && e.arguments.length === 1 && !ts.isSpreadElement(e.arguments[0]) &&
        ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === "isArray") {
      const recv = e.expression.expression;
      const sym = this.checker.getSymbolAtLocation(recv);
      if (ts.isIdentifier(recv) && recv.text === "Array" && sym && isLibSymbol(sym))
        return { subject: e.arguments[0], pattern: { t: "token", tok: "Array" }, negate: false,
          split: m => this.checker.isArrayType(m) || this.checker.isTupleType(m) ? [[m], []] :
            m.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.Object | ts.TypeFlags.TypeParameter)
              ? [[m], [m]] : [[], [m]] };
    }
    if (!ts.isBinaryExpression(e)) return undefined;
    const ch = this.checker;
    const K = ts.SyntaxKind;
    const op = e.operatorToken.kind;
    const [l, r] = [skipParens(e.left), skipParens(e.right)];
    if (op === K.EqualsEqualsToken || op === K.ExclamationEqualsToken) {
      // x == null holds for null and undefined alike; no other loose equality
      // is in the subset.
      for (const [a, b] of [[l, r], [r, l]] as const) {
        if (b.kind === K.NullKeyword || (ts.isIdentifier(b) && b.text === "undefined")) {
          const nullish = (m: ts.Type) => !!(m.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined | ts.TypeFlags.Void));
          return {
            subject: a, pattern: C.or([C.nullTy, C.undefinedTy]), negate: op === K.ExclamationEqualsToken,
            split: (m) => (m.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown) ? [[m], [m]] : nullish(m) ? [[m], []] : [[], [m]]),
          };
        }
      }
      throw new Unsupported("loose equality", e);
    }
    if (op === K.InstanceOfKeyword) {
      // x instanceof C: a test of C's brand, which no write can change
      // (main_named App. C.4), so the core narrows x.
      const inst = ch.getTypeAtLocation(r).getConstructSignatures()[0]?.getReturnType();
      if (!inst) throw new Unsupported("instanceof something that is not a class", e);
      return {
        subject: l, pattern: this.types.brandPattern(inst), negate: false,
        split: (m) => splitBy(ch, m, inst),
      };
    }
    if (op !== K.EqualsEqualsEqualsToken && op !== K.ExclamationEqualsEqualsToken) return undefined;
    const negate = op === K.ExclamationEqualsEqualsToken;
    for (const [a, b] of [[l, r], [r, l]] as const) {
      if (ts.isTypeOfExpression(a) && ts.isStringLiteral(b)) {
        const p = this.typeofPattern(b.text, b);
        return { subject: a.expression, pattern: p.ty, split: p.split, negate };
      }
    }
    for (const [a, b] of [[l, r], [r, l]] as const) {
      if (isLiteral(b) || isEnumMember(ch, b)) {
        const litTs = ch.getTypeAtLocation(b);
        return {
          subject: a, pattern: this.types.ty(litTs), negate, lits: [litTs],
          split: (m) => splitBy(ch, m, litTs),
        };
      }
    }
    return undefined;
  }

  private typeofPattern(tag: string, node: ts.Node): { ty: C.Ty; split: (t: ts.Type) => [ts.Type[], ts.Type[]] } {
    const ch = this.checker;
    const by = (target: ts.Type) => (m: ts.Type) => splitBy(ch, m, target);
    switch (tag) {
      case "string": return { ty: C.str, split: by(ch.getStringType()) };
      case "number": return { ty: C.float, split: by(ch.getNumberType()) };
      case "boolean": return { ty: C.bool, split: by(ch.getBooleanType()) };
      case "undefined": return { ty: C.undefinedTy, split: by(ch.getUndefinedType()) };
      case "object": {
        const isObj = (m: ts.Type) => !!(m.flags & ts.TypeFlags.Null)
          || (!!(m.flags & ts.TypeFlags.Object) && m.getCallSignatures().length === 0);
        return {
          // Every row but undefined's, which is bare (D2); null's is one.
          ty: C.and([C.anyRow, C.not(C.undefinedTy)]),
          split: (m) => (isObj(m) ? [[m], []] : m.flags & (ts.TypeFlags.Unknown | ts.TypeFlags.Any) ? [[m], [m]] : [[], [m]]),
        };
      }
      default: throw new Unsupported(`typeof test for "${tag}"`, node);
    }
  }

  // What a test matches on, and how each arm's environment learns the result.
  // A local is matched directly: the core narrows the variable itself. A path
  // (a field, or a cell's contents) is read once into a snapshot, and later
  // reads use the snapshot.
  //
  // A test of a local's field against a literal, x.kind === "circle", matches
  // on x itself with the pattern {kind: "circle"}, so the core narrows x and
  // reading x's other fields needs no cast. That needs the field to be
  // immutable (main_named Remark 5.2), or its type in each member of x's
  // union to fall wholly on one side of the test (Rule 5.1). A mut field's
  // type never changes, so its contents then say which member x is in.
  private subject(test: Test, env: Env, seq: Seq):
    { value: C.Value; pattern: C.Ty; onArm: (e: Env, hit: boolean) => void } {
    const ch = this.checker;
    const x = skipParens(test.subject);
    const splitAll = (known: ts.Type[], hit: boolean, split = test.split) =>
      known.flatMap((m) => split(m)[hit ? 0 : 1]);
    const narrowLocal = (sym: ts.Symbol, local: Local, split = test.split) =>
      (e: Env, hit: boolean) => e.locals.set(sym, { core: local.core, known: splitAll(local.known, hit, split) });
    if (test.value) return { value: test.value.v, pattern: test.pattern, onArm: () => {} };
    if (ts.isIdentifier(x)) {
      const sym = ch.getSymbolAtLocation(x);
      const local = sym && env.locals.get(sym);
      if (sym && local && !local.cell) return { value: C.v(local.core), pattern: test.pattern, onArm: narrowLocal(sym, local) };
    }
    if (test.lits && ts.isPropertyAccessExpression(x) && ts.isIdentifier(skipParens(x.expression))) {
      const sym = ch.getSymbolAtLocation(skipParens(x.expression));
      const local = sym && env.locals.get(sym);
      const prop = ch.getSymbolAtLocation(x.name);
      const lits = test.lits;
      const f = x.name.text;
      const split = (m: ts.Type): [ts.Type[], ts.Type[]] => {
        const p = ch.getPropertyOfType(m, f);
        if (!p) return [[], [m]];
        const parts = lits.map((lit) => splitBy(ch, ch.getTypeOfSymbol(p), lit));
        return [parts.some((h) => h[0].length) ? [m] : [], parts.every((h) => h[1].length) ? [m] : []];
      };
      // Each member has the field, and the test sends it to one arm only.
      const decides = (m: ts.Type) => !!ch.getPropertyOfType(m, f) && split(m).flat().length === 1;
      if (sym && local && !local.cell && prop && local.known.every(isObjectish)
        && (isClassReadonly(prop) || local.known.every(decides))) {
        // A read-only view, as a pattern demands.
        const pattern: C.Ty = { t: "row", open: true, fields: [{ key: C.name(f), mode: "ro", ty: test.pattern }] };
        return { value: C.v(local.core), pattern, onArm: narrowLocal(sym, local, split) };
      }
    }
    const path = this.pathOf(x, env);
    const r = this.expr(x, env, seq);
    if (!path) return { value: r.v, pattern: test.pattern, onArm: () => {} };
    return {
      value: r.v,
      pattern: test.pattern,
      onArm: (e, hit) => e.addSnap({ root: path.root, fields: path.fields, value: r.v, known: splitAll(r.decl, hit), immutable: path.immutable }),
    };
  }

  // --- expressions ----------------------------------------------------------------------

  private expr(e0: ts.Expression, env: Env, seq: Seq): R {
    const e = skipParens(e0);
    const ch = this.checker;
    const given = this.override.get(e);
    if (given) return given;
    if (ts.isOptionalChain(e) && isChainEnd(e) && !this.chainDone.has(e)) return this.optionalChain(e, env, seq);
    const here = () => [ch.getTypeAtLocation(e)];
    if (ts.isNumericLiteral(e)) return { v: { v: "num", n: Number(e.text) }, decl: here() };
    if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return { v: { v: "str", s: e.text }, decl: here() };
    if (e.kind === ts.SyntaxKind.TrueKeyword) return { v: { v: "bool", b: true }, decl: here() };
    if (e.kind === ts.SyntaxKind.FalseKeyword) return { v: { v: "bool", b: false }, decl: here() };
    if (e.kind === ts.SyntaxKind.NullKeyword) return { v: { v: "null" }, decl: here() };
    if (ts.isIdentifier(e)) return this.ident(e, env, seq);
    if (ts.isPropertyAccessExpression(e)) return this.read(e, env, seq);
    if (ts.isElementAccessExpression(e)) return this.readElement(e, env, seq);
    if (ts.isCallExpression(e)) return this.call(e, env, seq);
    if (ts.isNewExpression(e)) return this.newExpr(e, env, seq);
    if (ts.isBinaryExpression(e) && isAssignmentOp(e.operatorToken.kind)) return this.assignment(e, env, seq);
    if ((ts.isPrefixUnaryExpression(e) || ts.isPostfixUnaryExpression(e))
      && (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken))
      return this.assignment(e, env, seq);
    if (ts.isBinaryExpression(e)) return this.binary(e, env, seq);
    if (ts.isPrefixUnaryExpression(e)) return this.unary(e, env, seq);
    if (ts.isConditionalExpression(e)) {
      // c ? a : b: a match producing a value, as an if is a match.
      const t = this.fresh.temp("t");
      const resTs = ch.getTypeAtLocation(e);
      const branch = (x: ts.Expression): Cont => ({
        run: (e2) => { const s2 = new Seq(this.fresh); const r = this.expr(x, e2, s2); return s2.done(C.val(this.use(r, resTs, s2))); },
        cheap: false,
      });
      seq.named(t, this.inside(this.types.ty(resTs), () => this.cond(e.condition, env, branch(e.whenTrue), branch(e.whenFalse))));
      if (hasCall(e)) env.afterCall();
      return { v: C.v(t), decl: members(resTs) };
    }
    if (ts.isVoidExpression(e)) {
      // void e: e for its effects, then undefined.
      this.expr(e.expression, env, seq);
      return { v: C.undef, decl: [ch.getUndefinedType()] };
    }
    if (ts.isTypeOfExpression(e)) {
      const r = this.expr(e.expression, env, seq);
      return { v: this.prim("prim.typeof", [r.v], seq), decl: [ch.getStringType()] };
    }
    if (ts.isObjectLiteralExpression(e)) return this.object(e, env, seq);
    if (ts.isArrayLiteralExpression(e)) return this.array(e, env, seq);
    if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) return this.closure(e, env, seq);
    if (ts.isAsExpression(e)) {
      // x as const changes only the type tsc gives a literal, which the
      // literal's construction reads (constructionType).
      if (ts.isConstTypeReference(e.type)) return this.expr(e.expression, env, seq);
      const target = ch.getTypeFromTypeNode(e.type);
      const tag = this.types.tagPart(target);
      if (!tag) throw new Unsupported("as to a type no run-time test can check", e);
      const r = this.expr(e.expression, env, seq);
      return { v: seq.bind({ e: "cast", ty: tag, v: r.v }), decl: [target], shallow: members(target).some(isObjectish) };
    }
    if (ts.isNonNullExpression(e)) {
      const r = this.expr(e.expression, env, seq);
      return { v: seq.bind({ e: "cast", ty: C.not(C.or([C.nullTy, C.undefinedTy])), v: r.v }), decl: here() };
    }
    if (ts.isTemplateExpression(e)) {
      // `a${x}b`: each substitution converted with String, then concatenated,
      // as + does with a string side.
      const s = ch.getStringType();
      let acc: C.Value | undefined = e.head.text ? { v: "str", s: e.head.text } : undefined;
      const append = (part: C.Value) => { acc = acc ? this.prim("str.concat", [acc, part], seq) : part; };
      for (const span of e.templateSpans) {
        const t = ch.getTypeAtLocation(span.expression);
        if (!this.isPrimitive(t)) throw new Unsupported("an object in a template string", span.expression);
        const r = this.expr(span.expression, env, seq);
        append(this.isString(t) ? this.use(r, s, seq) : this.prim("String", [r.v], seq));
        if (span.literal.text) append({ v: "str", s: span.literal.text });
      }
      return { v: acc ?? { v: "str", s: "" }, decl: [s] };
    }
    if (e.kind === ts.SyntaxKind.ThisKeyword) {
      if (!this.thisBinding) throw new Unsupported("this outside a class method", e);
      return { v: C.v(this.thisBinding.core), decl: [this.thisBinding.ts] };
    }
    throw new Unsupported(ts.SyntaxKind[e.kind], e);
  }

  private ident(id: ts.Identifier, env: Env, seq: Seq): R {
    return this.readSymbol(this.symbol(id), id, env, seq);
  }

  // A name in an expression: a local, a cell, a global, or a top-level function.
  private readSymbol(sym: ts.Symbol, node: ts.Node, env: Env, seq: Seq): R {
    const ch = this.checker;
    const declared = ch.getTypeOfSymbol(sym);
    const here = ch.getTypeAtLocation(node);
    const local = env.locals.get(sym);
    // A captured cell may have been declared without an initializer in
    // the enclosing function. Its original domain travels in the environment.
    if (local?.cell) return this.readPath(node, local.core, [C.contents], local.known, declared, here, env, seq);
    if (local) return this.known(node, C.v(local.core), local.known, declared, here, "local");
    if (ts.isIdentifier(node) && node.text === "undefined" && isLibSymbol(sym)) return { v: C.undef, decl: [ch.getUndefinedType()] };
    const target = sym.flags & ts.SymbolFlags.Alias ? ch.getAliasedSymbol(sym) : sym;
    const global = this.ctx.globalVars.get(target);
    if (global) {
      // A global holds undefined until it is initialized.
      const t = seq.bind({ e: "read", v: C.v(global), key: C.name(C.contents) });
      const decl = [...members(declared), ch.getUndefinedType()];
      const r: R = { v: t, decl };
      if (!decl.every((m) => ch.isTypeAssignableTo(m, here))) {
        r.narrow = here;
        r.entry = this.ctx.report.narrowText(node, `${ch.typeToString(declared)} | undefined`, ch.typeToString(here));
      }
      return r;
    }
    if (target.flags & ts.SymbolFlags.ValueModule) throw new Unsupported("a module used as a value", node);
    if (target.flags & ts.SymbolFlags.Class) throw new Unsupported("class used as a value", node);
    const fn = this.ctx.globals.of(target.valueDeclaration);
    if (fn) return { v: C.v(fn), decl: [ch.getTypeOfSymbol(target)] };
    if (fromLibrary(target)) throw new Unsupported(`the library value ${target.name} used as a value`, node);
    if ((target.declarations ?? []).filter(ts.isFunctionDeclaration).length > 1)
      throw new Unsupported("an overloaded function", node);
    if (target.flags & ts.SymbolFlags.Enum) throw new Unsupported("an enum object used as a value", node);
    const d = target.valueDeclaration;
    if (d && ts.isFunctionDeclaration(d)) throw new Unsupported("use of a nested function before its declaration", node);
    if (d && (ts.isVariableDeclaration(d) || ts.isParameter(d))) throw new Unsupported("reads a variable from an enclosing scope", node);
    throw new Unsupported(`identifier ${ts.isIdentifier(node) ? node.text : node.getText()}`, node);
  }

  // A value the core knows has the types [known], read where tsc says it has
  // type [here]. If the core already knows that much, the read is justified
  // by [how]; otherwise a use that needs [here] will cast. The comparison is
  // with what the core knows, not the declared type: a local declared without
  // an initializer may be undefined in the core where tsc has proved it is
  // assigned.
  private known(node: ts.Node, v: C.Value, known: ts.Type[], declared: ts.Type, here: ts.Type, how: "local" | "snapshot"): R {
    const ch = this.checker;
    const r: R = { v, decl: known };
    if (known.every((m) => ch.isTypeAssignableTo(m, here))) {
      if (this.narrower(here, declared)) this.ctx.report.narrow(node, declared, here, how);
    } else {
      r.narrow = here;
      const same = known.length === members(declared).length && known.every((m) => members(declared).includes(m));
      const seen = same ? ch.typeToString(declared) : known.map((m) => ch.typeToString(m)).join(" | ");
      r.entry = this.ctx.report.narrowText(node, seen, ch.typeToString(here));
    }
    return r;
  }

  // A read of root.fields: from a live snapshot if there is one, otherwise a
  // fresh read of the last field, already reached.
  private readPath(node: ts.Node, root: string, fields: string[], fresh: ts.Type[], declared: ts.Type, here: ts.Type,
    env: Env, seq: Seq): R {
    const ch = this.checker;
    const snap = env.snap(root, fields);
    if (snap) return this.known(node, snap.value, snap.known, declared, here, "snapshot");
    const t = seq.bind({ e: "read", v: C.v(root), key: C.name(fields[fields.length - 1]) });
    const r: R = { v: t, decl: fresh };
    if (!fresh.every((m) => ch.isTypeAssignableTo(m, here))) {
      r.narrow = here;
      r.entry = this.ctx.report.narrow(node, declared, here, "pending");
    }
    return r;
  }

  // o.f: from a live snapshot if there is one, otherwise a fresh read.
  private read(e: ts.PropertyAccessExpression, env: Env, seq: Seq): R {
    const ch = this.checker;
    const f = e.name.text;
    const objTs0 = ch.getTypeAtLocation(e.expression);
    const objTs = ts.isOptionalChain(e) ? ch.getNonNullableType(objTs0) : objTs0;
    const objSym = this.resolved(e.expression);
    // An enum member is its value.
    if (objSym && (objSym.flags & ts.SymbolFlags.Enum || (objSym.flags & ts.SymbolFlags.Alias && ch.getAliasedSymbol(objSym).flags & ts.SymbolFlags.Enum))) {
      // Its type is a literal type holding the value.
      const t = ch.getTypeAtLocation(e);
      if (t.flags & ts.TypeFlags.NumberLiteral) return { v: { v: "num", n: (t as ts.NumberLiteralType).value }, decl: [t] };
      if (t.flags & ts.TypeFlags.StringLiteral) return { v: { v: "str", s: (t as ts.StringLiteralType).value }, decl: [t] };
      throw new Unsupported("enum member without a constant value", e);
    }
    if (this.ctorFields && e.expression.kind === ts.SyntaxKind.ThisKeyword) {
      const sym = ch.getSymbolAtLocation(e.name);
      if (!sym || !env.locals.has(sym)) throw new Unsupported(`reading this.${f} before the instance exists`, e);
      return this.readSymbol(sym, e, env, seq);
    }
    const st = this.staticField(e);
    if (st) return this.readSymbol(st, e, env, seq);
    const member = this.namespaceMember(e);
    if (member) return this.readSymbol(member, e, env, seq);
    if (ts.isIdentifier(e.expression) && objSym && objSym.flags & ts.SymbolFlags.Class && !fromLibrary(objSym))
      throw new Unsupported("a static field", e);
    const lib = ts.isIdentifier(e.name) ? this.libMember(e.name) : undefined;
    if (lib && !(f === "length" && (this.isString(objTs) || ch.isArrayType(objTs) || ch.isTupleType(objTs)))) return this.libGet(e, lib, env, seq);
    if (f === "length" && this.isString(objTs)) {
      const r = this.expr(e.expression, env, seq);
      return { v: this.prim("str.length", [this.use(r, ch.getStringType(), seq)], seq), decl: [ch.getNumberType()] };
    }
    if (f === "length" && ch.isTupleType(objTs)) {
      this.expr(e.expression, env, seq);
      return { v: { v: "num", n: (objTs as ts.TupleTypeReference).target.fixedLength }, decl: [ch.getTypeAtLocation(e)] };
    }
    if (f === "length" && ch.isArrayType(objTs)) {
      const r = this.expr(e.expression, env, seq);
      const elem = ch.getTypeArguments(objTs as ts.TypeReference)[0];
      return { v: this.primCall("array.length", [this.types.ty(elem)], [this.use(r, objTs, seq)], seq), decl: [ch.getNumberType()] };
    }
    const d = dictInfo(ch, objTs);
    if (d && !ch.getPropertyOfType(objTs, f)) {
      const ro = this.expr(e.expression, env, seq);
      return this.dictGet(e, ro, { v: "str", s: f }, objTs, d.type, env, seq);
    }
    const acc = this.accessor(e);
    if (acc && e.expression.kind === ts.SyntaxKind.SuperKeyword) return this.superGetter(e, env, seq);
    if (acc) return this.getter(e, acc, acc.cls ? undefined : this.expr(e.expression, env, seq), env, seq);
    this.refuseDetachedMethod(e);
    const here = ch.getTypeAtLocation(e);
    const declared = this.declaredProperty(e);
    const path = this.pathOf(e, env);
    if (path && env.snap(path.root, path.fields)) {
      return this.readPath(e, path.root, path.fields, members(declared), declared, here, env, seq);
    }
    return this.readField(e, this.expr(e.expression, env, seq), seq);
  }

  // The getter or setter o.x or C.x reaches, if x is one of a class in the
  // program.
  private accessor(e: ts.PropertyAccessExpression): Accessor | undefined {
    const sym = this.checker.getSymbolAtLocation(e.name);
    if (!sym || !(sym.flags & (ts.SymbolFlags.GetAccessor | ts.SymbolFlags.SetAccessor))) return undefined;
    const d = sym.declarations?.find((x) => ts.isGetAccessor(x) || ts.isSetAccessor(x));
    if (!d || !ts.isClassDeclaration(d.parent) || d.getSourceFile().isDeclarationFile) return undefined;
    if (!isStatic(d as ts.ClassElement)) return { sym };
    const cls = this.checker.getSymbolAtLocation(d.parent.name!);
    return { sym, cls: cls && this.ctx.globals.typeName(cls) };
  }

  // A read through a getter: a call of the instance's slot get%x, or of the
  // class's static getter. It runs code, so it drops snapshots as a call does.
  private getter(e: ts.PropertyAccessExpression, acc: Accessor, ro: R | undefined, env: Env, seq: Seq): R {
    const ch = this.checker;
    const x = e.name.text;
    if (!(acc.sym.flags & ts.SymbolFlags.GetAccessor)) throw new Unsupported("a read of a property with only a setter", e);
    let v: C.Value;
    if (acc.cls) {
      v = seq.bind(C.app(C.v(`${acc.cls}%static%get%${x}`), []));
    } else {
      const recv = this.receiver(ro!, x, seq);
      if (recv.presence) throw new Unsupported("a getter of a value the core knows only by its tag", e);
      v = seq.bind(C.app(seq.bind({ e: "read", v: recv.value, key: C.name(`get%${x}`) }), []));
    }
    env.afterCall();
    const declared = ch.getTypeOfSymbol(acc.sym);
    const here = ch.getTypeAtLocation(e);
    const r: R = { v, decl: members(declared) };
    if (!r.decl.every((m) => ch.isTypeAssignableTo(m, here))) {
      r.narrow = here;
      r.entry = this.ctx.report.narrow(e, declared, here, "pending");
    }
    return r;
  }

  // A method read other than to call it, const f = o.m or xs.forEach(o.m).
  // In JavaScript the function then loses this; here a method slot is a
  // closure over its instance (main_named App. C.4), so the two would
  // disagree. Refused, so what is translated stays faithful.
  private refuseDetachedMethod(e: ts.PropertyAccessExpression): void {
    const sym = this.checker.getSymbolAtLocation(e.name);
    if (!sym || !(sym.flags & ts.SymbolFlags.Method)) return;
    let outer: ts.Node = e;
    while (ts.isParenthesizedExpression(outer.parent)) outer = outer.parent;
    if (ts.isCallExpression(outer.parent) && outer.parent.expression === outer) return;
    throw new Unsupported("a method used as a value", e);
  }

  // o.f with o already evaluated to [ro].
  private readField(e: ts.PropertyAccessExpression, ro: R, seq: Seq): R {
    const ch = this.checker;
    const f = e.name.text;
    const here = ch.getTypeAtLocation(e);
    const declared = this.declaredProperty(e);
    const recv = this.receiver(ro, f, seq);
    const t = seq.bind({ e: "read", v: recv.value, key: C.name(f) });
    // After a presence cast the core knows only that the field exists.
    const decl = recv.presence ? [here.flags & ts.TypeFlags.Any ? here : ch.getUnknownType()] : members(declared);
    const r: R = { v: t, decl };
    if (!decl.every((m) => ch.isTypeAssignableTo(m, here)) || (recv.presence && !(here.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)))) {
      const seen = recv.presence ? ch.getUnknownType() : declared;
      r.narrow = here;
      r.entry = this.ctx.report.narrow(e, seen, here, recv.presence ? "presence" : "pending");
    }
    return r;
  }

  // a[i] on an array, and t[0] on a tuple. An array read past the end gives
  // undefined, which tsc's type for a[i] omits; the read is typed with it,
  // and a use that needs the element type casts.
  private readElement(e: ts.ElementAccessExpression, env: Env, seq: Seq): R {
    const ch = this.checker;
    const recvTs = ch.getTypeAtLocation(e.expression);
    const index = skipParens(e.argumentExpression);
    const here = ch.getTypeAtLocation(e);
    const registered = this.types.registeredKey(index);
    if (registered !== undefined) {
      const r = this.expr(e.expression, env, seq);
      return { v: seq.bind({ e: "read", v: this.use(r, recvTs, seq), key: { registered } }), decl: members(here) };
    }
    if (ch.isTupleType(recvTs) && ts.isNumericLiteral(index)) {
      const r = this.expr(e.expression, env, seq);
      return { v: seq.bind({ e: "read", v: this.use(r, recvTs, seq), key: { pos: Number(index.text) } }), decl: [here] };
    }
    const d = dictInfo(ch, recvTs);
    if (d) {
      const ro = this.expr(e.expression, env, seq);
      return this.dictGet(e, ro, this.dictKey(index, env, seq), recvTs, d.type, env, seq);
    }
    const keys = this.knownKeys(index, recvTs);
    if (keys) {
      const ro = this.expr(e.expression, env, seq);
      return this.keyedRead(e, ro, this.bound(this.expr(index, env, seq), seq), keys, seq);
    }
    if (!ch.isArrayType(recvTs)) throw new Unsupported("computed key", e);
    const ra = this.expr(e.expression, env, seq);
    const ri = this.expr(index, env, seq);
    return this.readElementOf(e, ra, ri, recvTs, seq);
  }

  // --- dictionaries and keyed reads ---------------------------------------------------------

  // The key of a dictionary access, as a string: JavaScript converts a number
  // key to its string, d[1] being d["1"].
  private dictKey(index: ts.Expression, env: Env, seq: Seq): C.Value {
    const ch = this.checker;
    const t = ch.getTypeAtLocation(index);
    const r = this.expr(index, env, seq);
    if (this.isString(t)) return this.use(r, ch.getStringType(), seq);
    if (this.isNumber(t)) return this.prim("String", [this.use(r, ch.getNumberType(), seq)], seq);
    throw new Unsupported("a dictionary key that is not a string or a number", index);
  }

  // d[k]: dict.get, which gives undefined for a missing key. tsc types the
  // read as the value type alone, so a use that needs it casts.
  private dictGet(e: ts.Node, ro: R, key: C.Value, objTs: ts.Type, elem: ts.Type, env: Env, seq: Seq): R {
    const ch = this.checker;
    const here = ch.getTypeAtLocation(e);
    const obj = ts.isElementAccessExpression(e) || ts.isPropertyAccessExpression(e) ? e.expression : undefined;
    const view = obj && ts.isIdentifier(obj) ? env.locals.get(this.symbol(obj))?.readElement : undefined;
    const v = this.primCall("dict.get", [view ?? this.types.ty(elem)], [this.use(ro, objTs, seq), key], seq);
    const decl = [...members(elem), ch.getUndefinedType()];
    const r: R = { v, decl };
    if (!decl.every((m) => ch.isTypeAssignableTo(m, here))) {
      r.narrow = here;
      r.entry = this.ctx.report.narrowText(e, `${ch.typeToString(elem)} | undefined`, ch.typeToString(here));
    }
    return r;
  }

  // The keys o[k] can read when k's type is a union of string literals, each
  // a field of o's type: { a: 1, b: 2 }[k] with k: "a" | "b".
  private knownKeys(index: ts.Expression, objTs: ts.Type): string[] | undefined {
    const ch = this.checker;
    const kt = ch.getTypeAtLocation(index);
    const keys: string[] = [];
    for (const m of members(kt)) {
      if (!(m.flags & ts.TypeFlags.StringLiteral)) return undefined;
      const key = (m as ts.StringLiteralType).value;
      const prop = ch.getPropertyOfType(objTs, key);
      if (!prop || prop.flags & ts.SymbolFlags.Method) return undefined;
      keys.push(key);
    }
    return keys.length ? keys : undefined;
  }

  // o[k] with k one of known keys: a match on k, each arm reading its field.
  private keyedRead(e: ts.Node, ro: R, key: R, keys: string[], seq: Seq): R {
    const ch = this.checker;
    const here = ch.getTypeAtLocation(e);
    const t = this.fresh.temp("t");
    seq.named(t, {
      e: "match", v: key.v,
      arms: keys.map((k) => {
        const s2 = new Seq(this.fresh);
        const recv = this.receiver(ro, k, s2);
        const v = s2.bind({ e: "read", v: recv.value, key: C.name(k) });
        return { p: { p: "type", ty: { t: "lit", str: k } } as C.Pattern, body: s2.done(C.val(v)) };
      }),
    });
    return { v: C.v(t), decl: members(here) };
  }

  // a[i] with a and i already evaluated.
  private readElementOf(e: ts.ElementAccessExpression, ra: R, ri: R, recvTs: ts.Type, seq: Seq): R {
    const ch = this.checker;
    const here = ch.getTypeAtLocation(e);
    const elem = ch.getTypeArguments(recvTs as ts.TypeReference)[0];
    const args = [this.use(ra, recvTs, seq), this.use(ri, ch.getNumberType(), seq)];
    const t = this.primCall("array.get", [this.types.ty(elem)], args, seq);
    const decl = [...members(elem), ch.getUndefinedType()];
    const r: R = { v: t, decl };
    if (!decl.every((m) => ch.isTypeAssignableTo(m, here))) {
      r.narrow = here;
      r.entry = this.ctx.report.narrowText(e, `${ch.typeToString(elem)} | undefined`, ch.typeToString(here));
    }
    return r;
  }

  // The object a field is read from or written to. Two casts may be needed:
  // removing null or undefined that tsc narrowed out, and, when the core
  // cannot see that the object has the field, a cast to "has this field".
  // That happens for a discriminated union narrowed by a mutable tag (step 1
  // decision D4), and for a value of type any or one known only by its tag.
  // The second cast tests presence only: a field cannot be deleted, so
  // presence survives later writes, but its contents' type is not tested.
  private receiver(ro: R, f: string, seq: Seq): { value: C.Value; presence: boolean } {
    let value = ro.v;
    let view = ro.decl;
    const tag = ro.narrow && view.some((m) => !propertyOf(this.checker, m, f))
      ? this.types.discriminant(view, ro.narrow) : undefined;
    if (ro.narrow && (tag || view.some((m) => !isObjectish(m)))) {
      value = this.cast(ro, seq, tag);
      view = members(ro.narrow);
    } else if (ro.entry && ro.entry.how === "pending") {
      ro.entry.how = "no cast needed";
    }
    // Known only as any or unknown, before a cast or after: a cast to an
    // object type tests its tag, not its fields.
    const unknownish = (m: ts.Type) => m.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown);
    const opaque = ro.shallow || ro.decl.some(unknownish) || view.some(unknownish);
    const objects = view.filter(isObjectish);
    if (opaque || objects.some((m) => !propertyOf(this.checker, m, f))) {
      if (ro.entry && (ro.entry.how === "pending" || ro.entry.how === "no cast needed")) ro.entry.how = "presence";
      const has: C.Ty = { t: "row", open: true, fields: [{ key: C.name(f), mode: "ro", ty: C.notTE }] };
      return { value: seq.bind({ e: "cast", ty: has, v: value }), presence: true };
    }
    return { value, presence: false };
  }

  private call(e: ts.CallExpression, env: Env, seq: Seq): R {
    const ch = this.checker;
    const callee = skipParens(e.expression);
    const sig = ch.getResolvedSignature(e);
    if (!sig) throw new Unsupported("call without a signature", e);
    // In a context expecting a polymorphic return value, tsc may choose
    // its future binders as type arguments of a call executed *now*.
    // Moving the call under a lambda would change its evaluation time.
    const expected = ch.getContextualType(e)?.getCallSignatures();
    const future = expected?.length === 1 && expected[0].typeParameters;
    if (future && ch.getTypeArgumentsForResolvedSignature(sig)?.some((t) => future.includes(t as ts.TypeParameter)))
      throw new Unsupported("call instantiated with a result type parameter", e);
    const retTs = ch.getReturnTypeOfSignature(sig);
    if (e.arguments.some((a) => ts.isSpreadElement(a))) throw new Unsupported("spread argument", e);

    if (ts.isPropertyAccessExpression(callee)) {
      const recvExpr = skipParens(callee.expression);
      const m = callee.name.text;
      const recvSym = recvExpr.kind === ts.SyntaxKind.ThisKeyword && this.staticThis ? this.staticThis : this.resolved(recvExpr);
      if (ts.isIdentifier(recvExpr) && recvExpr.text === "console" && m === "log" && recvSym && isLibSymbol(recvSym)) {
        const rs = e.arguments.map((a) => this.expr(a, env, seq));
        return { v: this.prim("console.log", rs.map((r) => r.v), seq), decl: [retTs] };
      }
      // Inside an optional chain, x?.m(): the chain has ruled out null and
      // undefined, which tsc's type for x still has.
      const recvTs0 = ch.getTypeAtLocation(recvExpr);
      const recvTs = ts.isOptionalChain(callee) ? ch.getNonNullableType(recvTs0) : recvTs0;
      const methods = this.isString(recvTs) ? STRING_METHODS : this.isNumber(recvTs) ? NUMBER_METHODS : undefined;
      const prim = methods && Object.hasOwn(methods, m) ? methods[m] : undefined;
      if (prim) {
        const r = this.expr(recvExpr, env, seq);
        const rs = e.arguments.map((a) => this.expr(a, env, seq));
        const recv = this.use(r, this.isString(recvTs) ? ch.getStringType() : ch.getNumberType(), seq);
        const vs = this.packArgs(sig, rs, seq);
        return { v: this.prim(prim, [recv, ...vs], seq), decl: [retTs] };
      }
      if (ch.isArrayType(recvTs)) return this.arrayMethod(e, recvExpr, recvTs, m, sig, env, seq);
      // After Array.isArray, tsc sometimes includes any[] in a union of
      // arrays. A unary map callback proposes the element type. The core
      // must prove the receiver is ReadonlyArray<T> independently.
      if (m === "map" && recvTs.isUnion() && recvTs.types.every(t => ch.isArrayType(t)) &&
          e.arguments.length === 1 && ts.isArrowFunction(e.arguments[0]) && e.arguments[0].parameters.length === 1 &&
          !e.arguments[0].parameters[0].dotDotDotToken && ch.isArrayType(retTs)) {
        const input = ch.getTypeAtLocation(e.arguments[0].parameters[0]);
        const output = ch.getTypeArguments(retTs as ts.TypeReference)[0];
        const r = this.expr(recvExpr, env, seq);
        const cb = this.expr(e.arguments[0], env, seq);
        const v = this.primCall("array.map", [this.types.ty(input), this.types.ty(output)], [this.use(r, recvTs, seq), cb.v], seq);
        env.afterCall();
        return { v, decl: [retTs] };
      }
      if (recvExpr.kind === ts.SyntaxKind.SuperKeyword) return this.superCall(e, m, sig, env, seq);
      if ((ts.isIdentifier(recvExpr) || (recvExpr.kind === ts.SyntaxKind.ThisKeyword && this.staticThis)) && recvSym && recvSym.flags & ts.SymbolFlags.Class && !fromLibrary(recvSym)) {
        // A static method: a function of its own, Cls%static%m.
        const rs = e.arguments.map((a) => this.expr(a, env, seq));
        let f: C.Value = C.v(`${this.ctx.globals.typeName(recvSym)}%static%${m}`);
        const targs = ch.getTypeArgumentsForResolvedSignature(sig);
        if (targs?.length) f = seq.bind({ e: "tapp", v: f, tys: targs.map((t) => this.types.ty(t)) });
        const t = seq.bind(this.appFor(sig, f, this.packArgs(sig, rs, seq)));
        env.afterCall();
        return { v: t, decl: members(retTs) };
      }
      const lib = ts.isIdentifier(callee.name) ? this.libMember(callee.name) : undefined;
      if (lib) return this.libCall(e, lib, recvExpr, sig, env, seq);
    }
    // Anything else is a function value: a top-level function, a local or
    // captured closure, a global, or a field holding a function. Calling a
    // field reads it first; JavaScript also binds this to the object, which
    // the subset never uses (a method using this is refused where it is
    // defined).
    if (ts.isIdentifier(callee)) {
      const sym = this.symbol(callee);
      if (Object.hasOwn(GLOBAL_FUNCTIONS, callee.text) && isLibSymbol(sym)) {
        const rs = e.arguments.map((a) => this.expr(a, env, seq));
        return { v: this.prim(GLOBAL_FUNCTIONS[callee.text], this.packArgs(sig, rs, seq), seq), decl: [retTs] };
      }
      if (isLibSymbol(sym)) {
        const d = sig.declaration;
        if (d && ts.isFunctionDeclaration(d) && fromLibrary(sym)) return this.libCall(e, this.libOf(d, callee.text), undefined, sig, env, seq);
        throw new Unsupported(`call to the library value ${callee.text}`, e);
      }
    }
    const rf = this.expr(callee, env, seq);
    const rs = e.arguments.map((a) => this.expr(a, env, seq));
    let f = this.use(rf, ch.getTypeAtLocation(callee), seq);
    const targs = ch.getTypeArgumentsForResolvedSignature(sig);
    if (targs?.length) f = seq.bind({ e: "tapp", v: f, tys: targs.map((t) => this.types.ty(t)) });
    const t = seq.bind(this.appFor(sig, f, this.packArgs(sig, rs, seq)));
    env.afterCall();
    return { v: t, decl: members(retTs) };
  }

  // A call at signature sig: with a rest parameter, its packed array is
  // spread, as JavaScript passes rest arguments.
  private appFor(sig: ts.Signature, f: C.Value, args: C.Value[]): C.Expr {
    return hasRest(sig) ? { e: "app", f, args, spread: true } : C.app(f, args);
  }

  // The arguments of a call, in the callee's shape: a missing optional
  // argument is undefined, and the arguments for a rest parameter are packed
  // into an array. Every argument is evaluated before any cast.
  private packArgs(sig: ts.Signature, rs: R[], seq: Seq): C.Value[] {
    const ch = this.checker;
    const params = sig.parameters;
    const restAt = params.findIndex((p) => {
      const d = p.valueDeclaration;
      return d && ts.isParameter(d) && !!d.dotDotDotToken;
    });
    const fixed = restAt < 0 ? params.length : restAt;
    if (restAt < 0 && rs.length > params.length) throw new Unsupported("more arguments than parameters", sig.declaration);
    const out: C.Value[] = [];
    for (let i = 0; i < fixed; i++) {
      out.push(i < rs.length ? this.use(rs[i], ch.getTypeOfSymbol(params[i]), seq) : C.undef);
    }
    if (restAt >= 0) {
      const restTs = ch.getTypeOfSymbol(params[restAt]);
      if (!ch.isArrayType(restTs)) throw new Unsupported("rest parameter of a non-array type", sig.declaration);
      const elem = ch.getTypeArguments(restTs as ts.TypeReference)[0];
      const items = rs.slice(fixed).map((r) => this.use(r, elem, seq));
      out.push(this.primCall("array.of", [this.types.ty(elem)], items, seq));
    }
    return out;
  }

  // xs.push(x), xs.map(f), and the rest of ARRAY_METHODS.
  private arrayMethod(e: ts.CallExpression, recvExpr: ts.Expression, recvTs: ts.Type, m: string, sig: ts.Signature,
    env: Env, seq: Seq): R {
    const ch = this.checker;
    const method = Object.hasOwn(ARRAY_METHODS, m) ? ARRAY_METHODS[m] : undefined;
    if (!method) throw new Unsupported(`array method .${m}`, e);
    const retTs = ch.getReturnTypeOfSignature(sig);
    const elem = ch.getTypeArguments(recvTs as ts.TypeReference)[0];
    const tys = [this.types.ty(elem)];
    const callback = e.arguments[0];
    if (m === "filter" && e.arguments.length === 1 && ts.isIdentifier(callback) &&
        callback.text === "Boolean" && isLibSymbol(this.symbol(callback))) {
      const recv = this.use(this.expr(recvExpr, env, seq), recvTs, seq);
      this.ctx.prims.set("prim.truthy", PRIMS["prim.truthy"]);
      const v = this.primCall("array.filter", tys, [recv, C.v("prim.truthy")], seq);
      env.afterCall();
      return { v, decl: [retTs] };
    }
    if (method.mapsTo) {
      const out = ch.getTypeArgumentsForResolvedSignature(sig)?.[0];
      if (!out) throw new Unsupported("map without a result type", e);
      tys.push(this.types.ty(out));
    }
    // JavaScript passes a callback the element, the index, and the array; the
    // primitive is the one for as many of those as the callback takes.
    let prim = method.prim;
    if (method.callback) {
      const cb = e.arguments[0];
      const cbSig = cb && ch.getTypeAtLocation(cb).getCallSignatures()[0];
      if (!cbSig || cbSig.parameters.some((q) => (q.valueDeclaration as ts.ParameterDeclaration | undefined)?.dotDotDotToken))
        throw new Unsupported("an array callback without a fixed number of parameters", cb ?? e);
      const n = cbSig.parameters.length;
      if (n === 3 && isReadonlyArrayType(recvTs))
        throw new Unsupported("a three-parameter callback on a readonly array", cb);
      if (n > 3) throw new Unsupported("an array callback with more than three parameters", cb);
      if (n !== 1) prim = `${prim}/${n}`;
    }
    // The arguments follow the primitive's signature, not the library's: push
    // takes its items as variadic arguments, and thisArg is not in the subset.
    const p = PRIMS[prim];
    const fixed = p.params.length - 1;
    if (!p.rest && e.arguments.length > fixed) throw new Unsupported(`.${m} with a thisArg or extra arguments`, e);
    const expected = (i: number) => {
      const lib = sig.parameters[i];
      const d = lib?.valueDeclaration;
      if (!lib || (d && ts.isParameter(d) && d.dotDotDotToken)) return elem;
      return ch.getTypeOfSymbol(lib);
    };
    const r = this.expr(recvExpr, env, seq);
    const rs = e.arguments.map((a) => this.expr(a, env, seq));
    const args = [this.use(r, recvTs, seq), ...rs.map((ri, i) => this.use(ri, expected(i), seq))];
    while (args.length < fixed + 1) args.push(C.undef);
    const t = this.primCall(prim, tys, args, seq);
    if (method.callback) env.afterCall();
    const decl = m === "pop" || m === "find" ? [...members(elem), ch.getUndefinedType()] : members(retTs);
    const res: R = { v: t, decl };
    if (!decl.every((d) => ch.isTypeAssignableTo(d, retTs))) {
      res.narrow = retTs;
      res.entry = this.ctx.report.narrowText(e, `${ch.typeToString(elem)} | undefined`, ch.typeToString(retTs));
    }
    return res;
  }

  // new Cls(args) calls Cls%new; new Map(), new Error(m), and other library
  // constructors are primitives, Map.new, at the constructor's signature.
  private newExpr(e: ts.NewExpression, env: Env, seq: Seq): R {
    const ch = this.checker;
    const callee = skipParens(e.expression);
    const sym = ts.isIdentifier(callee) ? this.resolved(callee) : undefined;
    const sig = ch.getResolvedSignature(e);
    if (!sym || !ts.isIdentifier(callee) || !sig) throw new Unsupported("new of a computed class", e);
    const here = ch.getTypeAtLocation(e);
    const rs = (e.arguments ?? []).map((a) => this.expr(a, env, seq));
    if (sym.flags & ts.SymbolFlags.Class && !fromLibrary(sym)) {
      let f: C.Value = C.v(`${this.ctx.globals.typeName(sym)}%new`);
      // The class's own type arguments, read off the instance: a constructor
      // a library base gives it may have type parameters of its own.
      const n = sym.declarations?.find(ts.isClassDeclaration)?.typeParameters?.length ?? 0;
      const targs = n ? ch.getTypeArguments(here as ts.TypeReference).slice(0, n) : [];
      if (targs.length) f = seq.bind({ e: "tapp", v: f, tys: targs.map((t) => this.types.ty(t)) });
      const t = seq.bind(this.appFor(sig, f, this.packArgs(sig, rs, seq)));
      env.afterCall();
      return { v: t, decl: [here] };
    }
    const d = sig.declaration;
    if (!fromLibrary(sym) || !d || !ts.isConstructSignatureDeclaration(d)) throw new Unsupported("new of something other than a class", e);
    const all = constructSignatures(ch, d);
    const name = `${callee.text}.new${all.length > 1 ? `#${all.indexOf(d)}` : ""}`;
    return this.libApply(e, name, { k: "new", name: callee.text }, d, undefined, [], sig, rs, undefined, env, seq);
  }

  // super.m(args), in a method: the parent's implementation, called with this.
  private superCall(e: ts.CallExpression, m: string, sig: ts.Signature, env: Env, seq: Seq): R {
    const ch = this.checker;
    if (!this.method || !this.thisBinding) throw new Unsupported("super outside a method", e);
    const chain = classChain(ch, this.method.instance).slice(1);
    const impl = chain.find((c) => c.symbol.declarations?.find(ts.isClassDeclaration)?.members
      .some((mm) => ts.isMethodDeclaration(mm) && !!mm.body && memberName(mm.name) === m));
    if (!impl) throw new Unsupported(`super.${m} with no implementation`, e);
    const rs = e.arguments.map((a) => this.expr(a, env, seq));
    const tys = [...implTypeArgs(ch, this.method.instance, impl), ...(ch.getTypeArgumentsForResolvedSignature(sig) ?? [])];
    let f: C.Value = C.v(`${this.ctx.globals.typeName(impl.symbol)}%${m}`);
    if (tys.length) f = seq.bind({ e: "tapp", v: f, tys: tys.map((t) => this.types.ty(t)) });
    const t = seq.bind(this.appFor(sig, f, [C.v(this.thisBinding.core), ...this.packArgs(sig, rs, seq)]));
    env.afterCall();
    return { v: t, decl: members(ch.getReturnTypeOfSignature(sig)) };
  }

  // super.x, with x a getter: the parent's getter function, on this.
  private superGetter(e: ts.PropertyAccessExpression, env: Env, seq: Seq): R {
    const ch = this.checker;
    const x = e.name.text;
    if (!this.method || !this.thisBinding) throw new Unsupported("super outside a method", e);
    const impl = classChain(ch, this.method.instance).slice(1).find((c) => c.symbol.declarations?.find(ts.isClassDeclaration)?.members
      .some((mm) => ts.isGetAccessor(mm) && !!mm.body && memberName(mm.name) === x));
    if (!impl) throw new Unsupported(`super.${x} with no getter`, e);
    const tys = implTypeArgs(ch, this.method.instance, impl);
    let f: C.Value = C.v(`${this.ctx.globals.typeName(impl.symbol)}%get%${x}`);
    if (tys.length) f = seq.bind({ e: "tapp", v: f, tys: tys.map((t) => this.types.ty(t)) });
    const t = seq.bind(C.app(f, [C.v(this.thisBinding.core)]));
    env.afterCall();
    return { v: t, decl: members(ch.getTypeAtLocation(e)) };
  }

  // --- library operations --------------------------------------------------------------

  // The library member a name resolves to, if it is one: its declaration,
  // the interface declaring it, and the primitive's name, Owner.member, with
  // #k when the member is overloaded and this is its k-th declaration.
  private libMember(name: ts.Identifier): LibMember | undefined {
    const sym = this.checker.getSymbolAtLocation(name);
    if (!sym || !fromLibrary(sym)) return undefined;
    const d = sym.declarations?.[0];
    if (!d) return undefined;
    return this.libOf(d, name.text);
  }

  private libOf(d: ts.Declaration, member: string): LibMember {
    const ch = this.checker;
    const parent = d.parent;
    const owner = ts.isInterfaceDeclaration(parent) ? parent : undefined;
    const ownerSym = owner ? ch.getSymbolAtLocation(owner.name) : undefined;
    const declared = ch.getSymbolAtLocation((d as ts.NamedDeclaration).name!);
    const decls = declared?.declarations ?? [d];
    const base = owner ? `${owner.name.text}.${member}` : member;
    return {
      name: base, overloads: decls, owner, ownerSym,
      ownerParams: owner?.typeParameters?.map((p) => p.name.text) ?? [],
    };
  }

  // A call of a library function or method: the primitive for the overload
  // tsc chose, with the receiver first for a method.
  private libCall(e: ts.CallExpression, lib: LibMember, recvExpr: ts.Expression | undefined, sig0: ts.Signature,
    env: Env, seq: Seq): R {
    const sig = this.plainOverload(e, lib, sig0);
    const d = sig.declaration;
    if (!d || !(ts.isMethodSignature(d) || ts.isFunctionDeclaration(d) || ts.isMethodDeclaration(d)))
      throw new Unsupported(`library call ${lib.name} without a declaration`, e);
    const name = lib.overloads.length > 1 ? `${lib.name}#${lib.overloads.indexOf(d)}` : lib.name;
    const recv = recvExpr && !this.isStaticReceiver(recvExpr) ? recvExpr : undefined;
    const r = recv ? this.expr(recv, env, seq) : undefined;
    const rs = e.arguments.map((a) => this.expr(a, env, seq));
    // How it runs: a method on its receiver, a member of a library object
    // such as Math, or a global function.
    const callee = skipParens(e.expression);
    const member = ts.isPropertyAccessExpression(callee) ? callee.name.text : callee.getText();
    const host: C.Host = recv ? { k: "method", name: member }
      : { k: "call", path: recvExpr ? [skipParens(recvExpr).getText(), member] : [member] };
    return this.libApply(e, name, host, d, lib, recv ? this.receiverTypeArgs(recv, lib, e) : [], sig, rs, r && recv ? { r, ts: this.checker.getTypeAtLocation(recv) } : undefined, env, seq);
  }

  // tsc tries a merged interface's later declarations first, so it resolves
  // s.replace(/x/g, "y") to the overload from lib.es2015.symbol.wellknown,
  // whose parameter is an object with a [Symbol.replace] method. A library
  // class is opaque in the core, with no such field, so the first overload
  // whose parameters accept the arguments as they are is used instead, when
  // there is one: replace(searchValue: string | RegExp, ...).
  private plainOverload(e: ts.CallExpression, lib: LibMember, sig: ts.Signature): ts.Signature {
    const ch = this.checker;
    const symbolic = (t: ts.Type) => {
      const props = ch.getPropertiesOfType(t);
      return props.length > 0 && props.every((p) => p.escapedName.toString().startsWith("__@"));
    };
    if (!sig.getParameters().some((p) => symbolic(ch.getTypeOfSymbol(p)))) return sig;
    const args = e.arguments.map((a) => ch.getTypeAtLocation(a));
    for (const o of lib.overloads) {
      if (!ts.isMethodSignature(o) && !ts.isFunctionDeclaration(o) && !ts.isMethodDeclaration(o)) continue;
      const s = ch.getSignatureFromDeclaration(o);
      if (!s || s.typeParameters?.length) continue;
      const ps = s.getParameters();
      if (args.length > ps.length || ps.some((p) => symbolic(ch.getTypeOfSymbol(p)))) continue;
      if (args.every((a, i) => ch.isTypeAssignableTo(a, ch.getTypeOfSymbol(ps[i])))) return s;
    }
    return sig;
  }

  // A read of a library property: a getter primitive, Map.size, taking the
  // receiver; or, on a library object such as Math, a constant, Math.PI.
  private libGet(e: ts.PropertyAccessExpression, lib: LibMember, env: Env, seq: Seq): R {
    const ch = this.checker;
    const d = lib.overloads[0];
    if (!ts.isPropertySignature(d) && !ts.isPropertyDeclaration(d)) throw new Unsupported(`library member ${lib.name} used as a value`, e);
    const isStatic = this.isStaticReceiver(e.expression);
    const recvTy = isStatic ? undefined : this.libReceiverTy(lib, ch.getTypeAtLocation(e.expression), e);
    const declared = ch.getTypeOfSymbol(ch.getSymbolAtLocation(d.name)!);
    if (!this.ctx.prims.has(lib.name)) {
      const ret = this.types.withThis(recvTy ?? C.top, () => this.types.ty(declared));
      const member = e.name.text;
      const host: C.Host = isStatic ? { k: "value", path: [skipParens(e.expression).getText(), member] } : { k: "get", name: member };
      this.ctx.prims.set(lib.name, { tparams: isStatic ? [] : lib.ownerParams, params: recvTy ? [recvTy] : [], ret, host });
    }
    const args: C.Value[] = [];
    if (!isStatic) {
      const r = this.expr(e.expression, env, seq);
      args.push(this.use(r, ch.getTypeAtLocation(e.expression), seq));
    }
    const tys = isStatic ? [] : this.receiverTypeArgs(e.expression, lib, e);
    let f: C.Value = C.v(lib.name);
    if (tys.length) f = seq.bind({ e: "tapp", v: f, tys: tys.map((t) => this.types.ty(t)) });
    return { v: seq.bind(C.app(f, args)), decl: [ch.getTypeAtLocation(e)] };
  }

  // Declare the primitive [name] from its library declaration on first use,
  // and call it. A library function may call back into the program, so the
  // call drops snapshots, as any call does.
  private libApply(e: ts.Expression, name: string, host: C.Host, d: ts.SignatureDeclaration, lib: LibMember | undefined, recvTargs: ts.Type[],
    sig: ts.Signature, rs: R[], recv: { r: R; ts: ts.Type } | undefined, env: Env, seq: Seq): R {
    const ch = this.checker;
    const recvTy = recv && lib ? this.libReceiverTy(lib, recv.ts, e) : undefined;
    if (!this.ctx.prims.has(name)) this.ctx.prims.set(name, { ...this.libSig(d, recvTy, recv && lib ? lib.ownerParams : []), host });
    const prim = this.ctx.prims.get(name)!;
    const own = ch.getTypeArgumentsForResolvedSignature(sig) ?? [];
    const tys = [...recvTargs, ...own].map((t) => this.types.ty(t));
    // Arguments in the primitive's shape: the rest of a rest parameter passed
    // one by one, a missing optional one as undefined.
    const fixed = prim.params.length - (recvTy ? 1 : 0);
    const params = sig.parameters;
    const args: C.Value[] = recv ? [this.use(recv.r, recv.ts, seq)] : [];
    rs.forEach((r, i) => {
      const p = params[Math.min(i, params.length - 1)];
      const pd = p?.valueDeclaration;
      const isRest = !!(pd && ts.isParameter(pd) && pd.dotDotDotToken);
      const pTs = p ? ch.getTypeOfSymbol(p) : ch.getUnknownType();
      const expected = isRest && ch.isArrayType(pTs) ? ch.getTypeArguments(pTs as ts.TypeReference)[0] : pTs;
      if (i >= fixed && !prim.rest) throw new Unsupported(`more arguments than ${name} takes`, e);
      args.push(this.use(r, expected, seq));
    });
    while (args.length < fixed + (recvTy ? 1 : 0)) args.push(C.undef);
    const t = this.primCall(name, tys, args, seq);
    env.afterCall();
    return { v: t, decl: members(ch.getReturnTypeOfSignature(sig)) };
  }

  // The primitive's signature, read from the library declaration: the
  // owner's type parameters and the member's own, the receiver first, a rest
  // parameter as variadic, and this standing for the receiver.
  private libSig(d: ts.SignatureDeclaration, recvTy: C.Ty | undefined, ownerParams: string[]): PrimSig {
    const ch = this.checker;
    const gs = ch.getSignatureFromDeclaration(d);
    if (!gs) throw new Unsupported("library declaration without a signature", d);
    const own = gs.typeParameters?.map((p) => p.symbol.name) ?? [];
    return this.types.withThis(recvTy ?? C.top, () => {
      const params: C.Ty[] = recvTy ? [recvTy] : [];
      let rest: C.Ty | undefined;
      for (const p of gs.parameters) {
        const pd = p.valueDeclaration;
        const pTs = ch.getTypeOfSymbol(p);
        if (pd && ts.isParameter(pd) && pd.dotDotDotToken) {
          if (!ch.isArrayType(pTs)) throw new Unsupported("a rest parameter that is not an array", d);
          rest = this.types.ty(ch.getTypeArguments(pTs as ts.TypeReference)[0]);
        } else {
          const param = this.types.ty(pTs);
          // DOM TimerHandler uses the opaque Function interface. A core
          // closure does not carry that brand. A nullary callback is also
          // a valid timer handler, regardless of its discarded result.
          const timer = params.length === 0 && d.getSourceFile().hasNoDefaultLib
            && ts.isFunctionDeclaration(d) && (d.name?.text === "setTimeout" || d.name?.text === "setInterval")
            && pTs.aliasSymbol?.name === "TimerHandler";
          params.push(timer ? C.or([param, { t: "arrow", params: [], ret: C.notTE }]) : param);
        }
      }
      const sig: PrimSig = { tparams: [...ownerParams, ...own], params, ret: this.types.ty(ch.getReturnTypeOfSignature(gs)) };
      if (rest) sig.rest = rest;
      return sig;
    });
  }

  // The receiver's type as the primitive takes it: the library type over its
  // own parameters, or the base type for a method of string or number.
  private libReceiverTy(lib: LibMember, recvTs: ts.Type, node: ts.Node): C.Ty {
    if (!lib.ownerSym) throw new Unsupported(`library member ${lib.name} outside an interface`, node);
    const name = lib.ownerSym.name;
    if (name === "String") return C.str;
    if (name === "Number") return C.float;
    if (name === "Boolean") return C.bool;
    // Use the actual translated receiver. Built-ins such as Array have
    // reserved predicate names that differ from the source symbol's name.
    return this.types.ty(this.checker.getDeclaredTypeOfSymbol(lib.ownerSym));
  }

  // The receiver's type arguments for the owner's type parameters: Map<string,
  // number> gives string and number for Map's K and V.
  private receiverTypeArgs(recv: ts.Expression, lib: LibMember, node: ts.Node): ts.Type[] {
    if (lib.ownerParams.length === 0) return [];
    const ch = this.checker;
    let t = ch.getNonNullableType(ch.getTypeAtLocation(recv));
    // this, in a method: the class.
    if (t.flags & ts.TypeFlags.TypeParameter) t = ch.getBaseConstraintOfType(t) ?? t;
    // The owner itself, or, for a class without type parameters, the owner
    // its ancestors extend, as Counter extends Map<string, number>.
    const find = (x: ts.Type, depth: number): ts.Type[] | undefined => {
      const r = x as ts.TypeReference;
      if (r.target?.symbol === lib.ownerSym) return ch.getTypeArguments(r).slice(0, lib.ownerParams.length);
      const declared = (r.target ?? x) as ts.InterfaceType;
      if (depth > 8 || !(x.flags & ts.TypeFlags.Object) || !(declared.objectFlags & (ts.ObjectFlags.Class | ts.ObjectFlags.Interface))) return undefined;
      if (declared.typeParameters?.length) return undefined;
      for (const b of ch.getBaseTypes(declared)) {
        const a = find(b, depth + 1);
        if (a) return a;
      }
      return undefined;
    };
    const args = find(t, 0);
    if (!args) throw new Unsupported(`${lib.name} inherited from a generic library type`, node);
    return args;
  }

  // Math.max, JSON.parse: a member of a library object, not of an instance.
  private isStaticReceiver(recv: ts.Expression): boolean {
    const x = skipParens(recv);
    if (!ts.isIdentifier(x)) return false;
    const sym = this.checker.getSymbolAtLocation(x);
    return !!sym && fromLibrary(sym) && !!(sym.flags & (ts.SymbolFlags.Variable | ts.SymbolFlags.Module | ts.SymbolFlags.Interface));
  }

  // An arrow function or a function expression: a closure, translated with
  // the current environment. A named function expression can call itself.
  private closure(e: ts.ArrowFunction | ts.FunctionExpression, env: Env, seq: Seq): R {
    const ch = this.checker;
    const fnTs = ch.getTypeAtLocation(e);
    const inner = env.clone();
    let self: string | undefined;
    if (ts.isFunctionExpression(e) && e.name) {
      const sym = this.symbol(e.name);
      self = this.fresh.local(e.name.text);
      inner.locals.set(sym, { core: self, known: [fnTs] });
    }
    // An arrow function's this is its creator's; a function expression has its own.
    const inherit = ts.isArrowFunction(e) ? this.thisBinding : undefined;
    const lam = new FunctionTranslator(this.ctx, e, this.fresh, undefined, inherit).lam(inner);
    if (!self) return { v: seq.bind(C.val(lam), "f"), abstracted: !!lam.tparams?.length, decl: [fnTs] };
    return {
      v: seq.bind({ e: "letrec", binds: [{ x: self, ty: this.types.ty(fnTs), lam }], body: C.val(C.v(self)) }, "f"),
      decl: [fnTs],
    };
  }

  private binary(e: ts.BinaryExpression, env: Env, seq: Seq): R {
    const ch = this.checker;
    const op = e.operatorToken.kind;
    const K = ts.SyntaxKind;
    if (op === K.QuestionQuestionToken) return this.logical(e, env, seq);
    if (op === K.AmpersandAmpersandToken || op === K.BarBarToken) {
      if (!ch.isTypeAssignableTo(ch.getTypeAtLocation(e), ch.getBooleanType()) || ch.getTypeAtLocation(e).flags & ts.TypeFlags.Any)
        return this.logical(e, env, seq);
      const t = this.fresh.temp("t");
      const constant = (b: boolean): Cont => ({ run: () => C.val({ v: "bool", b }), cheap: true });
      seq.named(t, this.cond(e, env, constant(true), constant(false)));
      if (hasCall(e)) env.afterCall();
      return { v: C.v(t), decl: [ch.getBooleanType()] };
    }
    if (op === K.EqualsEqualsEqualsToken || op === K.ExclamationEqualsEqualsToken) {
      const l = this.expr(e.left, env, seq);
      const r = this.expr(e.right, env, seq);
      return { v: this.prim(op === K.EqualsEqualsEqualsToken ? "prim.eq" : "prim.neq", [l.v, r.v], seq), decl: [ch.getBooleanType()] };
    }
    if (op === K.EqualsEqualsToken || op === K.ExclamationEqualsToken || op === K.InstanceOfKeyword) {
      // x == null and x instanceof C as values: the test, as a match
      // producing a boolean.
      if (this.test(e)) {
        const t = this.fresh.temp("t");
        const constant = (b: boolean): Cont => ({ run: () => C.val({ v: "bool", b }), cheap: true });
        seq.named(t, this.cond(e, env, constant(true), constant(false)));
        return { v: C.v(t), decl: [ch.getBooleanType()] };
      }
      throw new Unsupported("loose equality", e);
    }
    if (op === K.CommaToken) {
      // a, b: a for its effects, then b.
      this.expr(e.left, env, seq);
      return this.expr(e.right, env, seq);
    }
    const lt = ch.getTypeAtLocation(e.left), rt = ch.getTypeAtLocation(e.right);
    // Strings compare by code units, as JavaScript's < does on two strings.
    const strCmp = STRING_COMPARISONS[ts.tokenToString(op) ?? ""];
    if (strCmp && this.isString(lt) && this.isString(rt)) {
      const l = this.expr(e.left, env, seq), r = this.expr(e.right, env, seq);
      const s = ch.getStringType();
      return { v: this.prim(strCmp, [this.use(l, s, seq), this.use(r, s, seq)], seq), decl: [ch.getBooleanType()] };
    }
    if (!(op === K.PlusToken || NUMBER_OPS[ts.tokenToString(op) ?? ""]))
      throw new Unsupported(`${ts.tokenToString(op) ?? K[op]} on ${ch.typeToString(lt)} and ${ch.typeToString(rt)}`, e);
    const l = this.expr(e.left, env, seq), r = this.expr(e.right, env, seq);
    return this.arith(op, e, l, lt, r, rt, ch.getTypeAtLocation(e), seq);
  }

  // l op r for an arithmetic or comparison operator, both already evaluated:
  // a binary expression, or the operation inside x op= e.
  private arith(op: ts.SyntaxKind, e: ts.Expression, l: R, lt: ts.Type, r: R, rt: ts.Type, result: ts.Type, seq: Seq): R {
    const ch = this.checker;
    const K = ts.SyntaxKind;
    const text = ts.tokenToString(op) ?? K[op];
    const anyOperand = (lt.flags | rt.flags) & ts.TypeFlags.Any;
    if (op === K.PlusToken && anyOperand) throw new Unsupported("+ with an any operand", e);
    // "n = " + 1: when one side is a string, JavaScript converts the other
    // with String, after evaluating both. An object operand would run its own
    // toString, so it is refused.
    if (op === K.PlusToken && (this.isString(lt) || this.isString(rt))) {
      if (!this.isPrimitive(lt) || !this.isPrimitive(rt)) throw new Unsupported("+ of a string and an object", e);
      const s = ch.getStringType();
      const str = (x: R, t: ts.Type) => (this.isString(t) ? this.use(x, s, seq) : this.prim("String", [x.v], seq));
      const lv = str(l, lt), rv = str(r, rt);
      return { v: this.prim("str.concat", [lv, rv], seq), decl: [s] };
    }
    const prim = NUMBER_OPS[text];
    if (prim && this.isNumber(lt) && this.isNumber(rt)) {
      const n = ch.getNumberType();
      return { v: this.prim(prim, [this.use(l, n, seq), this.use(r, n, seq)], seq), decl: [result.flags & ts.TypeFlags.Any ? n : result] };
    }
    throw new Unsupported(`${text} on ${ch.typeToString(lt)} and ${ch.typeToString(rt)}`, e);
  }

  private unary(e: ts.PrefixUnaryExpression, env: Env, seq: Seq): R {
    const ch = this.checker;
    if (e.operator === ts.SyntaxKind.ExclamationToken) {
      const t = ch.getTypeAtLocation(e.operand);
      if (!ch.isTypeAssignableTo(t, ch.getBooleanType()) || t.flags & ts.TypeFlags.Any) {
        // !x on a value that is not a boolean: its truthiness test, negated.
        const v = this.fresh.temp("t");
        const constant = (b: boolean): Cont => ({ run: () => C.val({ v: "bool", b }), cheap: true });
        seq.named(v, this.cond(e, env, constant(true), constant(false)));
        if (hasCall(e)) env.afterCall();
        return { v: C.v(v), decl: [ch.getBooleanType()] };
      }
      const r = this.expr(e.operand, env, seq);
      return { v: this.prim("bool.not", [this.use(r, ch.getBooleanType(), seq)], seq), decl: [ch.getBooleanType()] };
    }
    if (e.operator === ts.SyntaxKind.MinusToken && this.isNumber(ch.getTypeAtLocation(e.operand))) {
      if (ts.isNumericLiteral(e.operand)) return { v: { v: "num", n: -Number(e.operand.text) }, decl: [ch.getTypeAtLocation(e)] };
      const r = this.expr(e.operand, env, seq);
      return { v: this.prim("num.neg", [this.use(r, ch.getNumberType(), seq)], seq), decl: [ch.getNumberType()] };
    }
    if (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken)
      throw new Unsupported("++ or --", e);
    throw new Unsupported(`unary ${ts.tokenToString(e.operator)}`, e);
  }

  // a || b, a && b, and a ?? b on values that are not booleans, returning an
  // operand, as JavaScript does: || gives a if it is truthy and b otherwise,
  // && the reverse, and ?? gives b only if a is null or undefined. The left
  // operand is evaluated once; a local or a path is tested in place, so the
  // test narrows it, and anything else is bound first.
  private logical(e: ts.BinaryExpression, env: Env, seq: Seq): R {
    const ch = this.checker;
    const K = ts.SyntaxKind;
    const op = e.operatorToken.kind;
    const resTs = ch.getTypeAtLocation(e);
    const left = skipParens(e.left);
    const lt = ch.getTypeAtLocation(left);
    const sym = ts.isIdentifier(left) ? ch.getSymbolAtLocation(left) : undefined;
    // A local or a path is tested in place, so the match narrows it. An
    // optional chain is not a path: it is evaluated once, then tested.
    const inPlace = (!!sym && !!env.locals.get(sym) && !env.locals.get(sym)!.cell)
      || (!ts.isOptionalChain(left) && !!this.pathOf(left, env));
    // prim.truthy tests a boolean temporary, so it creates no path snapshot.
    // Keep that operand ourselves, even for a field or identifier.
    const primitiveTest = op !== K.QuestionQuestionToken && this.needsTruthyPrimitive(lt);
    const leftR = inPlace && !primitiveTest ? undefined : this.bound(this.expr(left, env, seq), seq);
    const operand = (x: ts.Expression, given?: R): Cont => ({
      run: (e2) => {
        const s2 = new Seq(this.fresh);
        const r = given ?? this.expr(x, e2, s2);
        return s2.done(C.val(this.use(r, resTs, s2)));
      },
      cheap: false,
    });
    // Where the left operand is returned, the test has ruled out null and
    // undefined (for ?? and for a truthy ||), and the core's match narrows a
    // bound value, so the front end may drop them too.
    const nullish = ts.TypeFlags.Null | ts.TypeFlags.Undefined | ts.TypeFlags.Void;
    let leftKept = leftR;
    if (leftR && op !== K.AmpersandAmpersandToken) {
      leftKept = primitiveTest
        ? { ...leftR, narrow: resTs }
        : { ...leftR, decl: leftR.decl.filter((m) => !(m.flags & nullish)) };
    }
    const giveLeft = operand(left, leftKept), giveRight = operand(e.right);
    const t = this.fresh.temp("t");
    const body = this.inside(this.types.ty(resTs), () => {
      if (op === K.QuestionQuestionToken) {
        const test: Test = {
          subject: left, value: leftR, pattern: C.or([C.nullTy, C.undefinedTy]), negate: false,
          split: (m) => (m.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown) ? [[m], [m]]
            : m.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined | ts.TypeFlags.Void) ? [[m], []] : [[], [m]]),
        };
        return this.matchTest(test, env, giveRight, giveLeft);
      }
      const [yes, no] = op === K.BarBarToken ? [giveLeft, giveRight] : [giveRight, giveLeft];
      return this.truthy(left, lt, env, yes, no, leftR);
    });
    seq.named(t, body);
    if (hasCall(e)) env.afterCall();
    return { v: C.v(t), decl: members(resTs) };
  }

  // a?.b.c: if a is null or undefined, the whole chain is undefined; otherwise
  // the chain is read with a known not to be. Each ?. in a chain is one such
  // test, made from the left.
  private optionalChain(n: ts.Expression, env: Env, seq: Seq): R {
    const ch = this.checker;
    const chain: ts.Expression[] = [];
    let x: ts.Expression = n;
    while (ts.isOptionalChain(x)) {
      chain.push(x);
      x = (x as ts.PropertyAccessExpression | ts.ElementAccessExpression | ts.CallExpression).expression;
    }
    const q = [...chain].reverse().find((c) => (c as ts.PropertyAccessExpression).questionDotToken && !this.plainChain.has(c)) as
      ts.PropertyAccessExpression | ts.ElementAccessExpression | ts.CallExpression | undefined;
    if (!q) {
      this.chainDone.add(n);
      try { return this.expr(n, env, seq); } finally { this.chainDone.delete(n); }
    }
    const resTs = ch.getTypeAtLocation(n);
    const base = this.bound(this.expr(q.expression, env, seq), seq);
    const nullish = ts.TypeFlags.Null | ts.TypeFlags.Undefined | ts.TypeFlags.Void;
    const test: Test = {
      subject: q.expression, value: base, pattern: C.or([C.nullTy, C.undefinedTy]), negate: false,
      split: (m) => (m.flags & nullish ? [[m], []] : [[], [m]]),
    };
    const absent: Cont = { run: () => C.val(C.undef), cheap: true };
    const present: Cont = {
      run: (e2) => {
        const s2 = new Seq(this.fresh);
        this.plainChain.add(q);
        this.override.set(skipParens(q.expression), { v: base.v, decl: base.decl.filter((m) => !(m.flags & nullish)) });
        try {
          const r = this.expr(n, e2, s2);
          return s2.done(C.val(this.use(r, resTs, s2)));
        } finally {
          this.plainChain.delete(q);
          this.override.delete(skipParens(q.expression));
        }
      },
      cheap: false,
    };
    const t = this.fresh.temp("t");
    seq.named(t, this.inside(this.types.ty(resTs), () => this.matchTest(test, env, absent, present)));
    if (hasCall(n)) env.afterCall();
    return { v: C.v(t), decl: members(resTs) };
  }

  // { a: e1, b: e2 }: a new row. Field types and modes come from the type the
  // literal is built to be, not its fresh literal type: a field written later
  // must be able to hold anything its declared type allows (mut fields are
  // invariant). An optional field the literal leaves out is given undefined
  // (decision D5), so every row has every field its type names.
  private object(e: ts.ObjectLiteralExpression, env: Env, seq: Seq): R {
    const ch = this.checker;
    const target = this.constructionType(e);
    const evaluated = e.properties.map((p) => {
      if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name)))
        return { name: p.name.text, r: this.expr(p.initializer, env, seq), node: p.initializer as ts.Node };
      if (ts.isShorthandPropertyAssignment(p)) {
        const sym = ch.getShorthandAssignmentValueSymbol(p);
        if (!sym) throw new Unsupported("unresolved shorthand property", p);
        return { name: p.name.text, r: this.readSymbol(sym, p.name, env, seq), node: p.name as ts.Node };
      }
      if (ts.isMethodDeclaration(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name))) {
        const lam = new FunctionTranslator(this.ctx, p, this.fresh).lam(env);
        return { name: p.name.text, r: { v: seq.bind(C.val(lam), "f"), decl: [ch.getTypeAtLocation(p)] } as R, node: p as ts.Node };
      }
      if (ts.isGetAccessor(p) || ts.isSetAccessor(p)) throw new Unsupported("getter or setter", p);
      throw new Unsupported("spread or computed key in an object literal", p);
    });
    const d = dictInfo(ch, target);
    if (d) {
      // Built as a dictionary: an empty one, then each entry set in order.
      const elemTy = this.types.ty(d.type);
      const values = evaluated.map(({ r }) => this.use(r, d.type, seq));
      const dv = this.primCall("dict.empty", [elemTy], [], seq);
      evaluated.forEach(({ name }, i) => seq.named("_", this.primApp("dict.set", [elemTy], [dv, { v: "str", s: name }, values[i]], seq)));
      return { v: dv, decl: [target] };
    }
    const given = new Set(evaluated.map((x) => x.name));
    const fields: C.Init[] = evaluated.map(({ name, r, node }) => {
      const prop = ch.getPropertyOfType(target, name);
      const fieldTs = prop ? ch.getTypeOfSymbol(prop) : ch.getBaseTypeOfLiteralType(ch.getTypeAtLocation(node));
      const mode: C.Mode = prop && isReadonly(prop) ? "imm" : "mut";
      return { key: C.name(name), mode, ty: this.types.initializerType(fieldTs), v: this.use(r, fieldTs, seq) };
    });
    for (const prop of ch.getPropertiesOfType(target)) {
      if (given.has(prop.name) || !(prop.flags & ts.SymbolFlags.Optional)) continue;
      const fieldTs = ch.getTypeOfSymbol(prop);
      fields.push({ key: C.name(prop.name), mode: isReadonly(prop) ? "imm" : "mut", ty: this.types.ty(fieldTs), v: C.undef });
    }
    const leaf = this.leafFields.get(e);
    if (leaf) for (const f of fields) if (f.key.name && leaf.has(f.key.name)) f.ty = C.undefinedTy;
    return { v: seq.bind({ e: "new", tok: "", fields }), decl: [target] };
  }

  // [a, b]: a tuple is a closed row with positional keys; an array is built by
  // the primitive array.of.
  private array(e: ts.ArrayLiteralExpression, env: Env, seq: Seq): R {
    const ch = this.checker;
    if (e.elements.some((x) => ts.isSpreadElement(x) || ts.isOmittedExpression(x)))
      throw new Unsupported("spread or hole in an array literal", e);
    const target = this.constructionType(e);
    const rs = e.elements.map((x) => this.expr(x, env, seq));
    if (ch.isTupleType(target)) {
      const ref = target as ts.TupleTypeReference;
      const elems = ch.getTypeArguments(ref);
      const mode: C.Mode = ref.target.readonly ? "imm" : "mut";
      const fields: C.Init[] = rs.map((r, i) => ({ key: { pos: i }, mode, ty: this.types.ty(elems[i]), v: this.use(r, elems[i], seq) }));
      return { v: seq.bind({ e: "new", tok: "Array", fields }), decl: [target] };
    }
    // Built for a type that is not an array, such as Iterable<number> in
    // new Set([1, 2]): it is still an array, of its own element type.
    const arrayTs = ch.isArrayType(target) ? target : ch.getWidenedType(ch.getTypeAtLocation(e));
    if (!ch.isArrayType(arrayTs)) throw new Unsupported(`array literal of type ${ch.typeToString(target)}`, e);
    const elem = ch.getTypeArguments(arrayTs as ts.TypeReference)[0];
    const items = rs.map((r) => this.use(r, elem, seq));
    return { v: this.primCall("array.of", [this.types.ty(elem)], items, seq), decl: [arrayTs] };
  }

  // The type a literal is built to have: its contextual type, or the one arm
  // of a contextual union it fits, or else its widened literal type. Under
  // as const, the type tsc gives the assertion.
  private constructionType(e: ts.ObjectLiteralExpression | ts.ArrayLiteralExpression): ts.Type {
    const ch = this.checker;
    let outer: ts.Node = e;
    while (ts.isParenthesizedExpression(outer.parent)) outer = outer.parent;
    if (ts.isAsExpression(outer.parent) && ts.isConstTypeReference(outer.parent.type)) return ch.getTypeAtLocation(outer.parent);
    const fresh = ch.getTypeAtLocation(e);
    const ctx = ch.getContextualType(e);
    if (ctx) {
      const arms = members(ctx).filter((m) => isObjectish(m) && ch.isTypeAssignableTo(fresh, m));
      if (arms.length === 1) return arms[0];
    }
    return ch.getWidenedType(fresh);
  }

  // --- helpers ----------------------------------------------------------------------

  // A value at a use that expects [expected]: cast to tsc's narrower type only
  // if the type the core sees does not already fit. A value of type any is
  // cast to whatever the use expects (a transient check, main_named Sec. 2.4),
  // since it fits everything by tsc's rules and nothing by the core's.
  private use(r: R, expected: ts.Type, seq: Seq): C.Value {
    const { value, known } = this.useKnown(r, expected, seq);
    // A value the core knows only by its tag, used where an object type with
    // fields is needed: a run-time test cannot check a mut field's type
    // (Corollary 6.5), so no cast can give the core that type. This is an
    // object read through a mutable discriminant (D4) or cast from any. The
    // exception is a class without type parameters, whose brand narrows to
    // its type (App. C.4).
    const ch = this.checker;
    const unknownish = (m: ts.Type) => !!(m.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown));
    const brandNarrows = (m: ts.Type) => {
      const sym = ((m as ts.TypeReference).target ?? m).symbol;
      return !!sym && !!(sym.flags & ts.SymbolFlags.Class || isLibraryClass(m))
        && !((m as ts.TypeReference).target as ts.InterfaceType | undefined)?.typeParameters?.length;
    };
    const needsFields = (m: ts.Type) => isObjectish(m) && ch.getPropertiesOfType(m).length > 0 && !brandNarrows(m);
    if ((known.some(unknownish) || r.decl.some(unknownish)) && !members(expected).some(unknownish) && members(expected).some(needsFields))
      throw new Unsupported(`a value known only by its tag, used as ${ch.typeToString(expected)}: an object read through a mutable discriminant (D4), or cast from any`, undefined);
    // Passing a generic function as a monomorphic callback instantiates
    // it implicitly in TypeScript. Core requires an explicit TApp here.
    // Leave overloaded signatures and polymorphic targets alone.
    const source = r.narrow ?? (r.decl.length === 1 ? r.decl[0] : undefined);
    if (source && !r.shallow && !r.decl.some(unknownish)) {
      const actual = source.getCallSignatures();
      if (actual.length === 1 && actual[0].typeParameters?.length) {
        const target = expected.getCallSignatures();
        if (target.length === 1 && !target[0].typeParameters?.length) {
          const args = this.types.callbackArguments(actual[0], target[0]);
          if (args) return seq.bind({ e: "tapp", v: value, tys: args });
        }
      }
    }
    return value;
  }

  private useKnown(r: R, expected: ts.Type, seq: Seq): { value: C.Value; known: ts.Type[] } {
    const used = this.useRaw(r, expected, seq);
    const source = r.narrow ?? (r.decl.length === 1 ? r.decl[0] : undefined);
    if (!source || r.shallow || r.abstracted || used.value.v !== "var") return used;
    const targets = expected.getCallSignatures();
    if (targets.length !== 1 || targets[0].typeParameters?.length !== 1) return used;
    const actual = source.getCallSignatures();
    if (actual.length !== 1) return used;
    const count = actual[0].typeParameters?.length ?? 0;
    if (count === 1 || actual[0].typeParameters?.some(p => p.getConstraint()) ||
        [actual[0], targets[0]].some(s => s.thisParameter || s.parameters.some(p =>
          p.valueDeclaration && ts.isParameter(p.valueDeclaration) && p.valueDeclaration.dotDotDotToken))) return used;
    // A fresh name outside the TS identifier alphabet avoids capturing free
    // type variables. The expected type still has to check in core.
    const binder = this.fresh.temp("poly");
    const tys = Array.from({ length: count }, (): C.Ty => ({ t: "tvar", name: binder }));
    return { value: seq.bind({ e: "poly", v: used.value, binder, tys }), known: members(expected) };
  }

  private useRaw(r: R, expected: ts.Type, seq: Seq): { value: C.Value; known: ts.Type[] } {
    const ch = this.checker;
    refuseGetterAsField(ch, r.decl, expected);
    const A = ts.TypeFlags.Any;
    if (r.decl.some((m) => m.flags & A) && !(expected.flags & (A | ts.TypeFlags.Unknown))) {
      const tag = this.types.tagPart(expected);
      if (!tag) throw new Unsupported("an any value used where a function or type variable is expected", undefined);
      this.ctx.report.anyCasts++;
      return { value: seq.bind({ e: "cast", ty: tag, v: r.v }), known: members(expected).every((m) => !isObjectish(m)) ? members(expected) : [ch.getUnknownType()] };
    }
    // After a cast that tested only the tag (x as T), the core knows no more of
    // an object than of an any value.
    if (r.shallow && !r.narrow) return { value: r.v, known: r.decl.every((m) => !isObjectish(m)) ? r.decl : [ch.getUnknownType()] };
    if (!r.narrow) return { value: r.v, known: r.decl };
    if (r.decl.every((m) => ch.isTypeAssignableTo(m, expected))) {
      if (r.entry && r.entry.how === "pending") r.entry.how = "no cast needed";
      return { value: r.v, known: r.decl };
    }
    const value = this.cast(r, seq);
    return { value, known: value === r.v ? r.decl : members(r.narrow) };
  }

  // The cast for a narrowed value: the tag part of tsc's type, or, when that
  // cannot be tested (a function, a type variable) but the narrowing only
  // removed null or undefined, a cast that excludes those.
  private cast(r: R, seq: Seq, tag = this.types.discriminant(r.decl, r.narrow!)): C.Value {
    const ch = this.checker;
    tag ??= this.types.tagPart(r.narrow!);
    if (!tag) {
      const removed = r.decl.filter((m) => !ch.isTypeAssignableTo(m, r.narrow!));
      const nullish = ts.TypeFlags.Null | ts.TypeFlags.Undefined | ts.TypeFlags.Void;
      if (removed.length > 0 && removed.every((m) => m.flags & nullish))
        tag = C.not(C.or(removed.map((m) => (m.flags & ts.TypeFlags.Null ? C.nullTy : C.undefinedTy))));
    }
    if (!tag) {
      if (r.entry) r.entry.how = "neither";
      return r.v;
    }
    if (r.entry) r.entry.how = r.entry.how === "presence" ? "presence + cast" : "cast";
    return seq.bind({ e: "cast", ty: tag, v: r.v });
  }

  private prim(name: string, args: C.Value[], seq: Seq): C.Value {
    return this.primCall(name, [], args, seq);
  }

  // A call to a primitive, instantiated first when it is polymorphic.
  private primCall(name: string, tys: C.Ty[], args: C.Value[], seq: Seq): C.Value {
    return seq.bind(this.primApp(name, tys, args, seq));
  }

  private primApp(name: string, tys: C.Ty[], args: C.Value[], seq: Seq): C.Expr {
    if (!this.ctx.prims.has(name)) this.ctx.prims.set(name, PRIMS[name]);
    if (name.startsWith("array.")) { this.types.library("Array"); this.types.library("ReadonlyArray"); }
    if (name.startsWith("dict.")) { this.types.library("Dict"); this.types.library("ReadonlyDict"); }
    const f = tys.length ? seq.bind({ e: "tapp", v: C.v(name), tys }) : C.v(name);
    return C.app(f, args);
  }

  // x.f.g with x a local: the core name of x, and the fields. A cell's path
  // starts with its contents.
  private pathOf(e0: ts.Expression, env: Env): { root: string; fields: string[]; immutable: boolean } | undefined {
    const fields: string[] = [];
    let immutable = true;
    let e = skipParens(e0);
    while (ts.isPropertyAccessExpression(e)) {
      fields.unshift(e.name.text);
      const prop = this.checker.getSymbolAtLocation(e.name);
      // A getter's value is no field's: nothing to snapshot.
      if (prop && prop.flags & (ts.SymbolFlags.GetAccessor | ts.SymbolFlags.SetAccessor)) return undefined;
      if (!prop || !isClassReadonly(prop)) immutable = false;
      e = skipParens(e.expression);
    }
    if (e.kind === ts.SyntaxKind.ThisKeyword && this.thisBinding && fields.length)
      return { root: this.thisBinding.core, fields, immutable };
    if (!ts.isIdentifier(e)) return undefined;
    const sym = this.checker.getSymbolAtLocation(e);
    const local = sym && env.locals.get(sym);
    if (!local) return undefined;
    if (local.cell) return { root: local.core, fields: [C.contents, ...fields], immutable: false };
    return fields.length ? { root: local.core, fields, immutable } : undefined;
  }

  // The declared type of the field o.f names, before any narrowing.
  private declaredProperty(e: ts.PropertyAccessExpression): ts.Type {
    const prop = this.checker.getSymbolAtLocation(e.name);
    return prop ? this.checker.getTypeOfSymbol(prop) : this.checker.getTypeAtLocation(e);
  }

  private narrower(here: ts.Type, declared: ts.Type): boolean {
    const ch = this.checker;
    return here !== declared && ch.isTypeAssignableTo(here, declared) && !ch.isTypeAssignableTo(declared, here);
  }

  private isString(t: ts.Type): boolean {
    return !(t.flags & (ts.TypeFlags.Never | ts.TypeFlags.Any)) && this.checker.isTypeAssignableTo(t, this.checker.getStringType());
  }

  // A value with no fields of its own to run code: a string, number, boolean,
  // null, or undefined, or a union of those.
  private isPrimitive(t: ts.Type): boolean {
    const F = ts.TypeFlags;
    return members(t).every((m) => !!(m.flags & (F.StringLike | F.NumberLike | F.BooleanLike | F.Null | F.Undefined | F.Void)));
  }

  private isNumber(t: ts.Type): boolean {
    return !(t.flags & ts.TypeFlags.Never) && this.checker.isTypeAssignableTo(t, this.checker.getNumberType());
  }

  private symbol(id: ts.Identifier): ts.Symbol {
    const sym = this.checker.getSymbolAtLocation(id);
    if (!sym) throw new Unsupported(`unresolved name ${id.text}`, id);
    return sym;
  }
}

interface LibMember {
  name: string; overloads: ts.Declaration[]; owner?: ts.InterfaceDeclaration; ownerSym?: ts.Symbol; ownerParams: string[];
}

// The end of an optional chain: a?.b.c, but not the a?.b inside it.
function isChainEnd(e: ts.Expression): boolean {
  const p = e.parent;
  return !(p && ts.isOptionalChain(p) && (p as ts.PropertyAccessExpression).expression === e);
}

// A class and its ancestors, nearest first.
function classChain(ch: ts.TypeChecker, instance: ts.Type): ts.InterfaceType[] {
  const out: ts.InterfaceType[] = [];
  let t: ts.Type | undefined = instance;
  while (t) {
    const target = ((t as ts.TypeReference).target ?? t) as ts.InterfaceType;
    out.push(target);
    t = ch.getBaseTypes(target)[0];
  }
  return out;
}

// A class's fields in the order JavaScript defines them on an instance: the
// root ancestor's first, and in each class its parameter properties, then
// its field declarations.
function fieldOrder(ch: ts.TypeChecker, instance: ts.Type): string[] {
  const out: string[] = [];
  for (const c of classChain(ch, instance).reverse()) {
    const d = c.symbol.declarations?.find(ts.isClassDeclaration);
    if (!d) continue;
    const ctor = d.members.find(ts.isConstructorDeclaration);
    for (const p of ctor?.parameters ?? [])
      if (ts.isIdentifier(p.name) && ts.getCombinedModifierFlags(p) & ts.ModifierFlags.ParameterPropertyModifier && !out.includes(p.name.text)) out.push(p.name.text);
    for (const m of d.members)
      if (ts.isPropertyDeclaration(m) && !isStatic(m) && ts.isIdentifier(m.name) && !out.includes(m.name.text)) out.push(m.name.text);
  }
  return out;
}

// The key under which Cls%fields passes the i-th of [carried] to Cls%init.
function initKey(carried: ts.Symbol[], i: number): string {
  const name = carried[i].name;
  return carried.findIndex((c) => c.name === name) === i ? `init%${name}` : `init%${name}%${i}`;
}

// A constructor's statements after its super(...) call.
function ctorStatements(ctor: ts.ConstructorDeclaration): ts.Statement[] {
  const stmts = [...(ctor.body?.statements ?? [])];
  const first = stmts[0];
  const call = first && ts.isExpressionStatement(first) ? skipParens(first.expression) : undefined;
  if (call && ts.isCallExpression(call) && call.expression.kind === ts.SyntaxKind.SuperKeyword) stmts.shift();
  return stmts;
}

// The index of the first of a constructor's statements that uses this other
// than to read or write one of its fields, or -1. A function inside that
// mentions this uses it too: it may run once the instance exists.
function ctorSplit(ch: ts.TypeChecker, stmts: readonly ts.Statement[]): number {
  const other = (n: ts.Node, nested: boolean): boolean => {
    if (n.kind === ts.SyntaxKind.SuperKeyword) return true;
    if (n.kind === ts.SyntaxKind.ThisKeyword) {
      if (nested) return true;
      const p = n.parent;
      if (!ts.isPropertyAccessExpression(p) || p.expression !== n) return true;
      const sym = ch.getSymbolAtLocation(p.name);
      return !sym || !(sym.flags & ts.SymbolFlags.Property) || !!(sym.flags & ts.SymbolFlags.Method) || fromLibraryDecl(sym);
    }
    if (isFunctionNode(n) && !ts.isArrowFunction(n)) return false;  // its own this
    const inner = nested || ts.isArrowFunction(n);
    return !!ts.forEachChild(n, (c) => other(c, inner) || undefined);
  };
  return stmts.findIndex((s) => other(s, false));
}

// What a constructor's statements may not do: return; or, before the
// instance exists, assign a field inside a try block or inside an
// expression, where a local would need a cell. After it exists, a field the
// statements before may leave unassigned cannot be assigned: the instance
// is built with every field.
function checkConstructor(ch: ts.TypeChecker, before: readonly ts.Statement[], after: readonly ts.Statement[], fields: ts.Symbol[]): void {
  const visit = (n: ts.Node, inTry: boolean, phase: "before" | "after"): void => {
    if (isFunctionNode(n)) return;
    if (ts.isReturnStatement(n)) throw new Unsupported("return in a constructor", n);
    const id = assignedIdentifier(n);
    if (id && ts.isPropertyAccessExpression(id.parent) && id.parent.expression.kind === ts.SyntaxKind.ThisKeyword) {
      const sym = ch.getSymbolAtLocation(id);
      if (phase === "before" && sym && fields.includes(sym)) {
        if (inTry) throw new Unsupported("a field assigned inside a try block in a constructor", n);
        if (!isStatementPosition(n as ts.Expression)) throw new Unsupported("a field assigned inside an expression in a constructor", n);
      }
    }
    ts.forEachChild(n, (c) => visit(c, inTry || ts.isTryStatement(n), phase));
  };
  before.forEach((s) => visit(s, false, "before"));
  after.forEach((s) => visit(s, false, "after"));
}

// The constructor's parameters and locals that its statements [after] use.
function carriedLocals(ch: ts.TypeChecker, after: readonly ts.Statement[], ctor: ts.ConstructorDeclaration): ts.Symbol[] {
  const out: ts.Symbol[] = [];
  const own = (d: ts.Node | undefined) => {
    for (let n = d; n; n = n.parent) {
      if (n === ctor) return true;
      if (after.includes(n as ts.Statement)) return false;
    }
    return false;
  };
  const visit = (n: ts.Node): void => {
    if (ts.isIdentifier(n)) {
      const sym = ch.getSymbolAtLocation(n);
      const d = sym?.valueDeclaration;
      if (sym && d && (ts.isParameter(d) || ts.isVariableDeclaration(d)) && own(d) && !out.includes(sym)
        && !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)) out.push(sym);
    }
    ts.forEachChild(n, visit);
  };
  after.forEach(visit);
  return out;
}

// The type arguments ancestor [impl] is instantiated at, seen from [instance]:
// for class Dog extends Animal<string>, Animal's are string.
function implTypeArgs(ch: ts.TypeChecker, instance: ts.Type, impl: ts.InterfaceType): ts.Type[] {
  let t: ts.Type | undefined = instance;
  while (t) {
    const target = ((t as ts.TypeReference).target ?? t) as ts.InterfaceType;
    if (target.symbol === impl.symbol) {
      const n = impl.typeParameters?.length ?? 0;
      if (n === 0) return [];
      if (t === target) return impl.typeParameters!;
      return ch.getTypeArguments(t as ts.TypeReference).slice(0, n);
    }
    t = ch.getBaseTypes(target as ts.InterfaceType)[0];
  }
  return [];
}

// --- which locals are cells ------------------------------------------------------------

// The locals of [node] that must live in a cell, {mut contents: T}:
//   - one a nested function captures and something reassigns, since a
//     closure and its creator must see the same variable;
//   - one a try block assigns, since the catch block must see the assignments
//     made before the throw;
//   - one assigned inside a larger expression, as main_named's C front end
//     does, so a branch of && or ?: cannot rename it on one path only.
// Every other local is renamed on each assignment instead.
function cellsOf(node: FunctionNode | ts.Statement[], checker: ts.TypeChecker): Set<ts.Symbol> {
  const declared = new Set<ts.Symbol>();
  const roots: ts.Node[] = Array.isArray(node) ? node : [node];
  const declare = (name: ts.Node) => {
    const sym = checker.getSymbolAtLocation(name);
    if (sym) declared.add(sym);
  };
  if (!Array.isArray(node)) for (const p of node.parameters) declare(p.name);
  const own = (n: ts.Node): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) declare(n.name);
    if (ts.isFunctionDeclaration(n) && n.name && n !== node) { declare(n.name); return; }
    if (isFunctionNode(n) && n !== node) return;
    ts.forEachChild(n, own);
  };
  roots.forEach((r) => (Array.isArray(node) ? own(r) : ts.forEachChild(r, own)));

  const captured = new Set<ts.Symbol>(), assigned = new Set<ts.Symbol>(), inTry = new Set<ts.Symbol>();
  const inExpression = new Set<ts.Symbol>();
  const visit = (n: ts.Node, nested: boolean, tryDepth: number): void => {
    const isNested = nested || (isFunctionNode(n) && n !== node);
    if (ts.isIdentifier(n) && isNested) {
      const sym = checker.getSymbolAtLocation(n);
      if (sym && declared.has(sym)) captured.add(sym);
    }
    const assignedName = assignedIdentifier(n);
    if (assignedName) {
      const sym = checker.getSymbolAtLocation(assignedName);
      if (sym) {
        assigned.add(sym);
        if (tryDepth > 0 && !isNested) inTry.add(sym);
        if (!isStatementPosition(n as ts.Expression)) inExpression.add(sym);
      }
    }
    if (ts.isTryStatement(n)) {
      visit(n.tryBlock, isNested, tryDepth + 1);
      // With a finally, the catch block runs inside a leto too (see tryStmt).
      if (n.catchClause) visit(n.catchClause, isNested, n.finallyBlock ? tryDepth + 1 : tryDepth);
      if (n.finallyBlock) visit(n.finallyBlock, isNested, tryDepth);
      return;
    }
    ts.forEachChild(n, (c) => visit(c, isNested, tryDepth));
  };
  roots.forEach((r) => visit(r, false, 0));
  return new Set([...declared].filter((s) => (captured.has(s) && assigned.has(s)) || inTry.has(s) || inExpression.has(s)));
}

// --- syntax helpers ------------------------------------------------------------------

// The construct signatures declared beside [d]: in every declaration of its
// interface, or in its type literal, as declare var URLSearchParams: { new(...) }
// has it.
function constructSignatures(ch: ts.TypeChecker, d: ts.ConstructSignatureDeclaration): ts.ConstructSignatureDeclaration[] {
  const owner = d.parent;
  if (ts.isInterfaceDeclaration(owner)) {
    const sym = ch.getSymbolAtLocation(owner.name);
    return (sym?.declarations ?? [owner]).flatMap((x) => (ts.isInterfaceDeclaration(x) ? x.members.filter(ts.isConstructSignatureDeclaration) : []));
  }
  return ts.isTypeLiteralNode(owner) ? owner.members.filter(ts.isConstructSignatureDeclaration) : [d];
}

// Whether a member is declared in a library's declaration file, as Error's
// message is.
function fromLibraryDecl(sym: ts.Symbol): boolean {
  return !!sym.declarations?.[0]?.getSourceFile().isDeclarationFile;
}

// A member's name, x or #x, or undefined for a computed one.
function memberName(n: ts.PropertyName | undefined): string | undefined {
  return n && (ts.isIdentifier(n) || ts.isPrivateIdentifier(n)) ? n.text : undefined;
}

function isFunctionNode(n: ts.Node): n is FunctionNode {
  return ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isArrowFunction(n) || ts.isMethodDeclaration(n)
    || ts.isConstructorDeclaration(n) || ts.isGetAccessor(n) || ts.isSetAccessor(n);
}

function skipParens(e: ts.Expression): ts.Expression {
  while (ts.isParenthesizedExpression(e)) e = e.expression;
  return e;
}

function isAssignmentOp(k: ts.SyntaxKind): boolean {
  return k >= ts.SyntaxKind.FirstAssignment && k <= ts.SyntaxKind.LastAssignment;
}

function isLiteral(e: ts.Expression): boolean {
  return ts.isStringLiteral(e) || ts.isNumericLiteral(e) || e.kind === ts.SyntaxKind.TrueKeyword
    || e.kind === ts.SyntaxKind.FalseKeyword || e.kind === ts.SyntaxKind.NullKeyword
    || (ts.isIdentifier(e) && e.text === "undefined");
}

// Color.Red: an enum member, which is a literal at run time.
function isEnumMember(ch: ts.TypeChecker, e: ts.Expression): boolean {
  if (!ts.isPropertyAccessExpression(e)) return false;
  const t = ch.getTypeAtLocation(e);
  return !!(t.flags & ts.TypeFlags.EnumLiteral) && !!(t.flags & (ts.TypeFlags.NumberLiteral | ts.TypeFlags.StringLiteral));
}

// A statement after which control never reaches the next statement.
function exits(s: ts.Statement): boolean {
  if (ts.isReturnStatement(s) || ts.isThrowStatement(s) || ts.isBreakStatement(s) || ts.isContinueStatement(s)) return true;
  if (ts.isBlock(s)) return s.statements.some(exits);
  if (ts.isIfStatement(s)) return !!s.elseStatement && exits(s.thenStatement) && exits(s.elseStatement);
  return false;
}

// x op= e as the operator it applies.
const COMPOUND: Partial<Record<ts.SyntaxKind, ts.SyntaxKind>> = {
  [ts.SyntaxKind.PlusEqualsToken]: ts.SyntaxKind.PlusToken,
  [ts.SyntaxKind.MinusEqualsToken]: ts.SyntaxKind.MinusToken,
  [ts.SyntaxKind.AsteriskEqualsToken]: ts.SyntaxKind.AsteriskToken,
  [ts.SyntaxKind.SlashEqualsToken]: ts.SyntaxKind.SlashToken,
  [ts.SyntaxKind.PercentEqualsToken]: ts.SyntaxKind.PercentToken,
};

// Whether an assignment's value is discarded: a statement of its own, or a
// for loop's initializer or update.
function isStatementPosition(e: ts.Expression): boolean {
  let n: ts.Node = e;
  while (ts.isParenthesizedExpression(n.parent)) n = n.parent;
  const p = n.parent;
  return ts.isExpressionStatement(p) || (ts.isForStatement(p) && (p.incrementor === n || p.initializer === n));
}

// The identifier an assignment, compound assignment, ++, or -- writes.
function assignedIdentifier(n: ts.Node): ts.Identifier | undefined {
  let lhs: ts.Expression | undefined;
  if (ts.isBinaryExpression(n) && isAssignmentOp(n.operatorToken.kind)) lhs = n.left;
  if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n))
    && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) lhs = n.operand;
  if (!lhs) return undefined;
  const t = skipParens(lhs);
  // this.f, which a constructor treats as a local until the instance exists.
  if (ts.isPropertyAccessExpression(t) && t.expression.kind === ts.SyntaxKind.ThisKeyword) return t.name as ts.Identifier;
  return ts.isIdentifier(t) ? t : undefined;
}

function bindingNames(n: ts.BindingName): ts.Identifier[] {
  if (ts.isIdentifier(n)) return [n];
  return n.elements.flatMap((el) => (ts.isOmittedExpression(el) ? [] : bindingNames(el.name)));
}

// The identifiers a destructuring assignment's left side writes.
function patternTargets(n: ts.Expression): ts.Identifier[] {
  const t = skipParens(n);
  if (ts.isIdentifier(t)) return [t];
  if (ts.isArrayLiteralExpression(t)) return t.elements.flatMap((el) => (ts.isOmittedExpression(el) ? [] : patternTargets(el)));
  if (ts.isObjectLiteralExpression(t))
    return t.properties.flatMap((p) =>
      ts.isShorthandPropertyAssignment(p) ? [p.name] : ts.isPropertyAssignment(p) ? patternTargets(p.initializer) : []);
  return [];
}

type Jump = "return" | "break" | "continue";

// The jumps that leave a block: any return outside a nested function, and a
// break or continue outside a nested loop.
function jumpKinds(block: ts.Node): Set<Jump> {
  const found = new Set<Jump>();
  const visit = (n: ts.Node, inLoop: boolean, inSwitch: boolean, labels: Set<string>): void => {
    if (ts.isReturnStatement(n)) found.add("return");
    if ((ts.isBreakStatement(n) || ts.isContinueStatement(n)) && n.label) {
      if (!labels.has(n.label.text)) throw new Unsupported("break or continue to a label outside a try block", n);
    } else {
      if (ts.isBreakStatement(n) && !inLoop && !inSwitch) found.add("break");
      if (ts.isContinueStatement(n) && !inLoop) found.add("continue");
    }
    if (n !== block && isFunctionNode(n)) return;
    const loop = inLoop || ts.isIterationStatement(n, false);
    const sw = inSwitch || ts.isSwitchStatement(n);
    const inner = ts.isLabeledStatement(n) ? new Set(labels).add(n.label.text) : labels;
    ts.forEachChild(n, (c) => visit(c, loop, sw, inner));
  };
  visit(block, false, false, new Set());
  return found;
}

// Whether a function's own body uses this. An arrow function's this is its
// creator's, so it counts; a nested ordinary function has its own.
function usesThis(fn: FunctionNode): boolean {
  const visit = (n: ts.Node): boolean => {
    if (n.kind === ts.SyntaxKind.ThisKeyword) return true;
    if (n !== fn && (ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n))) return false;
    return !!ts.forEachChild(n, (c) => visit(c) || undefined);
  };
  return visit(fn);
}

function hasCall(n: ts.Node): boolean {
  return ts.isCallExpression(n) || ts.isNewExpression(n) || !!ts.forEachChild(n, (c) => hasCall(c) || undefined);
}

function isReadonlyArrayType(t: ts.Type): boolean {
  const target = (t as ts.TypeReference).target;
  return (target?.symbol ?? t.symbol)?.name === "ReadonlyArray";
}

function isObjectish(t: ts.Type): boolean {
  if (t.isIntersection()) return t.types.every(isObjectish);
  return !!(t.flags & ts.TypeFlags.Object);
}

// Whether a symbol comes from TypeScript's own library declarations, so that
// console, String, and undefined mean the built-ins and not a user's binding.
function isLibSymbol(sym: ts.Symbol): boolean {
  const decls = sym.declarations ?? [];
  return decls.length === 0 || decls.every((d) => d.getSourceFile().isDeclarationFile);
}

// The members of [m] a test against [target] can hit and can miss. A member
// of type any can be either.
function splitBy(ch: ts.TypeChecker, m: ts.Type, target: ts.Type): [ts.Type[], ts.Type[]] {
  if (m.flags & ts.TypeFlags.Any) return [[target], [m]];
  if (ch.isTypeAssignableTo(m, target)) return [[m], []];
  if (ch.isTypeAssignableTo(target, m)) return [[target], [m]];
  return [[], [m]];
}
