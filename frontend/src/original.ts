// A skipped function's original code, so the output still runs it: its
// source, compiled by TypeScript's own transpiler, with each name it uses
// from the rest of the program rewritten to what the output holds there.
//
//   - a top-level function: the function, by its core name;
//   - a top-level variable functions use: its cell's contents, x.contents;
//   - new C(...) of a program class: the class's constructor function;
//   - C.m(...) and C.f of a class's static members: their function or cell;
//   - E.A of an enum: the member's value;
//   - a name imported from a module outside the program: that module's member.
//
// Each such name is written __tshl_ref_i, for the i-th reference; the
// backend fills it in. Code that uses a program name any other way, such as
// a class as a value or super, cannot run outside its class, and stays
// skipped (NoOriginal).
//
// The code is trusted, as the skipped function's signature is: it is not
// checked, but runs as it did in the original program.

import * as ts from "typescript";
import * as C from "./core";
import type { Ctx } from "./translate";

export class NoOriginal extends Error {}

const MARKER = "__tshl_ref_";

interface Edit { start: number; end: number; text: string }

class Rewriter {
  private edits: Edit[] = [];
  private refs: C.Ref[] = [];
  private keys = new Map<string, number>();

  constructor(private ctx: Ctx, private self: boolean) {}

  // The i-th reference's placeholder.
  ref(r: C.Ref): string {
    const key = JSON.stringify(r);
    let i = this.keys.get(key);
    if (i === undefined) {
      i = this.refs.length;
      this.refs.push(r);
      this.keys.set(key, i);
    }
    return `${MARKER}${i}`;
  }

  replace(start: number, end: number, text: string): void {
    this.edits = this.edits.filter((e) => e.end <= start || e.start >= end);
    this.edits.push({ start, end, text });
  }

  replaceNode(node: ts.Node, text: string): void {
    this.replace(node.getStart(), node.getEnd(), text);
  }

  // The source text of [start, end), with the edits inside it made.
  text(sf: ts.SourceFile, start: number, end: number): string {
    let out = "";
    let at = start;
    for (const e of [...this.edits].filter((e) => e.start >= start && e.end <= end).sort((a, b) => a.start - b.start)) {
      out += sf.text.slice(at, e.start) + e.text;
      at = e.end;
    }
    return out + sf.text.slice(at, end);
  }

  textOf(node: ts.Node): string {
    return this.text(node.getSourceFile(), node.getStart(), node.getEnd());
  }

  // Rewrite every use of a program name under node.
  visit(node: ts.Node): void {
    const ch = this.ctx.checker;
    if (ts.isTypeNode(node) && !ts.isExpressionWithTypeArguments(node)) return;
    if (ts.isInterfaceDeclaration(node) || ts.isTypeAliasDeclaration(node) || ts.isTypeParameterDeclaration(node)) return;
    if (node.kind === ts.SyntaxKind.SuperKeyword) throw new NoOriginal("it uses super, which needs its class");
    if (ts.isPrivateIdentifier(node)) throw new NoOriginal("it uses a #private member, which needs its class");
    if (ts.canHaveDecorators(node) && (ts.getDecorators(node)?.length ?? 0) > 0) throw new NoOriginal("it uses a decorator");

    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.InstanceOfKeyword && ts.isIdentifier(node.right)) {
      const cls = this.programClass(node.right);
      if (cls) {
        this.visit(node.left);
        this.replaceNode(node, `${this.ref({ brand: cls })}(${this.textOf(node.left)})`);
        return;
      }
    }
    if (ts.isNewExpression(node) && ts.isIdentifier(node.expression)) {
      const cls = this.programClass(node.expression);
      if (cls) {
        node.arguments?.forEach((a) => this.visit(a));
        const ctor = this.ref({ name: `${cls}%new` });
        if (node.arguments) this.replace(node.getStart(), node.arguments.pos - 1, ctor);
        else this.replaceNode(node, `${ctor}()`);
        return;
      }
    }
    if ((ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) && ts.isIdentifier(node.expression)) {
      const target = this.resolve(node.expression);
      if (target && target.flags & ts.SymbolFlags.Enum && this.inProgram(target)) {
        // E.A: the member's value. (getConstantValue on the read answers
        // only for a const enum; on the member itself, for any enum.)
        const key = ts.isPropertyAccessExpression(node) ? node.name
          : ts.isStringLiteral(node.argumentExpression) ? node.argumentExpression : undefined;
        const member = key && ch.getSymbolAtLocation(key)?.valueDeclaration;
        const v = member && ts.isEnumMember(member) ? ch.getConstantValue(member) : undefined;
        if (v !== undefined) {
          this.replaceNode(node, JSON.stringify(v));
          return;
        }
      }
      // m.x, with m a namespace import of a program file: x itself.
      if (target && target.flags & ts.SymbolFlags.ValueModule && ts.isPropertyAccessExpression(node)
        && target.valueDeclaration && ts.isSourceFile(target.valueDeclaration) && !target.valueDeclaration.isDeclarationFile) {
        const member = ch.getSymbolAtLocation(node.name);
        const text = member && ts.isIdentifier(node.name) ? this.nameText(node.name, member) : undefined;
        if (text === undefined) throw new NoOriginal(`it uses ${node.getText()}`);
        this.replaceNode(node, text);
        return;
      }
      const cls = this.programClass(node.expression);
      if (cls && ts.isPropertyAccessExpression(node)) {
        const member = ch.getSymbolAtLocation(node.name);
        const cell = member && this.ctx.globalVars.get(member);
        if (cell) this.replaceNode(node, `${this.ref({ name: cell })}.contents`);
        else if (member && member.flags & ts.SymbolFlags.Method) this.replaceNode(node, this.ref({ name: `${cls}%static%${node.name.text}` }));
        else throw new NoOriginal(`it uses ${node.getText()}`);
        return;
      }
    }
    if (ts.isIdentifier(node)) {
      this.identifier(node);
      return;
    }
    ts.forEachChild(node, (c) => this.visit(c));
  }

  private identifier(id: ts.Identifier): void {
    const ch = this.ctx.checker;
    const parent = id.parent;
    // A name that only labels something: a declaration's own name, a field
    // or member name, a label.
    if ((ts.isPropertyAccessExpression(parent) && parent.name === id)
      || (ts.isPropertyAssignment(parent) && parent.name === id)
      || (ts.isMethodDeclaration(parent) && parent.name === id)
      || (ts.isPropertyDeclaration(parent) && parent.name === id)
      || (ts.isGetAccessor(parent) || ts.isSetAccessor(parent)) && parent.name === id
      || (ts.isBindingElement(parent) && parent.propertyName === id)
      || (ts.isLabeledStatement(parent) || ts.isBreakOrContinueStatement(parent))
      || ((ts.isVariableDeclaration(parent) || ts.isFunctionDeclaration(parent) || ts.isClassDeclaration(parent)
        || ts.isParameter(parent) || ts.isBindingElement(parent) || ts.isFunctionExpression(parent)
        || ts.isEnumDeclaration(parent) || ts.isEnumMember(parent)) && parent.name === id))
      return;
    const shorthand = ts.isShorthandPropertyAssignment(parent) && parent.name === id;
    const sym0 = shorthand ? ch.getShorthandAssignmentValueSymbol(parent) : ch.getSymbolAtLocation(id);
    if (!sym0) return;
    const text = this.nameText(id, sym0);
    if (text === undefined) return;
    if (shorthand) this.replaceNode(parent, `${id.text}: ${text}`);
    else this.replaceNode(id, text);
  }

  // What the output holds for a name, or undefined when it is the code's
  // own or the host's, such as console.
  nameText(id: ts.Identifier, sym0: ts.Symbol): string | undefined {
    const ch = this.ctx.checker;
    if (sym0.flags & ts.SymbolFlags.Alias) {
      const ext = this.externalImport(sym0);
      if (ext) return this.ref(ext);
    }
    const sym = sym0.flags & ts.SymbolFlags.Alias ? ch.getAliasedSymbol(sym0) : sym0;
    if (!this.inProgram(sym)) return undefined;
    const cell = this.ctx.globalVars.get(sym);
    if (cell) return `${this.ref({ name: cell })}.contents`;
    // An overloaded function's implementation is its declaration with a body.
    const decl = sym.declarations?.find((d) => ts.isFunctionDeclaration(d) && d.body) ?? sym.valueDeclaration;
    if (decl && ts.isFunctionDeclaration(decl) && ts.isSourceFile(decl.parent)) {
      const name = this.ctx.globals.of(decl);
      if (!name) throw new NoOriginal(`it uses ${id.text}, which has no body`);
      return this.ref({ name });
    }
    if (sym.flags & ts.SymbolFlags.Class && decl && ts.isSourceFile(decl.parent))
      throw new NoOriginal(`it uses the class ${id.text} other than to construct it or reach a static member`);
    if (sym.flags & ts.SymbolFlags.Enum) return enumObject(ch, sym, id);
    if (sym.flags & ts.SymbolFlags.ValueModule) throw new NoOriginal(`it uses the module ${id.text} as a value`);
    if (decl && (ts.isVariableDeclaration(decl) || ts.isFunctionDeclaration(decl)) && this.topLevel(decl) && !this.ownTop.has(sym))
      throw new NoOriginal(`it uses ${id.text}, which the output does not keep`);
    return undefined;
  }

  // Top-level variables the code being rewritten declares itself: a file's
  // own top-level code, which keeps the variables no function uses.
  ownTop = new Set<ts.Symbol>();

  private topLevel(d: ts.Node): boolean {
    let n: ts.Node = d;
    while (ts.isVariableDeclaration(n) || ts.isVariableDeclarationList(n)) n = n.parent;
    return ts.isVariableStatement(n) ? ts.isSourceFile(n.parent) : ts.isSourceFile(n.parent);
  }

  // The program class a name resolves to, by its core name.
  private programClass(id: ts.Identifier): string | undefined {
    const sym = this.resolve(id);
    if (!sym || !(sym.flags & ts.SymbolFlags.Class) || !this.inProgram(sym)) return undefined;
    const decl = sym.valueDeclaration;
    if (!decl || !ts.isClassDeclaration(decl) || !ts.isSourceFile(decl.parent)) return undefined;
    return this.ctx.globals.typeName(sym);
  }

  private resolve(id: ts.Identifier): ts.Symbol | undefined {
    const ch = this.ctx.checker;
    const sym = ch.getSymbolAtLocation(id);
    return sym && sym.flags & ts.SymbolFlags.Alias ? ch.getAliasedSymbol(sym) : sym;
  }

  // Whether a symbol is declared in the program's own source.
  private inProgram(sym: ts.Symbol): boolean {
    const d = sym.valueDeclaration ?? sym.declarations?.[0];
    return !!d && !d.getSourceFile().isDeclarationFile;
  }

  // A name imported from a module outside the program, as that module's member.
  private externalImport(alias: ts.Symbol): C.Ref | undefined {
    const ch = this.ctx.checker;
    const d = alias.declarations?.[0];
    if (!d) return undefined;
    let decl: ts.Node;
    let path: string[];
    if (ts.isImportSpecifier(d)) {
      decl = d.parent.parent.parent;
      path = [(d.propertyName ?? d.name).text];
    } else if (ts.isImportClause(d)) {
      decl = d.parent;
      path = ["default"];
    } else if (ts.isNamespaceImport(d)) {
      decl = d.parent.parent;
      path = [];
    } else return undefined;
    if (!ts.isImportDeclaration(decl) || !ts.isStringLiteral(decl.moduleSpecifier)) return undefined;
    const target = ch.getSymbolAtLocation(decl.moduleSpecifier);
    const file = target?.valueDeclaration;
    if (file && ts.isSourceFile(file) && !file.isDeclarationFile) return undefined;
    return { module: decl.moduleSpecifier.text, path };
  }

  result(js: string): C.Original {
    return { js, refs: this.refs, self: this.self };
  }
}

// TypeScript's own transpiler, on a function expression.
function compile(text: string): string {
  const out = ts.transpileModule(`(${text})`, {
    compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext },
    reportDiagnostics: false,
  }).outputText;
  return out.trim().replace(/;$/, "");
}

function check(node: ts.Node): void {
  if (node.getSourceFile().text.includes(MARKER)) throw new NoOriginal(`its file contains ${MARKER}`);
}

function stripModifiers(r: Rewriter, node: ts.Node, keep: (k: ts.SyntaxKind) => boolean): void {
  const mods = ts.canHaveModifiers(node) ? ts.getModifiers(node) ?? [] : [];
  for (const m of mods) if (!keep(m.kind)) r.replace(m.getStart(), m.getEnd(), "");
}

// A top-level function.
export function originalFunction(ctx: Ctx, decl: ts.FunctionDeclaration): C.Original {
  check(decl);
  if (!decl.body) throw new NoOriginal("it has no body");
  const r = new Rewriter(ctx, false);
  r.visit(decl.body);
  decl.parameters.forEach((p) => r.visit(p));
  stripModifiers(r, decl, (k) => k === ts.SyntaxKind.AsyncKeyword);
  // Its own name is kept, so the function's name property is the original's.
  return r.result(compile(r.textOf(decl)));
}

// A method, instance or static: the core passes an instance method its
// receiver first.
export function originalMethod(ctx: Ctx, m: ts.MethodDeclaration): C.Original {
  check(m);
  if (!m.body || !ts.isIdentifier(m.name)) throw new NoOriginal("it has no body or a computed name");
  const isStatic = !!(ts.getCombinedModifierFlags(m) & ts.ModifierFlags.Static);
  const r = new Rewriter(ctx, !isStatic);
  if (isStatic && containsThis(m.body)) throw new NoOriginal("a static method using this");
  r.visit(m.body);
  m.parameters.forEach((p) => r.visit(p));
  const sf = m.getSourceFile();
  const isAsync = !!ts.getModifiers(m)?.some((x) => x.kind === ts.SyntaxKind.AsyncKeyword);
  const head = `${isAsync ? "async " : ""}function${m.asteriskToken ? "*" : ""} ${m.name.text}`;
  const rest = r.text(sf, m.typeParameters ? m.typeParameters.pos - 1 : m.parameters.pos - 1, m.getEnd());
  return r.result(compile(head + rest));
}

// A class's constructor function, Cls%new, from its fields and constructor:
// they run as the original class's do, on an instance of a class holding only
// them, which then gets what the core's instances have: the class's brand,
// hidden as the core hides brands, and a slot for each method, calling the
// method's function with the instance.
export function originalConstructor(ctx: Ctx, decl: ts.ClassDeclaration, cls: string, methods: string[]): C.Original {
  check(decl);
  if (decl.heritageClauses?.some((h) => h.token === ts.SyntaxKind.ExtendsKeyword))
    throw new NoOriginal("it extends another class, whose constructor it needs");
  const r = new Rewriter(ctx, false);
  const parts = decl.members.filter((m) => (ts.isPropertyDeclaration(m) && !isStatic(m)) || ts.isConstructorDeclaration(m));
  // Their modifiers stay: the transpiler reads them, as a parameter
  // property's makes it one.
  for (const m of parts) r.visit(m);
  const sf = decl.getSourceFile();
  const body = parts.map((m) => r.text(sf, m.getStart(), m.getEnd())).join("\n");
  const token = r.ref({ token: cls });
  const slots = methods.map((m) => `self[${JSON.stringify(m)}] = (...a) => ${r.ref({ name: `${cls}%${m}` })}(self, ...a);`).join("\n");
  const name = decl.name?.text ?? "";
  return r.result(compile(`function (...args) {
const self = new (class ${name} {\n${body}\n})(...args);
Object.defineProperty(self, ${JSON.stringify(`is%${cls}`)}, { value: ${token}, enumerable: false });
${slots}
return self;
}`));
}

function isStatic(m: ts.ClassElement): boolean {
  return !!(ts.getCombinedModifierFlags(m as ts.Declaration) & ts.ModifierFlags.Static);
}

// A file's top-level code. Its declarations of variables that functions use
// write their cells; the rest stay local to it.
export function originalMain(ctx: Ctx, statements: ts.Statement[], defaults: Map<ts.Node, string>): C.Original {
  if (statements.length === 0) throw new NoOriginal("it is empty");
  check(statements[0]);
  const ch = ctx.checker;
  const r = new Rewriter(ctx, false);
  for (const s of statements)
    if (ts.isVariableStatement(s))
      for (const d of s.declarationList.declarations)
        if (ts.isIdentifier(d.name)) {
          const sym = ch.getSymbolAtLocation(d.name);
          if (sym && !ctx.globalVars.has(sym)) r.ownTop.add(sym);
        }
  for (const s of statements) {
    if (ts.isClassDeclaration(s)) {
      // A class declaration is here for its static fields, which the
      // declaration initializes, in order, into their cells.
      const inits: string[] = [];
      for (const m of s.members) {
        if (ts.isClassStaticBlockDeclaration(m)) throw new NoOriginal("its class has a static block");
        if (!ts.isPropertyDeclaration(m) || !isStatic(m)) continue;
        const sym = ch.getSymbolAtLocation(m.name);
        const cell = sym && ctx.globalVars.get(sym);
        if (!cell) throw new NoOriginal(`its class's static field ${m.name.getText()} has no cell`);
        if (m.initializer && containsThis(m.initializer)) throw new NoOriginal("a static field's initializer uses this");
        if (m.initializer) r.visit(m.initializer);
        inits.push(`${r.ref({ name: cell })}.contents = ${m.initializer ? r.textOf(m.initializer) : "undefined"};`);
      }
      r.replaceNode(s, inits.join("\n"));
      continue;
    }
    if (containsTopLevelAwait(s)) throw new NoOriginal("it uses await at the top level");
    if (ts.isExportAssignment(s)) {
      if (s.isExportEquals) throw new NoOriginal("it uses export =");
      r.visit(s.expression);
      const cell = defaults.get(s);
      r.replaceNode(s, cell ? `${r.ref({ name: cell })}.contents = ${r.textOf(s.expression)};` : "");
      continue;
    }
    r.visit(s);
    stripModifiers(r, s, () => false);
    if (ts.isVariableStatement(s)) {
      const decls = s.declarationList.declarations;
      const cellOf = (d: ts.VariableDeclaration) => {
        const sym = ts.isIdentifier(d.name) ? ch.getSymbolAtLocation(d.name) : undefined;
        return sym && ctx.globalVars.get(sym);
      };
      if (!decls.some((d) => cellOf(d) || !ts.isIdentifier(d.name) && bindsCell(ctx, d.name))) continue;
      const keyword = s.declarationList.flags & ts.NodeFlags.Const ? "const" : s.declarationList.flags & ts.NodeFlags.Let ? "let" : "var";
      const parts = decls.map((d) => {
        if (!ts.isIdentifier(d.name)) throw new NoOriginal("it destructures into a variable functions use");
        const init = d.initializer ? r.textOf(d.initializer) : "undefined";
        const cell = cellOf(d);
        return cell ? `${r.ref({ name: cell })}.contents = ${init};` : `${keyword} ${d.name.text} = ${init};`;
      });
      r.replaceNode(s, parts.join("\n"));
    }
  }
  const sf = statements[0].getSourceFile();
  const body = statements.map((s) => r.text(sf, s.getStart(), s.getEnd())).join("\n");
  return r.result(compile(`function () {\n${body}\n}`));
}

// An enum used as an object, as E[E.A] does: the object tsc builds for it,
// written out, as its members are constants.
function enumObject(ch: ts.TypeChecker, sym: ts.Symbol, id: ts.Identifier): string {
  const decl = sym.declarations?.find(ts.isEnumDeclaration);
  if (!decl) throw new NoOriginal(`it uses the enum ${id.text}, which has no declaration`);
  const fields: string[] = [];
  for (const m of decl.members) {
    const v = ch.getConstantValue(m);
    if (v === undefined || !ts.isIdentifier(m.name)) throw new NoOriginal(`it uses the enum ${id.text}, which has a computed member`);
    fields.push(`${JSON.stringify(m.name.text)}: ${JSON.stringify(v)}`);
    if (typeof v === "number") fields.push(`${JSON.stringify(String(v))}: ${JSON.stringify(m.name.text)}`);
  }
  return `Object.freeze({ ${fields.join(", ")} })`;
}

function bindsCell(ctx: Ctx, name: ts.BindingName): boolean {
  if (ts.isIdentifier(name)) {
    const sym = ctx.checker.getSymbolAtLocation(name);
    return !!sym && ctx.globalVars.has(sym);
  }
  return name.elements.some((e) => !ts.isOmittedExpression(e) && bindsCell(ctx, e.name));
}

function containsThis(n: ts.Node): boolean {
  if (n.kind === ts.SyntaxKind.ThisKeyword) return true;
  if (ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isClassLike(n)) return false;
  return !!ts.forEachChild(n, (c) => containsThis(c) || undefined);
}

function containsTopLevelAwait(n: ts.Node): boolean {
  if (ts.isAwaitExpression(n) || (ts.isForOfStatement(n) && n.awaitModifier)) return true;
  if (ts.isFunctionLike(n) || ts.isClassLike(n)) return false;
  return !!ts.forEachChild(n, (c) => containsTopLevelAwait(c) || undefined);
}
