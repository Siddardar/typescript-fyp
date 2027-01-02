// Translating types: E[[.]] in main_named's notation.
//
// The input is a type tsc has already resolved, not the syntax the programmer
// wrote, so a mapped or conditional type that tsc reduces to an object type is
// an object type here.

import * as ts from "typescript";
import * as C from "./core";
import { Globals } from "./names";
import { LIBRARY_PREDS, LIBRARY_PROTOCOLS, protocolBrand } from "./prims";

// A construct outside the subset. The function containing it is skipped.
export class Unsupported extends Error {
  constructor(public construct: string, public node?: ts.Node) {
    super(construct);
  }
}

interface PredDecl { params: string[]; ty: C.Ty }

export class Types {
  // Named types, in the order they were first needed. A name maps to null
  // while its body is being translated, so a recursive reference finds it.
  private preds = new Map<string, PredDecl | null>();
  private failed = new Map<string, Unsupported>();
  private order: string[] = [];
  // Type parameters whose constraint is being translated, to refuse a bound
  // that mentions its own parameter (T extends Comparable<T>).
  private bounding = new Set<ts.Type>();
  // What the type `this` stands for, inside a method or a library signature.
  private thisTy: C.Ty | undefined;

  constructor(private checker: ts.TypeChecker, private globals: Globals) {
    for (const name of Object.keys(LIBRARY_PREDS)) globals.reserve(name);
  }

  decls(): C.Decl[] {
    return this.order.flatMap((name): C.Decl[] => {
      const p = this.preds.get(name);
      if (!p) return [];
      return [p.params.length ? { d: "pred", name, params: p.params, ty: p.ty } : { d: "pred", name, ty: p.ty }];
    });
  }

  // Named recursion goes through preds. Expanding anonymous types and
  // growing generic instantiations must also terminate on unsupported input.
  private depth = 0;
  ty(t: ts.Type): C.Ty {
    if (this.depth >= 128) throw new Unsupported("type expansion exceeds 128 levels");
    this.depth++;
    try {
      return this.translateType(t);
    } finally {
      this.depth--;
    }
  }

  private translateType(t: ts.Type): C.Ty {
    const f = t.flags;
    // any and unknown are every value but a tracked exception, as main_named
    // translates Python's Any (App. C.6). The translation casts an any value
    // wherever a use needs more (see translate.ts).
    if (f & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) return C.notTE;
    if (f & ts.TypeFlags.Never) return C.bot;
    // A library alias such as Partial<T> or Readonly<T> is translated from the
    // type tsc resolves, since its declaration is a mapped type.
    const alias = t.aliasSymbol && !isLibSymbol(t.aliasSymbol) ? t.aliasSymbol : undefined;
    if (alias && t.aliasTypeArguments?.length) return this.genericAlias(t);
    if (alias && (t.isUnion() || t.isIntersection() || f & ts.TypeFlags.Object))
      return this.named(alias, [], [], () => this.structural(t));
    return this.structural(t);
  }

  // Translate with `this` standing for [self].
  withThis<T>(self: C.Ty, f: () => T): T {
    const saved = this.thisTy;
    this.thisTy = self;
    try {
      return f();
    } finally {
      this.thisTy = saved;
    }
  }

  // type Box<T> = { v: T }, used at Box<number>: a pred with a parameter,
  // applied to the arguments.
  private genericAlias(t: ts.Type): C.Ty {
    const sym = t.aliasSymbol!;
    const decl = sym.declarations?.find(ts.isTypeAliasDeclaration);
    if (!decl?.typeParameters) throw new Unsupported(`generic type ${sym.name}`);
    const params = decl.typeParameters.map((p) => p.name.text);
    // TypeScript can omit trailing defaults from aliasTypeArguments.
    // A default may refer directly to an earlier argument (e.g. P = S).
    const supplied = [...t.aliasTypeArguments!];
    for (const param of decl.typeParameters.slice(supplied.length)) {
      const fallback = param.default;
      if (!fallback) throw new Unsupported(`missing type argument for ${sym.name}`);
      const defaultType = this.checker.getTypeFromTypeNode(fallback);
      const previous = decl.typeParameters.findIndex((p) => this.checker.getTypeAtLocation(p) === defaultType);
      if (previous >= 0 && previous < supplied.length) {
        supplied.push(supplied[previous]);
      } else {
        // A nested reference needs substitution throughout the default.
        const referencesParameter = (node: ts.Node): boolean =>
          (ts.isIdentifier(node) && decl.typeParameters!.some((p) =>
            this.checker.getSymbolAtLocation(node) === this.checker.getSymbolAtLocation(p.name))) ||
          !!ts.forEachChild(node, referencesParameter);
        if (referencesParameter(fallback)) throw new Unsupported("dependent generic default", fallback);
        supplied.push(defaultType);
      }
    }
    const args = supplied.map((a) => this.ty(a));
    return this.named(sym, params, args, () => this.structural(this.checker.getDeclaredTypeOfSymbol(sym)));
  }

  private structural(t: ts.Type): C.Ty {
    const f = t.flags;
    const F = ts.TypeFlags;
    if (f & F.BooleanLiteral) return { t: "lit", bool: this.checker.typeToString(t) === "true" };
    if (f & F.Boolean) return C.bool;
    if (f & F.String) return C.str;
    if (f & F.Number) return C.float;
    // An enum member is its value at run time, so it is a literal type here.
    if (f & F.StringLiteral) return { t: "lit", str: (t as ts.StringLiteralType).value };
    if (f & F.NumberLiteral) return { t: "lit", num: (t as ts.NumberLiteralType).value };
    if (f & F.Null) return C.nullTy;
    if (f & (F.Undefined | F.Void)) return C.undefinedTy;
    if (f & (F.BigInt | F.BigIntLiteral | F.ESSymbol | F.UniqueESSymbol))
      throw new Unsupported("bigint or symbol");
    if (f & F.TypeParameter) return this.typeParameter(t);
    // object: any value but a primitive.
    if (f & F.NonPrimitive) return C.and([C.notTE, C.not(C.or([C.str, C.float, C.bool, C.nullTy, C.undefinedTy]))]);
    // An enum's type is a union of its members, and tsc gives it the enum as
    // an alias, so ty has already named it.
    if (t.isUnion()) return C.or(this.unionMembers(t).map((m) => this.ty(m)));
    if (f & (F.Enum | F.EnumLiteral)) throw new Unsupported("enum with computed members");
    if (t.isIntersection()) return C.and(t.types.map((m) => this.ty(m)));
    if (f & F.Object) return this.object(t as ts.ObjectType);
    throw new Unsupported(`type ${this.checker.typeToString(t)}`);
  }

  // A type parameter is a type variable. A bound, T extends B, becomes 'T & B,
  // since every T is a B.
  private typeParameter(t: ts.Type): C.Ty {
    // The type `this` is a type parameter whose symbol is its class or
    // interface.
    if (t.symbol && t.symbol.flags & (ts.SymbolFlags.Class | ts.SymbolFlags.Interface)) {
      if (!this.thisTy) throw new Unsupported("the type this");
      return this.thisTy;
    }
    const v = C.tvar(t.symbol.name);
    const bound = t.getConstraint();
    if (!bound || bound.flags & ts.TypeFlags.Unknown) return v;
    if (this.bounding.has(t)) throw new Unsupported("a type parameter bounded by itself");
    this.bounding.add(t);
    try {
      return C.and([v, this.ty(bound)]);
    } finally {
      this.bounding.delete(t);
    }
  }

  // tsc spells boolean inside a union as true | false; give it back as Bool.
  private unionMembers(t: ts.UnionType): ts.Type[] {
    const lits = t.types.filter((m) => m.flags & ts.TypeFlags.BooleanLiteral);
    if (lits.length < 2) return t.types;
    return [...t.types.filter((m) => !(m.flags & ts.TypeFlags.BooleanLiteral)), this.checker.getBooleanType()];
  }

  private object(t: ts.ObjectType): C.Ty {
    const checker = this.checker;
    const of = t.objectFlags;
    if (checker.isTupleType(t)) return this.tuple(t as ts.TupleTypeReference);
    if (checker.isArrayType(t)) {
      const elem = checker.getTypeArguments(t as ts.TypeReference)[0];
      const name = isReadonlyArray(t) ? "ReadonlyArray" : "Array";
      this.library(name);
      return C.pred(name, [this.ty(elem)]);
    }
    if (isLibraryClass(t)) return this.libraryType(t);
    if (isLibraryProtocol(t)) return this.libraryProtocol(t as ts.TypeReference);
    // The constructor (typeof C) and its instances share a symbol. Only
    // the instance type can define the class predicate and its parameters.
    if (t.symbol?.flags & ts.SymbolFlags.Class && t.getConstructSignatures().length)
      throw new Unsupported("class constructor used as a value");
    if (of & ts.ObjectFlags.Class || t.symbol?.flags & ts.SymbolFlags.Class) return this.classType(t);
    if (of & ts.ObjectFlags.Reference) {
      const ref = t as ts.TypeReference;
      const params = ref.target.typeParameters ?? [];
      if (params.length > 0 && ref.target !== ref) {
        const target = ref.target;
        const args = checker.getTypeArguments(ref).slice(0, params.length).map((a) => this.ty(a));
        return this.named(target.symbol, params.map((p) => p.symbol.name), args, () => this.shape(target));
      }
    }
    if (of & ts.ObjectFlags.Interface && t.symbol) {
      const params = (t as ts.InterfaceType).typeParameters ?? [];
      return this.named(t.symbol, params.map((p) => p.symbol.name), params.map((p) => C.tvar(p.symbol.name)), () => this.shape(t));
    }
    return this.shape(t);
  }

  // An instance of a class in the program (main_named App. C.4): a row with
  // the class's brand, an immutable field holding its token; its own fields,
  // mutable unless readonly; its methods, as immutable fields holding
  // functions; and, for a subclass, its parent's type, so a subclass is below
  // its parent by width subtyping alone.
  private classType(t: ts.ObjectType): C.Ty {
    const sym = t.symbol;
    const decl = sym.declarations?.find(ts.isClassDeclaration);
    if (!decl || !decl.name) throw new Unsupported("class expression");
    const target = (t as ts.TypeReference).target ?? t;
    const params = (target as ts.InterfaceType).typeParameters ?? [];
    const args = params.length ? this.checker.getTypeArguments(t as ts.TypeReference).slice(0, params.length).map((a) => this.ty(a)) : [];
    const name = this.globals.typeName(sym);
    const self = C.pred(name, params.map((p) => C.tvar(p.symbol.name)));
    return this.named(sym, params.map((p) => p.symbol.name), args, () => this.withThis(self, () => this.classShape(decl, target)));
  }

  private classShape(decl: ts.ClassDeclaration, declared: ts.Type): C.Ty {
    const ch = this.checker;
    const name = this.globals.typeName(declared.symbol);
    const fields: C.Field[] = [brand(name)];
    for (const m of classMembers(decl)) {
      if (m.accessor) {
        // A getter or setter: a slot holding a function, as a method is.
        const prop = propertyOf(ch, declared, m.accessor.prop);
        if (!prop) continue;
        const t = this.ty(ch.getTypeOfSymbol(prop));
        const ty: C.Ty = m.accessor.kind === "get" ? { t: "arrow", params: [], ret: t } : { t: "arrow", params: [t], ret: C.undefinedTy };
        fields.push({ key: C.name(m.name), mode: "imm", ty });
        continue;
      }
      const prop = propertyOf(ch, declared, m.name);
      if (!prop) continue;
      fields.push({ key: C.name(m.name), mode: m.method || m.readonly ? "imm" : "mut", ty: this.ty(ch.getTypeOfSymbol(prop)) });
    }
    const own: C.Ty = C.and([C.anon, { t: "row", open: true, fields }]);
    const base = ch.getBaseTypes(declared as ts.InterfaceType)[0];
    return base ? C.and([own, this.ty(base)]) : own;
  }

  // A library type, such as Map<K, V> or Error: opaque, as main_named
  // translates a library class: a row with a brand for the type and each of
  // its ancestors, and one phantom field per type parameter, mutable, so the
  // type is invariant in it. Its operations are primitives (translate.ts).
  private libraryType(t: ts.ObjectType): C.Ty {
    const ch = this.checker;
    const ref = t as ts.TypeReference;
    const target = (ref.target ?? t) as ts.InterfaceType;
    const params = target.typeParameters ?? [];
    const args = params.length ? ch.getTypeArguments(ref).slice(0, params.length).map((a) => this.ty(a)) : [];
    const sym = target.symbol;
    return this.named(sym, params.map((p) => p.symbol.name), args, () => {
      const fields: C.Field[] = this.ancestors(target).map((a) => brand(this.globals.typeName(a.symbol)));
      for (const p of params) fields.push({ key: C.name(`%${p.symbol.name}`), mode: "mut", ty: C.tvar(p.symbol.name) });
      const elem = this.iterationElement(target);
      if (elem) fields.push(...protocolBrand("Iterable", this.ty(elem)));
      // The standard Promise<T> fulfils PromiseLike<T>. Its structural
      // then method is hidden by the opaque library representation.
      if (sym.name === "Promise" && params.length === 1 && standardLibrary(sym))
        fields.push(...protocolBrand("PromiseLike", C.tvar(params[0].symbol.name)));
      return C.and([C.anon, { t: "row", open: true, fields }]);
    });
  }

  // Iterable<T>, ArrayLike<T> and PromiseLike<T>: a library object below the protocol by
  // brand, such as an array, or, for Iterable, any object with the protocol's
  // fields, as main_named's Python Protocol is a row that ignores the tag.
  private libraryProtocol(t: ts.TypeReference): C.Ty {
    const ch = this.checker;
    const target = (t.target ?? t) as ts.InterfaceType;
    const params = target.typeParameters ?? [];
    const args = ch.getTypeArguments(t).slice(0, params.length).map((a) => this.ty(a));
    const name = target.symbol.name;
    return this.named(target.symbol, params.map((p) => p.symbol.name), args, () => {
      // Not tagged "": an array carries the brand too. It is still no TE row.
      const branded: C.Ty = C.and([C.notTE, { t: "row", open: true, fields: protocolBrand(name, C.tvar(params[0].symbol.name)) }]);
      if (name === "ArrayLike") return branded;  // its structure is an index signature
      return C.or([branded, this.shape(target)]);
    });
  }

  // The element type a library class iterates over, read from its
  // [Symbol.iterator]: the value field of what next() yields. Map<K, V> gives
  // [K, V]; a class that is not iterable gives undefined.
  private iterationElement(t: ts.Type): ts.Type | undefined {
    const ch = this.checker;
    const iter = ch.getPropertiesOfType(t).find((p) => ch.symbolToString(p) === "[Symbol.iterator]");
    const iterator = iter && ch.getTypeOfSymbol(iter).getCallSignatures()[0]?.getReturnType();
    const next = iterator && ch.getPropertyOfType(iterator, "next");
    const result = next && ch.getTypeOfSymbol(next).getCallSignatures()[0]?.getReturnType();
    if (!result) return undefined;
    const yields = members(result).find((m) => {
      const done = ch.getPropertyOfType(m, "done");
      return done && !(ch.getTypeOfSymbol(done).flags & ts.TypeFlags.BooleanLiteral && ch.typeToString(ch.getTypeOfSymbol(done)) === "true");
    });
    const value = yields && ch.getPropertyOfType(yields, "value");
    return value && ch.getTypeOfSymbol(value);
  }

  // A library type and the library types it extends.
  private ancestors(t: ts.InterfaceType): ts.InterfaceType[] {
    const out: ts.InterfaceType[] = [t];
    for (const b of this.checker.getBaseTypes(t)) {
      const bt = ((b as ts.TypeReference).target ?? b) as ts.InterfaceType;
      if (bt.symbol && !out.some((o) => o.symbol === bt.symbol)) out.push(...this.ancestors(bt).filter((a) => !out.some((o) => o.symbol === a.symbol)));
    }
    return out;
  }

  // The brand of a class or library type, for a test x instanceof C.
  brandPattern(instance: ts.Type): C.Ty {
    const sym = ((instance as ts.TypeReference).target ?? instance).symbol;
    return { t: "row", open: true, fields: [brand(this.globals.typeName(sym))] };
  }

  // [A, B]: a closed row with positional keys, mutable, or the read-only view
  // of one if readonly (see fieldMode). It carries the token Array: a tuple is
  // an array at run time, which no test can tell from an array of the same
  // length, so the two types must not be disjoint.
  // Their phantom fields (%elem) do not count as keys of a closed row.
  private tuple(t: ts.TupleTypeReference): C.Ty {
    const target = t.target;
    if (target.hasRestElement || target.elementFlags.some((f) => f & ts.ElementFlags.Optional))
      throw new Unsupported("tuple with optional or rest elements");
    const mode: C.Mode = target.readonly ? "ro" : "mut";
    const fields = this.checker.getTypeArguments(t).slice(0, target.fixedLength)
      .map((a, i) => ({ key: { pos: i }, mode, ty: this.ty(a) }));
    return C.and([{ t: "token", tok: "Array" }, { t: "row", open: false, fields }]);
  }

  // An object type's structure: a function type, or an open row.
  private shape(t: ts.Type): C.Ty {
    const checker = this.checker;
    const calls = t.getCallSignatures();
    const props = checker.getPropertiesOfType(t);
    if (calls.length > 0) {
      if (props.length > 0) throw new Unsupported("callable object type");
      if (calls.length > 1) {
        // Disjoint arities need no ordering rule. Reject signatures where
        // omission, rest or a receiver could make that partition ambiguous.
        const fixed = (s: ts.Signature) => !s.thisParameter && !s.typeParameters?.length &&
          s.parameters.every(p => {
            const d = p.valueDeclaration;
            return d && ts.isParameter(d) && !d.dotDotDotToken && !checker.isOptionalParameter(d);
          });
        if (!calls.every(fixed) || new Set(calls.map(s => s.parameters.length)).size !== calls.length
            || t.getConstructSignatures().length || checker.getIndexInfosOfType(t).length)
          throw new Unsupported("overloaded function type");
        return C.and(calls.map(s => this.signature(s, true)));
      }
      return this.signature(calls[0], true);
    }
    if (t.getConstructSignatures().length > 0) throw new Unsupported("class");
    const dict = dictInfo(checker, t);
    if (dict) {
      const name = dict.isReadonly ? "ReadonlyDict" : "Dict";
      this.library(name);
      return C.pred(name, [this.ty(dict.type)]);
    }
    if (checker.getIndexInfosOfType(t).length > 0) throw new Unsupported("an index signature on numbers or alongside fixed fields");
    // {} with no fields at all: TypeScript admits every value but null and
    // undefined, strings and numbers too.
    if (props.length === 0) return C.and([C.notTE, C.not(C.or([C.nullTy, C.undefinedTy]))]);
    // TypeScript object types are structural: a value with more fields still
    // fits, so the row is open. Its tag is "": the program builds objects as
    // rows tagged "", as main_named's records are (Row rule), so the type
    // admits no TE row.
    const fields = props.map((p) => this.field(p));
    // These standard interfaces have no constructor, so libraryType
    // never records the iterator that their mutable counterparts carry.
    // Derive its element from the actual iterator, retaining every member.
    if (t.symbol && (t.symbol.name === "ReadonlySet" || t.symbol.name === "ReadonlyMap") && standardLibrary(t.symbol)) {
      const elem = this.iterationElement(t);
      if (elem) fields.push(...protocolBrand("Iterable", this.ty(elem)));
    }
    return C.and([C.anon, { t: "row", open: true, fields }]);
  }

  // A field. An optional field, f?: T, is f: T | undefined (decision D5):
  // tsc already gives it that type under strict. A method is a field holding
  // a function.
  // Only the standard global registry gives a reproducible identity.
  // A local Symbol() or a computed expression cannot be replayed at a read.
  registeredKey(index: ts.Expression): string | undefined {
    const ch = this.checker;
    if (!ts.isIdentifier(index)) return;
    const d = ch.getSymbolAtLocation(index)?.valueDeclaration;
    if (!d || !ts.isVariableDeclaration(d) || !ts.isVariableDeclarationList(d.parent) ||
        !(d.parent.flags & ts.NodeFlags.Const) || !ts.isVariableStatement(d.parent.parent) ||
        !ts.isSourceFile(d.parent.parent.parent) || d.getSourceFile() !== index.getSourceFile() ||
        d.end > index.pos) return;
    const init = d.initializer;
    if (!init || !ts.isCallExpression(init) || !ts.isPropertyAccessExpression(init.expression)
        || init.expression.name.text !== "for" || init.arguments.length !== 1 || !ts.isStringLiteral(init.arguments[0])) return;
    const recv = init.expression.expression;
    const sym = ch.getSymbolAtLocation(recv);
    if (ts.isIdentifier(recv) && recv.text === "Symbol" && sym && standardLibrary(sym)) return init.arguments[0].text;
  }

  private field(p: ts.Symbol): C.Field {
    const F = ts.SymbolFlags;
    if (p.flags & (F.GetAccessor | F.SetAccessor)) throw new Unsupported("getter or setter");
    // A symbol-keyed field, [Symbol.iterator], is named by its source
    // spelling; tsc's own name for it carries an internal number.
    const decl = p.declarations?.[0];
    if (decl && ts.isPropertySignature(decl) && ts.isComputedPropertyName(decl.name)) {
      const registered = this.registeredKey(decl.name.expression);
      if (registered !== undefined) return { key: { registered }, mode: fieldMode(p), ty: this.ty(this.checker.getTypeOfSymbol(p)) };
    }
    const key = p.name.startsWith("__@") ? `%${this.checker.symbolToString(p)}` : p.name;
    return { key: C.name(key), mode: fieldMode(p), ty: this.ty(this.checker.getTypeOfSymbol(p)) };
  }

  // A function type. An optional parameter's type includes undefined; a rest
  // parameter is an array; type parameters make it a forall.
  // [asType]: the signature of a function type, () => void, rather than of a
  // declared function. There void says the result is ignored, and tsc lets a
  // function returning anything have the type, so its result is any value
  // but a TE row. A declared function's void result is undefined.
  signature(sig: ts.Signature, asType = false): C.Ty {
    // An optional parameter, f?: T or f = v, admits undefined from a caller,
    // which a call that leaves it out passes; tsc's type for the symbol is
    // the one inside the body, without undefined when it has a default.
    const params = sig.parameters.map((p) => {
      const t = this.ty(this.checker.getTypeOfSymbol(p));
      const d = p.valueDeclaration;
      const optional = !!d && ts.isParameter(d) && this.checker.isOptionalParameter(d) && !d.dotDotDotToken;
      return optional ? C.or([t, C.undefinedTy]) : t;
    });
    const retTs = this.checker.getReturnTypeOfSignature(sig);
    const discarded = asType && (retTs.flags & ts.TypeFlags.Void) && !promiseResolver(sig);
    const ret = discarded ? C.notTE : this.ty(retTs);
    const arrow: C.Ty = { t: "arrow", params, ret };
    const tparams = sig.typeParameters?.map((p) => p.symbol.name) ?? [];
    return tparams.length ? { t: "forall", vars: tparams, body: arrow } : arrow;
  }

  // An explicitly void-returning callback can discard any result. But
  // substituting void for a generic field's result T in the core gives
  // undefined. Check the initializer against that precise requirement.
  initializerType(t: ts.Type): C.Ty {
    const type = this.ty(t);
    if (type.t !== "arrow") return type;
    const sig = t.getCallSignatures()[0];
    if (!sig?.declaration || ts.isJSDocSignature(sig.declaration) || !(sig.getReturnType().flags & ts.TypeFlags.Void)) return type;
    const original = this.checker.getSignatureFromDeclaration(sig.declaration);
    return original && original.getReturnType().flags & ts.TypeFlags.TypeParameter
      ? { ...type, ret: C.undefinedTy } : type;
  }

  // Collect candidate type arguments from matching positions. This is
  // elaboration, not a subtyping rule: CoreCheck still checks the TApp,
  // its bounds and the entire instantiated arrow against the parameter.
  callbackArguments(source: ts.Signature, target: ts.Signature): C.Ty[] | undefined {
    const vars = source.typeParameters!.map((p) => p.symbol.name);
    const found = new Map<string, C.Ty>();
    const visit = (s: C.Ty, t: C.Ty): void => {
      if (s.t === "tvar" && vars.includes(s.name)) {
        if (!found.has(s.name)) found.set(s.name, t);
      } else if (s.t === "pred" && t.t === "pred" && s.name === t.name) {
        zip(s.args ?? [], t.args ?? []);
      } else if (s.t === "arrow" && t.t === "arrow") {
        zip(s.params, t.params);
        visit(s.ret, t.ret);
      } else if ((s.t === "and" || s.t === "or") && t.t === s.t) {
        zip(s.args, t.args);
      } else if (s.t === "row" && t.t === "row") {
        for (const field of s.fields) {
          const other = t.fields.find((f) => f.key.name === field.key.name && f.key.pos === field.key.pos && f.key.registered === field.key.registered);
          if (other) visit(field.ty, other.ty);
        }
      }
    };
    const zip = (xs: C.Ty[], ys: C.Ty[]) => {
      if (xs.length === ys.length) xs.forEach((x, i) => visit(x, ys[i]));
    };
    const poly = this.signature(source);
    if (poly.t !== "forall") return undefined;
    visit(poly.body, this.signature(target, true));
    return vars.every((v) => found.has(v)) ? vars.map((v) => found.get(v)!) : undefined;
  }

  // A user-defined type predicate is just a boolean at run time. Recover
  // a union case by testing a required singleton tag on the actual value.
  // Every original arm must decide the test, as CoreCheck also verifies.
  discriminant(declared: ts.Type[], narrowed: ts.Type): C.Ty | undefined {
    const objects = declared.filter((m) => m.flags & ts.TypeFlags.Object);
    if (objects.length < 2 || objects.length !== declared.length) return undefined;
    const kept = members(narrowed);
    if (!kept.length || kept.length >= objects.length || !kept.every((m) => objects.includes(m))) return undefined;
    for (const prop of this.checker.getPropertiesOfType(kept[0])) {
      if (prop.name.startsWith("__@")) continue;
      const tags = objects.map((m) => {
        const f = this.checker.getPropertyOfType(m, prop.name);
        if (!f || f.flags & (ts.SymbolFlags.Optional | ts.SymbolFlags.GetAccessor | ts.SymbolFlags.SetAccessor)) return;
        const t = this.checker.getTypeOfSymbol(f);
        return t.flags & (ts.TypeFlags.StringLiteral | ts.TypeFlags.NumberLiteral | ts.TypeFlags.BooleanLiteral) ? t : undefined;
      });
      if (!tags.every((t): t is ts.Type => !!t)) continue;
      const selected = tags.filter((_, i) => kept.includes(objects[i]));
      if (tags.some((t, i) => !kept.includes(objects[i]) && selected.includes(t))) continue;
      return { t: "row", open: true, fields: [
        { key: C.name(prop.name), mode: "ro", ty: C.or([...new Set(selected)].map((t) => this.ty(t))) },
      ] };
    }
    return undefined;
  }

  private named(sym: ts.Symbol, params: string[], args: C.Ty[], build: () => C.Ty): C.Ty {
    const name = this.globals.typeName(sym);
    const fail = this.failed.get(name);
    if (fail) throw fail;
    if (!this.preds.has(name)) {
      const start = this.order.length;
      this.preds.set(name, null);
      this.order.push(name);
      try {
        this.preds.set(name, { params, ty: build() });
      } catch (e) {
        // A nested predicate may refer back to this unfinished definition.
        // Roll back the whole group so a later use rebuilds it independently.
        for (const nested of this.order.splice(start)) this.preds.delete(nested);
        if (e instanceof Unsupported) this.failed.set(name, e);
        throw e;
      }
    }
    return C.pred(name, args);
  }

  // A library type the primitives mention, declared on first use.
  library(name: string): void {
    if (this.preds.has(name)) return;
    this.preds.set(name, LIBRARY_PREDS[name]);
    this.order.push(name);
  }

  // The part of a type a run-time test can check: the "tag part" a cast uses
  // (main_named Sec. 2.3). Base types, literals, null and undefined are exact;
  // an array is its token; any other object type contributes only "is a row",
  // since its mut fields could change after the test (casts use discriminant
  // types, Sec. 6). A function type or a type variable cannot be tested:
  // undefined.
  tagPart(t: ts.Type): C.Ty | undefined {
    const F = ts.TypeFlags;
    // boolean is itself the union true | false. unionMembers folds it
    // back to boolean, so recognise the base type before descending.
    if (t.flags & F.Boolean) return C.bool;
    if (t.isUnion()) {
      const parts = this.unionMembers(t).map((m) => this.tagPart(m));
      return parts.every((p) => p) ? C.or(parts as C.Ty[]) : undefined;
    }
    if (t.flags & (F.Unknown | F.Any)) return C.top;
    if (t.flags & (F.String | F.Number | F.Boolean | F.StringLiteral | F.NumberLiteral | F.BooleanLiteral
      | F.Null | F.Undefined | F.Void))
      return this.structural(t);
    if (t.flags & F.Object) {
      if (this.checker.isArrayType(t) || this.checker.isTupleType(t)) return { t: "token", tok: "Array" };
      if (dictInfo(this.checker, t)) return C.anon;
      // A class or library instance is told apart by its brand, which no
      // write can change.
      const sym = ((t as ts.TypeReference).target ?? t).symbol;
      if (sym && (sym.flags & ts.SymbolFlags.Class || isLibraryClass(t))) return this.brandPattern(t);
      if (t.getCallSignatures().length > 0) return undefined;
      // {} admits strings and numbers; any other object type is a row tagged
      // "" (shape).
      if (this.checker.getPropertiesOfType(t).length === 0 && this.checker.getIndexInfosOfType(t).length === 0)
        return C.not(C.or([C.nullTy, C.undefinedTy]));
      return C.anon;
    }
    return undefined;
  }
}

// A property is immutable if every declaration of it says readonly, or if tsc
// made it readonly itself, as for as const and Readonly<T>. The second is
// recorded only in an internal flag, CheckFlags.Readonly (8), on the symbol
// tsc creates; this reads it, which ties this function to the pinned 5.9.3.
export function isReadonly(p: ts.Symbol): boolean {
  const checkFlags: number = (p as { links?: { checkFlags?: number } }).links?.checkFlags ?? 0;
  if (checkFlags & 8) return true;
  const decls = p.declarations ?? [];
  return decls.length > 0
    && decls.every((d) => (ts.getCombinedModifierFlags(d as ts.Declaration) & ts.ModifierFlags.Readonly) !== 0);
}

// A class's readonly field: only the class's constructor builds a row with
// its brand (main_named App. C.4), so the field is immutable.
export function isClassReadonly(p: ts.Symbol): boolean {
  const decls = p.declarations ?? [];
  return decls.length > 0 && decls.every((d) =>
    (ts.isPropertyDeclaration(d) || ts.isParameter(d)) && ts.isClassLike(ts.isParameter(d) ? d.parent.parent : d.parent)
    && (ts.getCombinedModifierFlags(d as ts.Declaration) & ts.ModifierFlags.Readonly) !== 0);
}

// The mode of a field in a type. TypeScript's readonly says only that this
// type does not write the field: tsc lets a mutable object flow into a
// readonly type, and an alias may write it. That is main_named's read-only
// view, ro, as for C's const (App. E). A class's readonly field is immutable
// (isClassReadonly).
export function fieldMode(p: ts.Symbol): C.Mode {
  return isClassReadonly(p) ? "imm" : isReadonly(p) ? "ro" : "mut";
}

// A dictionary type, { [k: string]: T } or Record<string, T>: one string
// index signature and no fixed fields. Its value type and whether it is
// readonly; undefined for any other type.
export function dictInfo(ch: ts.TypeChecker, t: ts.Type): ts.IndexInfo | undefined {
  if (!(t.flags & ts.TypeFlags.Object) || t.getCallSignatures().length > 0) return undefined;
  const infos = ch.getIndexInfosOfType(t);
  if (infos.length !== 1 || !(infos[0].keyType.flags & ts.TypeFlags.String)) return undefined;
  return ch.getPropertiesOfType(t).length === 0 ? infos[0] : undefined;
}

// The brand field of class or library type C: is%C, holding tok(C).
export function brand(name: string): C.Field {
  return { key: C.name(`is%${name}`), mode: "imm", ty: { t: "token", tok: name } };
}

// The members of a class that its instances carry: fields, including
// parameter properties, and methods. Static members belong to the class.
// The property of [t] named [name]. tsc keys a #private member by an
// internal name, so it is found by the name it is written with.
export function propertyOf(ch: ts.TypeChecker, t: ts.Type, name: string): ts.Symbol | undefined {
  return name.startsWith("#") ? ch.getPropertiesOfType(t).find((p) => p.name === name) : ch.getPropertyOfType(t, name);
}

// A class's instance members: fields, methods, and for a getter or setter of
// x, the slot get%x or set%x holding it, a method of the instance.
export interface ClassMember { name: string; method: boolean; readonly: boolean; node: ts.Node; accessor?: { kind: "get" | "set"; prop: string } }

export function classMembers(decl: ts.ClassDeclaration): ClassMember[] {
  const out: ClassMember[] = [];
  const isStatic = (n: ts.Node) => !!(ts.getCombinedModifierFlags(n as ts.Declaration) & ts.ModifierFlags.Static);
  const isReadonlyDecl = (n: ts.Node) => !!(ts.getCombinedModifierFlags(n as ts.Declaration) & ts.ModifierFlags.Readonly);
  for (const m of decl.members) {
    if (ts.isConstructorDeclaration(m)) {
      for (const p of m.parameters)
        if (ts.isIdentifier(p.name) && ts.getCombinedModifierFlags(p) & ts.ModifierFlags.ParameterPropertyModifier)
          out.push({ name: p.name.text, method: false, readonly: isReadonlyDecl(p), node: p });
      continue;
    }
    if (isStatic(m)) continue;
    // A #private member is a field or method under its name, #x.
    if (!m.name || !(ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) || ts.isPrivateIdentifier(m.name))) continue;
    if (ts.isPropertyDeclaration(m)) out.push({ name: m.name.text, method: false, readonly: isReadonlyDecl(m), node: m });
    else if (ts.isMethodDeclaration(m)) out.push({ name: m.name.text, method: true, readonly: true, node: m });
    else if ((ts.isGetAccessor(m) || ts.isSetAccessor(m)) && (ts.isIdentifier(m.name) || ts.isPrivateIdentifier(m.name))) {
      const kind = ts.isGetAccessor(m) ? "get" : "set";
      out.push({ name: `${kind}%${m.name.text}`, method: true, readonly: true, node: m, accessor: { kind, prop: m.name.text } });
    } else if (ts.isGetAccessor(m) || ts.isSetAccessor(m)) throw new Unsupported("getter or setter with a computed name", m);
    else if (ts.isIndexSignatureDeclaration(m)) throw new Unsupported("index signature", m);
  }
  return out;
}

// A library class: a library interface merged with a value of the same name,
// as interface Map is with declare var Map: MapConstructor. A library
// interface with no value behind it, such as ErrorOptions, is a plain shape
// and is translated structurally, as main_named does a Python Protocol.
export function isLibraryClass(t: ts.Type): boolean {
  const sym = ((t as ts.TypeReference).target ?? t).symbol;
  return !!sym && isLibSymbol(sym) && !!(sym.flags & ts.SymbolFlags.Interface) && !!(sym.flags & ts.SymbolFlags.Value);
}

// The two callbacks supplied by the native Promise constructor return
// undefined (ECMA-262, CreateResolvingFunctions). The executor itself and
// ordinary user callbacks returning void still have a discarded result.
function promiseResolver(sig: ts.Signature): boolean {
  const fn = sig.declaration;
  if (!fn || !ts.isFunctionTypeNode(fn) || !fn.getSourceFile().hasNoDefaultLib) return false;
  const p = fn.parent;
  if (!ts.isParameter(p) || !ts.isFunctionTypeNode(p.parent)) return false;
  const executor = p.parent.parent;
  return ts.isParameter(executor) && ts.isConstructSignatureDeclaration(executor.parent)
    && ts.isInterfaceDeclaration(executor.parent.parent) && executor.parent.parent.name.text === "PromiseConstructor";
}

function standardLibrary(sym: ts.Symbol): boolean {
  return !!sym.declarations?.length && sym.declarations.every((d) => d.getSourceFile().hasNoDefaultLib);
}

// Library interfaces that library classes are below
// by brand (prims.ts).
export function isLibraryProtocol(t: ts.Type): boolean {
  const sym = ((t as ts.TypeReference).target ?? t).symbol;
  return !!sym && isLibSymbol(sym) && LIBRARY_PROTOCOLS.includes(sym.name)
    && (sym.name !== "PromiseLike" || standardLibrary(sym)) && !!(t as ts.TypeReference).target;
}

// Whether a symbol comes from TypeScript's own library declarations.
export function isLibSymbol(sym: ts.Symbol): boolean {
  const decls = sym.declarations ?? [];
  return decls.length > 0 && decls.every((d) => d.getSourceFile().isDeclarationFile);
}

function isReadonlyArray(t: ts.Type): boolean {
  const target = (t as ts.TypeReference).target;
  return (target?.symbol ?? t.symbol)?.name === "ReadonlyArray";
}

export function members(t: ts.Type): ts.Type[] {
  return t.isUnion() ? t.types : [t];
}
