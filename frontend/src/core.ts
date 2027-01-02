// The core language, as the JSON the OCaml side reads (lib/coreJson.ml).
//
// One object per constructor of lib/core.ml, tagged by a one-letter field:
// "t" for types, "v" for values, "e" for expressions, "p" for patterns, "d"
// for declarations. Keep the two files in step.

export type Ty =
  | { t: "top" }
  | { t: "bot" }
  | { t: "base"; b: "Float" | "Str" | "Bool" }
  | { t: "lit"; str?: string; num?: number; bool?: boolean }
  | { t: "token"; tok: string }
  | { t: "row"; open: boolean; fields: Field[] }
  | { t: "arrow"; params: Ty[]; ret: Ty }
  | { t: "and"; args: Ty[] }
  | { t: "or"; args: Ty[] }
  | { t: "not"; a: Ty }
  | { t: "pred"; name: string; args?: Ty[] }
  | { t: "tvar"; name: string }
  | { t: "forall"; vars: string[]; body: Ty };

export interface Key { registered?: string; name?: string; pos?: number }
export type Mode = "imm" | "mut" | "ro";
export interface Field { key: Key; mode: Mode; ty: Ty }

// tparams makes the function polymorphic: Fig. 2's type abstraction.
// With rest, the last parameter, an array, holds the arguments from its
// position on, as a JavaScript rest parameter does.
export interface Lam { v: "lam"; tparams?: string[]; params: { x: string; ty: Ty }[]; ret: Ty; body: Expr; rest?: boolean }

export type Value =
  | { v: "var"; x: string }
  | { v: "num"; n: number }
  | { v: "str"; s: string }
  | { v: "bool"; b: boolean }
  | { v: "null" }
  | { v: "undefined" }
  | Lam;

export interface Init { key: Key; mode: Mode; ty: Ty; v: Value }

export type Expr =
  | { e: "val"; v: Value }
  | { e: "app"; f: Value; args: Value[]; spread?: boolean }  // spread: the last argument is a rest parameter's array
  | { e: "let"; x: string; rhs: Expr; body: Expr }
  | { e: "letrec"; binds: { x: string; ty: Ty; lam: Lam }[]; body: Expr }
  | { e: "new"; tok: string; fields: Init[] }
  // The object a library constructor primitive builds, with fields added.
  | { e: "newWith"; prim: string; targs?: Ty[]; args: Value[]; fields: Init[] }
  | { e: "read"; v: Value; key: Key }
  | { e: "write"; v: Value; key: Key; rhs: Value }
  | { e: "match"; v: Value; arms: { p: Pattern; body: Expr }[] }
  | { e: "cast"; ty: Ty; v: Value }
  | { e: "poly"; v: Value; binder: string; tys: Ty[] }
  | { e: "tapp"; v: Value; tys: Ty[] }
  | { e: "raise"; v: Value; tracked?: boolean }
  | { e: "leto"; x: string; rhs: Expr; body: Expr };

export type Pattern =
  | { p: "wild" }
  | { p: "var"; x: string }
  | { p: "type"; ty: Ty }
  | { p: "typed"; x: string; ty: Ty }
  | { p: "fields"; tok?: string; fields: { key: Key; p: Pattern }[] };

export interface Src { file: string; line: number }

// The member of the host's standard library a primitive calls. Each backend
// decides how to reach it. A primitive without one is the core's own, such as
// num.add, and each backend implements it by name.
export type Host =
  | { k: "method"; name: string }  // r.m(...args), on the first argument
  | { k: "get"; name: string }  // r.f, on the only argument
  | { k: "call"; path: string[] }  // a global function by its path, as Math.max
  | { k: "value"; path: string[] }  // a global value by its path
  | { k: "new"; name: string };  // new C(...args), of a global class

export type Decl =
  | { d: "pred"; name: string; params?: string[]; ty: Ty }
  | { d: "prim"; name: string; tparams?: string[]; params: Ty[]; rest?: Ty; ret: Ty; host?: Host }
  | { d: "global"; name: string; ty: Ty; src: Src }
  | { d: "fun"; name: string; lam: Lam; src: Src }
  | { d: "skipped"; name: string; ty?: Ty; reason: string; src: Src; original?: Original }
  | Class
  | Module;

// A class of the program. In the core its instances are rows its %new
// function builds; a backend uses this to give them a class of their own.
// hidden: the keys of its instances that are not data, such as method slots,
// which a backend hides from enumeration. getters and setters: the
// properties it reads and writes through functions.
export interface Class {
  d: "class";
  name: string;  // its token's name, as its brand field is%name carries
  parent?: { class: string } | { library: string };
  hidden?: string[];
  getters?: string[];
  setters?: string[];
  src: Src;
  original?: Original;  // a class skipped whole: its own code, as a class expression
}

// A skipped function's source, as JavaScript, as tsc compiles it: a function
// expression. Each name it uses from the rest of the program is written
// __tshl_ref_i, for the i-th of refs. With self, the core passes the function
// its receiver first, as for a method, and the code reads it as this.
export interface Original { js: string; refs: Ref[]; self: boolean }

// What original code reaches outside itself: a core name; a member of a
// module outside the program, such as an npm package, by its path from the
// module's exports; a class's token, the value its brand field holds; or the
// test of a class's brand, as instanceof.
export type Ref = { name: string } | { module: string; path: string[] } | { token: string } | { brand: string };

// A source file: what a backend needs to write it as its own module.
export interface Module {
  d: "module";
  file: string;  // as Src.file gives it
  root: string;  // the directory file and out are relative to
  out: string;  // where tsc would write its JavaScript
  format: "script" | "cjs" | "esm";
  imports: ({ file: string } | { module: string })[];  // in source order
  exports: Export[];
  main?: string;  // the function running its top-level code
}

// An exported name and what it is: a value, the contents of a cell, a class
// by its core name, or an enum's members.
export type Export = { name: string } & (
  | { value: Ref }
  | { cell: string }
  | { class: string }
  | { enum: [string, number | string][] }
);

export interface Program { decls: Decl[] }

// --- shorthands --------------------------------------------------------------

export const top: Ty = { t: "top" };
export const bot: Ty = { t: "bot" };
export const float: Ty = { t: "base", b: "Float" };
export const str: Ty = { t: "base", b: "Str" };
export const bool: Ty = { t: "base", b: "Bool" };
export const nullTy: Ty = { t: "token", tok: "Null" };
export const undefinedTy: Ty = { t: "token", tok: "Undefined" };
export const anyRow: Ty = { t: "row", open: true, fields: [] };
export const tvar = (name: string): Ty => ({ t: "tvar", name });
export const pred = (name: string, args: Ty[] = []): Ty => (args.length ? { t: "pred", name, args } : { t: "pred", name });
export const not = (a: Ty): Ty => ({ t: "not", a });

// The row of an untracked exception, UE(v): token UE, payload at position 0.
export const ueToken = "UE";
export const ueKey: Key = { pos: 0 };
// A tracked exception, TE(v), for a return, break, or continue leaving a try.
export const teToken = "TE";
// Everything but a tracked exception: main_named's translation of Python's
// Any (App. C.6), used here for any and unknown.
export const notTE: Ty = { t: "not", a: { t: "token", tok: "TE" } };
// The shared token "" of anonymous rows: objects, tuples, and class instances.
export const anon: Ty = { t: "token", tok: "" };
// A cell, {mut contents: T}: a reassigned local a closure captures, or a global.
export const contents = "contents";

export const v = (x: string): Value => ({ v: "var", x });
export const undef: Value = { v: "undefined" };
export const val = (value: Value): Expr => ({ e: "val", v: value });
export const app = (f: Value, args: Value[]): Expr => ({ e: "app", f, args });
export const name = (n: string): Key => ({ name: n });

// A union, flattened, with duplicates removed. One member is itself; none is Bot.
export function or(ts: Ty[]): Ty {
  const flat: Ty[] = [];
  const seen = new Set<string>();
  for (const t of ts) {
    for (const u of t.t === "or" ? t.args : [t]) {
      const k = JSON.stringify(u);
      if (!seen.has(k)) { seen.add(k); flat.push(u); }
    }
  }
  if (flat.length === 0) return bot;
  if (flat.length === 1) return flat[0];
  return { t: "or", args: flat };
}

export function and(ts: Ty[]): Ty {
  if (ts.length === 0) return top;
  if (ts.length === 1) return ts[0];
  return { t: "and", args: ts };
}
