// The primitive environment: every operation the translation calls but does
// not define. Each signature is TRUSTED, part of the soundness argument's
// trusted base, so keep this list short and exact.

import * as C from "./core";

// A primitive's signature, and its JavaScript implementation, which the
// printer (lib/coreJs.ml) emits as it is. Both are trusted.
export interface PrimSig { tparams?: string[]; params: C.Ty[]; rest?: C.Ty; ret: C.Ty; js?: string }

const F = C.float, S = C.str, B = C.bool, T = C.top, U = C.undefinedTy;
const a = C.tvar("a"), b = C.tvar("b");
const arr = (t: C.Ty) => C.pred("Array", [t]);
const dict = (t: C.Ty) => C.pred("Dict", [t]);
const rdict = (t: C.Ty) => C.pred("ReadonlyDict", [t]);
const ro = (t: C.Ty) => C.pred("ReadonlyArray", [t]);
const fn = (params: C.Ty[], ret: C.Ty): C.Ty => ({ t: "arrow", params, ret });
const sig = (params: C.Ty[], ret: C.Ty): PrimSig => ({ params, ret });
const poly = (tparams: string[], params: C.Ty[], ret: C.Ty, rest?: C.Ty): PrimSig =>
  rest ? { tparams, params, rest, ret } : { tparams, params, ret };

const PRIMS_RAW: Record<string, PrimSig> = {
  "console.log": { params: [], rest: T, ret: U },
  "num.add": sig([F, F], F),
  "num.sub": sig([F, F], F),
  "num.mul": sig([F, F], F),
  "num.div": sig([F, F], F),
  "num.mod": sig([F, F], F),
  "num.neg": sig([F], F),
  "num.lt": sig([F, F], B),
  "num.le": sig([F, F], B),
  "num.gt": sig([F, F], B),
  "num.ge": sig([F, F], B),
  "str.concat": sig([S, S], S),
  "prim.eq": sig([T, T], B),
  "prim.neq": sig([T, T], B),
  "bool.not": sig([B], B),
  "prim.typeof": sig([T], S),
  // JavaScript's ToBoolean, for a truthiness test on a value that may be a
  // number: NaN is falsy, and no literal type names it.
  "prim.truthy": sig([T], B),
  "str.length": sig([S], F),
  "str.toUpperCase": sig([S], S),
  "str.toLowerCase": sig([S], S),
  "str.trim": sig([S], S),
  "num.toFixed": sig([F, F], S),
  "String": sig([T], S),
  "Number": sig([T], F),
  // Arrays. A read returns undefined past the end, so get, pop, and find say
  // so; tsc's types omit it, and the translation casts where a use needs the
  // element type. Read-only operations take ReadonlyArray, which every Array
  // is below (mut <: ro).
  "array.of": poly(["a"], [], arr(a), a),
  "array.get": poly(["a"], [ro(a), F], C.or([a, U])),
  "array.set": poly(["a"], [arr(a), F, a], U),
  "array.length": poly(["a"], [ro(a)], F),
  "array.push": poly(["a"], [arr(a)], F, a),
  "array.pop": poly(["a"], [arr(a)], C.or([a, U])),
  "array.indexOf": poly(["a"], [ro(a), a], F),
  "array.includes": poly(["a"], [ro(a), a], B),
  "array.join": poly(["a"], [ro(a), C.or([S, U])], S),
  "array.slice": poly(["a"], [ro(a), C.or([F, U]), C.or([F, U])], arr(a)),
  ...callbackPrims(),
  // Dictionaries: objects with an index signature, { [k: string]: T }. A
  // missing key reads as undefined, so get says so; set may add a key.
  "dict.empty": poly(["a"], [], dict(a)),
  "dict.get": poly(["a"], [rdict(a), S], C.or([a, U])),
  "dict.set": poly(["a"], [dict(a), S, a], U),
};

// The array operations that call a function the program passes. JavaScript
// calls it with the element, its index, and the array; the program's
// function may take any prefix of those. The core's arrows have a fixed
// number of parameters, so each operation has one primitive per prefix
// length: array.map takes (a) -> b, array.map/2 (a, Float) -> b, array.map/3
// (a, Float, Array[a]) -> b, and array.map/0 () -> b. The three-argument form
// is only for Array, whose callback receives the array itself as mutable.
function callbackPrims(): Record<string, PrimSig> {
  const ops: [string, string[], (cb: C.Ty) => C.Ty[], (ret: C.Ty) => C.Ty, C.Ty][] = [
    ["map", ["a", "b"], (cb) => [cb], () => arr(b), b],
    // A predicate's result is tested for truthiness, so it may be any value,
    // as TypeScript's (value: T) => unknown says.
    ["filter", ["a"], (cb) => [cb], () => arr(a), C.notTE],
    ["forEach", ["a"], (cb) => [cb], () => U, T],
    ["some", ["a"], (cb) => [cb], () => B, C.notTE],
    ["every", ["a"], (cb) => [cb], () => B, C.notTE],
    ["find", ["a"], (cb) => [cb], () => C.or([a, U]), C.notTE],
    ["findIndex", ["a"], (cb) => [cb], () => F, C.notTE],
  ];
  const out: Record<string, PrimSig> = {};
  for (const [m, tparams, rest, result, cbRet] of ops) {
    const shapes: [string, C.Ty, C.Ty[]][] = [
      ["", ro(a), [a]],
      ["/0", ro(a), []],
      ["/2", ro(a), [a, F]],
      ["/3", arr(a), [a, F, arr(a)]],
    ];
    for (const [suffix, recv, cbParams] of shapes)
      out[`array.${m}${suffix}`] = poly(tparams, [recv, ...rest(fn(cbParams, cbRet))], result(cbRet));
  }
  return out;
}

// How each primitive runs. A callback primitive of any arity runs the same
// way: JavaScript passes the element, index, and array, and a function that
// takes fewer ignores the rest.
const JS: Record<string, string> = {
  "console.log": "(...a) => console.log(...a)",
  "num.add": "(a, b) => a + b",
  "num.sub": "(a, b) => a - b",
  "num.mul": "(a, b) => a * b",
  "num.div": "(a, b) => a / b",
  "num.mod": "(a, b) => a % b",
  "num.neg": "(a) => -a",
  "num.lt": "(a, b) => a < b",
  "num.le": "(a, b) => a <= b",
  "num.gt": "(a, b) => a > b",
  "num.ge": "(a, b) => a >= b",
  "str.concat": "(a, b) => a + b",
  "prim.eq": "(a, b) => a === b",
  "prim.neq": "(a, b) => a !== b",
  "bool.not": "(a) => !a",
  "prim.typeof": "(a) => typeof a",
  "prim.truthy": "(a) => !!a",
  "str.length": "(s) => s.length",
  "str.toUpperCase": "(s) => s.toUpperCase()",
  "str.toLowerCase": "(s) => s.toLowerCase()",
  "str.trim": "(s) => s.trim()",
  "num.toFixed": "(n, d) => n.toFixed(d)",
  "String": "(v) => String(v)",
  "Number": "(v) => Number(v)",
  "array.of": "(...xs) => xs",
  "array.get": "(a, i) => a[i]",
  "array.set": "(a, i, v) => { a[i] = v; }",
  "array.length": "(a) => a.length",
  "array.push": "(a, ...xs) => a.push(...xs)",
  "array.pop": "(a) => a.pop()",
  "array.indexOf": "(a, x) => a.indexOf(x)",
  "array.includes": "(a, x) => a.includes(x)",
  "array.join": "(a, s) => a.join(s)",
  "array.slice": "(a, s, e) => a.slice(s, e)",
  "dict.empty": "() => ({})",
  "dict.get": "(d, k) => d[k]",
  "dict.set": "(d, k, v) => { d[k] = v; }",
};
for (const m of ["map", "filter", "forEach", "some", "every", "find", "findIndex"])
  for (const suffix of ["", "/0", "/2", "/3"]) JS[`array.${m}${suffix}`] = `(a, f) => a.${m}(f)`;

export const PRIMS: Record<string, PrimSig> = Object.fromEntries(
  Object.entries(PRIMS_RAW).map(([name, sig]) => [name, { ...sig, js: JS[name] }]),
);

// Methods called on a primitive receiver, by the receiver's type.
export const STRING_METHODS: Record<string, string> = {
  toUpperCase: "str.toUpperCase",
  toLowerCase: "str.toLowerCase",
  trim: "str.trim",
};
export const NUMBER_METHODS: Record<string, string> = { toFixed: "num.toFixed" };

// Array methods. [callback] marks those that run a function the program
// passes, which may write anything; [result] says how to find the second type
// argument (map's element type), when there is one.
export const ARRAY_METHODS: Record<string, { prim: string; callback?: boolean; mapsTo?: boolean }> = {
  push: { prim: "array.push" },
  pop: { prim: "array.pop" },
  indexOf: { prim: "array.indexOf" },
  includes: { prim: "array.includes" },
  join: { prim: "array.join" },
  slice: { prim: "array.slice" },
  map: { prim: "array.map", callback: true, mapsTo: true },
  filter: { prim: "array.filter", callback: true },
  forEach: { prim: "array.forEach", callback: true },
  some: { prim: "array.some", callback: true },
  every: { prim: "array.every", callback: true },
  find: { prim: "array.find", callback: true },
  findIndex: { prim: "array.findIndex", callback: true },
};

// Global functions.
export const GLOBAL_FUNCTIONS: Record<string, string> = { String: "String", Number: "Number" };

// Binary operators on numbers.
export const NUMBER_OPS: Record<string, string> = {
  "+": "num.add", "-": "num.sub", "*": "num.mul", "/": "num.div", "%": "num.mod",
  "<": "num.lt", "<=": "num.le", ">": "num.gt", ">=": "num.ge",
};

// The library types the primitives mention. An Array is a row with the
// token Array and one phantom field for its element type: mut, so Array is
// invariant, as a mutable container must be. ReadonlyArray's field is a
// read-only view, so it is covariant (as main_named does for a Python library
// class). Both carry the brands of the library protocols an array is below,
// Iterable and ArrayLike, each with a read-only, so covariant, phantom field:
// "list[int] is below Iterable[int], as in mypy, but not below list[float]".
const arrayProtocols = (elem: C.Ty): C.Field[] => [
  ...protocolBrand("Iterable", elem),
  ...protocolBrand("ArrayLike", elem),
];

export function protocolBrand(name: string, elem: C.Ty): C.Field[] {
  return [
    { key: C.name(`is%${name}`), mode: "imm", ty: { t: "token", tok: name } },
    { key: C.name(`%${name}.T`), mode: "ro", ty: elem },
  ];
}

// The library interfaces, with no class behind them, that a library class can
// be below by brand: for each, how to find its element type from a class.
export const LIBRARY_PROTOCOLS = ["Iterable", "ArrayLike"];

export const LIBRARY_PREDS: Record<string, { params: string[]; ty: C.Ty }> = {
  Array: {
    params: ["a"],
    ty: C.and([{ t: "token", tok: "Array" }, { t: "row", open: true, fields: [{ key: C.name("%elem"), mode: "mut", ty: a }, ...arrayProtocols(a)] }]),
  },
  // A dictionary, as main_named translates Python's dict: an opaque library
  // type, with a phantom field for its value type, mut, so Dict is
  // invariant; ReadonlyDict's is a read-only view, so it is covariant.
  Dict: {
    params: ["a"],
    ty: C.and([{ t: "token", tok: "Dict" }, { t: "row", open: true, fields: [{ key: C.name("%elem"), mode: "mut", ty: a }] }]),
  },
  ReadonlyDict: {
    params: ["a"],
    ty: C.and([{ t: "token", tok: "Dict" }, { t: "row", open: true, fields: [{ key: C.name("%elem"), mode: "ro", ty: a }] }]),
  },
  ReadonlyArray: {
    params: ["a"],
    ty: C.and([{ t: "token", tok: "Array" }, { t: "row", open: true, fields: [{ key: C.name("%elem"), mode: "ro", ty: a }, ...arrayProtocols(a)] }]),
  },
};
