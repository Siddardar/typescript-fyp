// The primitive environment: every operation the translation calls but does
// not define. Each signature is TRUSTED, part of the soundness argument's
// trusted base, so keep this list short and exact.

import * as C from "./core";

// A primitive's signature, and for a library member, the member it calls.
// Each backend implements the core's own primitives by name: the JavaScript
// backend's are in lib/jsPrims.ml.
export interface PrimSig { tparams?: string[]; params: C.Ty[]; rest?: C.Ty; ret: C.Ty; host?: C.Host }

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

export const PRIMS: Record<string, PrimSig> = {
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
  "str.lt": sig([S, S], B),
  "str.le": sig([S, S], B),
  "str.gt": sig([S, S], B),
  "str.ge": sig([S, S], B),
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
  // Both sort the array in place and return it. sort's comparator is
  // optional: without one, JavaScript compares the elements as strings.
  "array.sort": poly(["a"], [arr(a), C.or([fn([a, a], F), U])], arr(a)),
  "array.reverse": poly(["a"], [arr(a)], arr(a)),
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
  sort: { prim: "array.sort" },
  reverse: { prim: "array.reverse" },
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

// Comparisons of two strings.
export const STRING_COMPARISONS: Record<string, string> = { "<": "str.lt", "<=": "str.le", ">": "str.gt", ">=": "str.ge" };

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

// A protocol's brand and element are phantom fields, keys starting with %: an
// array has no such property at run time, so no test may read them, and a
// closed row says nothing about them (CoreSub).
export function protocolBrand(name: string, elem: C.Ty): C.Field[] {
  return [
    { key: C.name(`%is.${name}`), mode: "imm", ty: { t: "token", tok: name } },
    { key: C.name(`%${name}.T`), mode: "ro", ty: elem },
  ];
}

// The library interfaces, with no class behind them, that a library class can
// be below by brand: for each, how to find its element type from a class.
export const LIBRARY_PROTOCOLS = ["Iterable", "ArrayLike", "PromiseLike"];

export const LIBRARY_PREDS: Record<string, { params: string[]; ty: C.Ty }> = {
  Array: {
    params: ["a"],
    ty: C.and([{ t: "token", tok: "Array" }, { t: "row", open: true, fields: [{ key: C.name("%elem"), mode: "mut", ty: a }, ...arrayProtocols(a)] }]),
  },
  // A dictionary, as main_named translates Python's dict, with a phantom
  // field for its value type, mut, so Dict is invariant; ReadonlyDict's is a
  // read-only view, so it is covariant. It carries no token of its own: at run
  // time it is a plain object, which no test can tell from a row tagged "".
  Dict: {
    params: ["a"],
    ty: C.and([C.anon, { t: "row", open: true, fields: [{ key: C.name("%elem"), mode: "mut", ty: a }] }]),
  },
  ReadonlyDict: {
    params: ["a"],
    ty: C.and([C.anon, { t: "row", open: true, fields: [{ key: C.name("%elem"), mode: "ro", ty: a }] }]),
  },
  ReadonlyArray: {
    params: ["a"],
    ty: C.and([{ t: "token", tok: "Array" }, { t: "row", open: true, fields: [{ key: C.name("%elem"), mode: "ro", ty: a }, ...arrayProtocols(a)] }]),
  },
};
