"use strict";
// --- runtime: what JavaScript lacks for the core ---
const __rt = globalThis.__tshl_runtime ??= {};
const CastError = __rt.CastError ??= class CastError extends Error { constructor(m) { super(m); this.name = "CastError"; } };
const __TE = __rt.__TE ??= class __TE { constructor(v) { this.v = v; } };
const __TAG = "%tag";
// A row: its fields, with the token and the brand fields hidden from
// enumeration, so printing shows what the original object shows.
const __row = __rt.__row ??= function __row(tag, fields) {
  const o = {};
  if (tag !== "") Object.defineProperty(o, __TAG, { value: tag, enumerable: false });
  for (const [k, v] of fields) {
    if (typeof k === "string" && k.startsWith("is%")) Object.defineProperty(o, k, { value: v, enumerable: false });
    else o[k] = v;
  }
  return o;
};
// An instance of a class of the program, o: its fields, then its brands
// and method slots, hidden from enumeration, as JavaScript keeps methods on
// the class and off its instances.
const __extend = __rt.__extend ??= function __extend(o, fields, hidden) {
  Object.assign(o, fields);
  for (const k in hidden) Object.defineProperty(o, k, { value: hidden[k], writable: true, configurable: true });
  return o;
};
// A token's value, the row with only that token: one object per token, as
// the brand fields hold, so a brand test compares identities.
const __tok = __rt.__tok ??= ((tokens) => (name) => {
  if (!tokens.has(name)) tokens.set(name, Object.freeze(__row(name, [])));
  return tokens.get(name);
})(new Map());

class Counter extends Map {}

function Counter_bump(self, key) {
  self.hits = self.hits + 1;
  const t4 = self.get(key);
  let t5;
  if (t4 === null || t4 === undefined) {
    t5 = 0;
  } else {
    t5 = t4;
  }
  self.set(key, t5 + 1);
}

function Counter_fields(entries) {
  const hits = 0;
  return { hits: hits, "super%0": entries };
}

function Counter_new(entries_1) {
  const t1 = Counter_fields(entries_1);
  const t2 = t1["super%0"];
  const self3 = { contents: undefined };
  const t9 = __extend(Reflect.construct(Map, [t2], Counter), { hits: t1.hits }, { "is%Counter": __tok("Counter"), bump: (key) => {
        const t6 = self3.contents;
        if (!(!(t6 === undefined))) throw new CastError("cast to !undefined failed");
        return Counter_bump(t6, key);
  } });
  self3.contents = t9;
  return t9;
}

class NotFound extends Error {}

function NotFound_fields(key) {
  return { key: key, "super%0": "not found: " + key, "super%1": undefined };
}

function NotFound_new(key_1) {
  const t2 = NotFound_fields(key_1);
  const t3 = t2["super%0"];
  const t4 = t2["super%1"];
  const self5 = { contents: undefined };
  const t6 = __tok("NotFound");
  const t7 = t2.key;
  const t8 = __extend(Reflect.construct(Error, [t3, t4], NotFound), { key: t7 }, { "is%NotFound": t6 });
  self5.contents = t8;
  return t8;
}

function main_5_library_base() {
  const c = Counter_new(undefined);
  c.bump("a");
  c.bump("b");
  c.bump("a");
  console.log(c);
  console.log(c.size, c.get("a"), c.hits);
  let t15;
  if ((typeof c === "object" && c !== null) && (c["is%Map"] === __tok("Map") || (typeof globalThis["Map"] === "function" && c instanceof globalThis["Map"]))) {
    t15 = true;
  } else {
    t15 = false;
  }
  console.log(t15);
  let o18;
  try {
    throw NotFound_new("z");
  } catch (__e) {
    o18 = __e instanceof __TE ? __row("TE", [[0, __e.v]]) : __row("UE", [[0, __e]]);
  }
  if (((typeof o18 === "object" && o18 !== null) && (o18[__TAG] === "UE" || (typeof globalThis["UE"] === "function" && o18 instanceof globalThis["UE"]))) && 0 in o18 && true) {
    const e = o18[0];
    if ((typeof e === "object" && e !== null) && (e["is%NotFound"] === __tok("NotFound") || (typeof globalThis["NotFound"] === "function" && e instanceof globalThis["NotFound"]))) {
      console.log(e.message, e.key, e.stack !== undefined);
      return undefined;
    } else {
      return undefined;
    }
  } else {
    return undefined;
  }
}

main_5_library_base();
