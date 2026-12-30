"use strict";
// --- runtime: what JavaScript lacks for the core ---
const __rt = globalThis.__tshl_runtime ??= {};
const CastError = __rt.CastError ??= class CastError extends Error { constructor(m) { super(m); this.name = "CastError"; } };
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
const __inst = __rt.__inst ??= function __inst(cls, fields, hidden) {
  return __extend(Object.create(cls.prototype), fields, hidden);
};
// A token's value, the row with only that token: one object per token, as
// the brand fields hold, so a brand test compares identities.
const __tok = __rt.__tok ??= ((tokens) => (name) => {
  if (!tokens.has(name)) tokens.set(name, Object.freeze(__row(name, [])));
  return tokens.get(name);
})(new Map());

class Point {
  get length() { return this["get%length"](); }
}

function Point_get_length(self) {
  return Math.sqrt(self.x * self.x + self.y * self.y);
}

function Point_scale(self, k) {
  return Point_new(self.x * k, self.y * k);
}

function Point_fields(x, y) {
  return { x: x, y: y };
}

function Point_new(x_1, y_1) {
  const t1 = Point_fields(x_1, y_1);
  const self2 = { contents: undefined };
  const t12 = __inst(Point, { x: t1.x, y: t1.y }, { "is%Point": __tok("Point"), "get%length": () => {
        const t6 = self2.contents;
        if (!(!(t6 === undefined))) throw new CastError("cast to !undefined failed");
        return Point_get_length(t6);
      }, scale: (k) => {
        const t9 = self2.contents;
        if (!(!(t9 === undefined))) throw new CastError("cast to !undefined failed");
        return Point_scale(t9, k);
  } });
  self2.contents = t12;
  return t12;
}

class Labeled extends Point {}

function Labeled_fields(x, y, label) {
  const t1 = Point_fields(x, y);
  const t2 = t1.x;
  const t3 = t1.y;
  const _hidden = "not shown";
  return { "#hidden": _hidden, label: label, x: t2, y: t3 };
}

function Labeled_new(x_1, y_1, label_3) {
  const t4 = Labeled_fields(x_1, y_1, label_3);
  const self5 = { contents: undefined };
  const t6 = __tok("Labeled");
  const t7 = __tok("Point");
  const t8 = t4["#hidden"];
  const t9 = t4.label;
  const t10 = t4.x;
  const t11 = t4.y;
  const m14 = () => {
    const t12 = self5.contents;
    if (!(!(t12 === undefined))) throw new CastError("cast to !undefined failed");
    return Point_get_length(t12);
  };
  const m17 = (k) => {
    const t15 = self5.contents;
    if (!(!(t15 === undefined))) throw new CastError("cast to !undefined failed");
    return Point_scale(t15, k);
  };
  const t18 = __inst(Labeled, { x: t10, y: t11, label: t9 }, { "is%Labeled": t6, "is%Point": t7, "#hidden": t8, "get%length": m14, scale: m17 });
  self5.contents = t18;
  return t18;
}

function main_4_classes() {
  const p = Labeled_new(3, 4, "p");
  console.log(p);
  console.log(p.length);
  console.log(p.scale(2));
  let t9;
  if ((typeof p === "object" && p !== null) && (p["is%Point"] === __tok("Point") || (typeof globalThis["Point"] === "function" && p instanceof globalThis["Point"]))) {
    t9 = true;
  } else {
    t9 = false;
  }
  console.log(t9);
}

main_4_classes();
