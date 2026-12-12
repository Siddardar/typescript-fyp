"use strict";
// --- runtime: what JavaScript lacks for the core ---
class CastError extends Error { constructor(m) { super(m); this.name = "CastError"; } }
class __TE { constructor(v) { this.v = v; } }
const __TAG = "%tag";
const __tokens = new Map();
// A token's value, the row with only that token: one object per token, as
// the brand fields hold, so a brand test compares identities.
function __tok(name) {
  if (!__tokens.has(name)) __tokens.set(name, Object.freeze(__row(name, [])));
  return __tokens.get(name);
}
// A row: its fields, with the token and the brand fields hidden from
// enumeration, so printing shows what the original object shows.
function __row(tag, fields) {
  const o = {};
  if (tag !== "") Object.defineProperty(o, __TAG, { value: tag, enumerable: false });
  for (const [k, v] of fields) {
    if (typeof k === "string" && k.startsWith("is%")) Object.defineProperty(o, k, { value: v, enumerable: false });
    else o[k] = v;
  }
  return o;
}
// The number of a row's user keys: an array's elements, or an object's own
// properties, brands included, but not its tag.
function __keys(v) {
  if (Array.isArray(v)) return v.length;
  return Object.getOwnPropertyNames(v).filter((k) => k !== __TAG).length;
}
function __skipped(name) {
  return () => { throw new Error("called " + name + ", which the translation skipped"); };
}
const v_array$dget = (a, i) => a[i];
const v_array$dlength = (a) => a.length;
const v_array$dof = (...xs) => xs;
const v_console$dlog = (...a) => console.log(...a);
const v_num$dadd = (a, b) => a + b;
const v_num$dlt = (a, b) => a < b;
const v_num$dmul = (a, b) => a * b;
const v_area = ((v_s) => {
if (((typeof v_s === "object" && v_s !== null) && ("kind" in v_s && v_s["kind"] === "circle"))) {
let v_$pt1;
v_$pt1 = v_s["r"];
let v_$pt2;
v_$pt2 = v_num$dmul(3, v_$pt1);
let v_$pt3;
v_$pt3 = v_s["r"];
let v_$pt4;
v_$pt4 = v_num$dmul(v_$pt2, v_$pt3);
return v_$pt4;
} else if (true) {
let v_$pt5;
v_$pt5 = v_s["side"];
let v_$pt6;
v_$pt6 = v_s["side"];
let v_$pt7;
v_$pt7 = v_num$dmul(v_$pt5, v_$pt6);
return v_$pt7;
} else {
throw new Error("no arm matched");
}
});
const v_main$p1_shapes = (() => {
let v_$pt1;
v_$pt1 = __row("", [["kind", "circle"], ["r", 2]]);
let v_$pt2;
v_$pt2 = __row("", [["kind", "square"], ["side", 3]]);
let v_$pt3;
v_$pt3 = v_array$dof;
let v_$pt4;
v_$pt4 = v_$pt3(v_$pt1, v_$pt2);
let v_shapes;
v_shapes = v_$pt4;
let v_total;
v_total = 0;
let v_$pafter5;
v_$pafter5 = ((v_total$p1) => {
let v_$pt6;
v_$pt6 = v_console$dlog("total area:", v_total$p1);
return undefined;
});
const v_$ploop7 = ((v_$pi8, v_total$p2) => {
let v_$pt9;
v_$pt9 = v_array$dlength;
let v_$pt10;
v_$pt10 = v_$pt9(v_shapes);
let v_$pt11;
v_$pt11 = v_num$dlt(v_$pi8, v_$pt10);
if (v_$pt11 === true) {
let v_$pt12;
v_$pt12 = v_array$dget;
let v_$pt13;
v_$pt13 = v_$pt12(v_shapes, v_$pi8);
let v_$pt14;
if (!(((typeof v_$pt13 === "object" && v_$pt13 !== null) && !Array.isArray(v_$pt13) && !(__TAG in v_$pt13)))) throw new CastError("cast to \"\" failed");
v_$pt14 = v_$pt13;
let v_s;
v_s = v_$pt14;
let v_$pt15;
v_$pt15 = v_area(v_s);
let v_$pt16;
v_$pt16 = v_num$dadd(v_total$p2, v_$pt15);
let v_total$p3;
v_total$p3 = v_$pt16;
let v_$pt17;
v_$pt17 = v_num$dadd(v_$pi8, 1);
return v_$ploop7(v_$pt17, v_total$p3);
} else if (true) {
return v_$pafter5(v_total$p2);
} else {
throw new Error("no arm matched");
}
});
return v_$ploop7(0, v_total);
});
v_main$p1_shapes();
