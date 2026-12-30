"use strict";
// --- runtime: what JavaScript lacks for the core ---
const __rt = globalThis.__tshl_runtime ??= {};
const CastError = __rt.CastError ??= class CastError extends Error { constructor(m) { super(m); this.name = "CastError"; } };
const __TAG = "%tag";

function area(s) {
  if ((typeof s === "object" && s !== null) && ("kind" in s && s.kind === "circle")) {
    return 3 * s.r * s.r;
  } else {
    return s.side * s.side;
  }
}

function main_1_shapes() {
  const shapes = [{ kind: "circle", r: 2 }, { kind: "square", side: 3 }];
  let total = 0;
  let i8 = 0;
  while (i8 < shapes.length) {
    const t13 = shapes[i8];
    if (!((typeof t13 === "object" && t13 !== null) && !Array.isArray(t13) && !(__TAG in t13))) throw new CastError("cast to \"\" failed");
    const s = t13;
    total = total + area(s);
    i8 = i8 + 1;
  }
  console.log("total area:", total);
}

main_1_shapes();
