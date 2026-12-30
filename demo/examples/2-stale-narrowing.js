"use strict";
// --- runtime: what JavaScript lacks for the core ---
const __rt = globalThis.__tshl_runtime ??= {};
const CastError = __rt.CastError ??= class CastError extends Error { constructor(m) { super(m); this.name = "CastError"; } };

function reset(b) {
  b.v = 0;
}

function shout(b) {
  const t1 = b.v;
  if (typeof t1 === "string") {
    reset(b);
    const t3 = b.v;
    if (!(typeof t3 === "string")) throw new CastError("cast to Str failed");
    return t3.toUpperCase();
  } else {
    return "a number";
  }
}

function main_2_stale_narrowing() {
  console.log(shout({ v: "hi" }));
}

main_2_stale_narrowing();
