// The bug the project targets. tsc keeps the narrowing of b.v across the call
// to reset, which changes b.v. The translation casts b.v where it is read
// again, so the program stops at that read instead of failing later.
type Box = { v: string | number };

function reset(b: Box): void {
  b.v = 0;
}

function shout(b: Box): string {
  if (typeof b.v === "string") {
    reset(b);
    return b.v.toUpperCase();
  }
  return "a number";
}

console.log(shout({ v: "hi" }));
