// A program both versions run the same way. The tag test narrows s itself,
// so reading s.r and s.side needs no cast.
type Shape = { kind: "circle"; r: number } | { kind: "square"; side: number };

function area(s: Shape): number {
  if (s.kind === "circle") return 3 * s.r * s.r;
  return s.side * s.side;
}

const shapes: Shape[] = [{ kind: "circle", r: 2 }, { kind: "square", side: 3 }];
let total = 0;
for (const s of shapes) total += area(s);
console.log("total area:", total);
