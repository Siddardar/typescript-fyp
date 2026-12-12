// A program the core refuses. tsc lets a { v: string } be passed where a
// { v: string | number } is expected, so addNumber can write a number into a
// field typed string. In the core, a mutable field's type must match exactly.
function addNumber(b: { v: string | number }): void {
  b.v = 1;
}

const s: { v: string } = { v: "hi" };
addNumber(s);
console.log(s.v.toUpperCase());
