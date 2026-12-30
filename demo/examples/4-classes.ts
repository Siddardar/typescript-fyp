// A class prints as a real JavaScript class. Each instance has its class's
// prototype, and its brand and method slots are hidden, so console.log
// prints it as tsc's output does, and instanceof works in plain JavaScript.
class Point {
  constructor(public x: number, public y: number) {}

  get length(): number {
    return Math.sqrt(this.x * this.x + this.y * this.y);
  }

  scale(k: number): Point {
    return new Point(this.x * k, this.y * k);
  }
}

class Labeled extends Point {
  #hidden = "not shown";
  readonly field1 = 4;
  label: string;

  constructor(x: number, y: number, label: string) {
    super(x, y);
    this.label = label;
  }
}

const p = new Labeled(3, 4, "p");
console.log(p);
console.log(p.length);
console.log(p.scale(2));
console.log(p instanceof Point);
