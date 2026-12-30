// A class that extends a library class. Its instances are built by Map's own
// constructor, with the class's fields added (the core's NewWith), so each
// Counter is a real Map and Map's methods work on it.
class Counter extends Map<string, number> {
  hits = 0;

  bump(key: string): void {
    this.hits++;
    this.set(key, (this.get(key) ?? 0) + 1);
  }
}

class NotFound extends Error {
  constructor(public key: string) {
    super("not found: " + key);
  }
}

const c = new Counter();
c.bump("a");
c.bump("b");
c.bump("a");
console.log(c);
console.log(c.size, c.get("a"), c.hits);
console.log(c instanceof Map);

try {
  throw new NotFound("z");
} catch (e) {
  if (e instanceof NotFound) console.log(e.message, e.key, e.stack !== undefined);
}
