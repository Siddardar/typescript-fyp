// Run after dune build and npm run build in frontend. Fixtures live in a
// temporary project so the CLI exercises real module resolution and emit.
const assert = require("node:assert/strict");
const { spawnSync } = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const root = path.resolve(__dirname, "..");
const bin = path.join(root, "_build/default/bin/main.exe");
const front = path.join(root, "frontend/dist/main.js");
const ts = require("../frontend/node_modules/typescript");
const dir = fs.mkdtempSync(path.join(os.tmpdir(), "tshl-"));

function run(command, args, input, status = 0) {
  const r = spawnSync(command, args, { input, cwd: dir, encoding: "utf8", timeout: 30000 });
  assert.equal(r.status, status, [command, ...args, r.error, r.stderr, r.stdout].join("\n"));
  return r;
}
function translate(name, source) {
  const file = path.join(dir, name);
  fs.writeFileSync(file, source);
  const json = run(process.execPath, [front, file]).stdout;
  run(bin, ["core", "-"], json);
  return json;
}
function checked(source) {
  const json = translate("test.ts", source);
  assert.deepEqual(JSON.parse(json).decls.filter(d => d.d === "skipped"), []);
  run(bin, ["typecheck", "-"], json);
  const orig = ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ES2022 } }).outputText;
  const generated = run(bin, ["js", "-"], json).stdout;
  const output = js => run(process.execPath, ["-"], js).stdout;
  assert.equal(output(generated), output(orig));
  return JSON.parse(json).decls;
}
try {
  const decls = checked(`
    function id(): <A>(x: A) => A { return x => x }
    function nested(): <A>() => (x: A) => A { return () => x => x }
    function expr(): <A>(x: A) => A { return function (x) { return x } }
    console.log(id()(42), nested()<string>()("a"), expr()(true))
  `);
  assert.ok(decls.some(d => d.name === "id" && d.d === "fun"));

  const logical = checked(`
    function size(o: { tabSize?: number }): number { return 12 / (o.tabSize || 4) }
    class Box {
      reads = 0
      get n(): number | undefined { this.reads++; return this.reads === 1 ? 3 : undefined }
    }
    function fallback(): number { console.log("fallback"); return 4 }
    function use(b: Box): void { console.log(b.n || fallback(), b.reads, b.n ?? fallback(), b.reads) }
    use(new Box())
    console.log(size({ tabSize: 3 }), size({ tabSize: 0 }), size({ tabSize: 0 / 0 }))
  `);
  const size = logical.find(d => d.d === "fun" && d.name === "size");
  let reads = 0;
  JSON.stringify(size.lam.body, (_, node) => {
    if (node?.e === "read" && node.key.name === "tabSize") reads++;
    return node;
  });
  assert.equal(reads, 1);

  // Generic callbacks need explicit instantiation, including when a
  // parameter appears only in a nested return type.
  const callbacks = checked(`
    type Pair<A, B> = { readonly first: A, readonly second: B }
    function id<A>(a: A): A { return a }
    const pick = <A, B>(p: Pair<A, B>): B => p.second
    function run<A, B>(a: A, f: (a: A) => B): B { return f(a) }
    function apply<A>(p: Pair<number, A>): A { return run(p, pick) }
    function useId(n: number): number { return run(n, id) }
    console.log(useId(3), apply({first: 3, second: "ok"}))
  `);
  assert.ok(JSON.stringify(callbacks.find(d => d.name === "useId")).includes('"e":"tapp"'));

  checked(`
    type Row<A> = { readonly value: A }
    const a = (n: number): (() => Row<number>) => () => ({value: n})
    const b = (s: string): (() => Row<string>) => () => { const value = s; return {value} }
    type Binary<A> = { readonly combine: (a: A, b: A) => A }
    const unit: Binary<void> = { combine: () => undefined }
    const ignored: { readonly f: () => void } = { f: () => 42 }
    console.log(a(1)().value, b("ok")().value)
  `);

  const tags = checked(`
    type Choice<T> = { readonly kind: "some", readonly value: T } | { readonly kind: "none" }
    function present<T>(x: Choice<T>): x is { readonly kind: "some", readonly value: T } {
      return x.kind === "some"
    }
    function read<T>(x: Choice<T>, otherwise: T): T { return present(x) ? x.value : otherwise }
    console.log(read<number>({kind:"some", value:7}, 1), read<number>({kind:"none"}, 2))
  `);
  const readBody = JSON.stringify(tags.find(d => d.name === "read").lam.body);
  assert.ok(readBody.includes('"e":"cast"') && readBody.includes('"name":"kind"'));

  // A lying type predicate must not become a static proof.
  function castFailure(source) {
    const json = translate("bad.ts", source);
    assert.ok(!JSON.parse(json).decls.some(d => d.d === "skipped"));
    const js = run(bin, ["js", "-"], json).stdout;
    assert.match(run(process.execPath, ["-"], js, 1).stderr, /CastError: cast to/);
  }
  castFailure(`
    type Choice<T> = { kind: "ok", value: T } | { kind: "missing" }
    function lies<T>(x: Choice<T>): x is { kind: "ok", value: T } { return true }
    function unsafe<T>(x: Choice<T>, d: T): T { return lies(x) ? x.value : d }
    console.log(unsafe<number>({kind: "missing"}, 0))
  `);
  const capture = `
    function run(early: boolean): number {
      let cell: { value: number }
      const get = () => cell.value
      if (early) return get()
      cell = { value: 12 }
      return get()
    }
  `;
  checked(capture + 'console.log(run(false))');
  castFailure(capture + 'console.log(run(true))');

  checked(`
    function copySet<A>(s: ReadonlySet<A>): Set<A> { return new Set(s) }
    function copyMap<K,V>(m: ReadonlyMap<K,V>): Map<K,V> { return new Map(m) }
    function asThenable<A>(p: Promise<A>): PromiseLike<A> { return p }
    function defer<A>(job: () => Promise<A>): Promise<A> {
      return new Promise<A>(resolve => {
        setTimeout(() => { Promise.resolve().then(job).then(resolve) }, 0)
      })
    }
    defer(() => new Promise<number>(r => { r(42) })).then(n => console.log(n))
  `);

  const mixed = translate("mixed.ts", `
    function overloaded(x: string): string
    function overloaded(x: number): number
    function overloaded(x: string | number) { return x }
    function method(n: number) { return n.toString() }
    function flag(x: any): boolean { return x }
    function build<T>(f: (a: T) => T): (a: T) => T { return f }
    function escaping(): <A>(a: A) => A { return build(a => a) }
    class Container<T> { constructor(public value: T) {} }
    function constructorValue() { return Container }
    type Pair<A, B = A> = { a: A, b: B }
    function pair<T>(p: Pair<T>): T { return p.b }
    interface Outer { inner: Inner, unsupported: symbol }
    interface Inner { outer: Outer }
    function outer(x: Outer) { return x }
    function inner(x: Inner) { return x }
  `);
  const ds = JSON.parse(mixed).decls;
  assert.equal(ds.filter(d => d.name === "overloaded").length, 1);
  assert.ok(!ds.some(d => d.name === "%anonymous"));
  for (const name of ["flag", "pair"]) assert.ok(ds.some(d => d.name === name && d.d === "fun"));
  assert.ok(ds.some(d => d.name === "inner" && d.d === "skipped"));
  assert.ok(ds.some(d => d.name === "escaping" && d.d === "skipped" && /result type parameter/.test(d.reason)));
  assert.ok(ds.some(d => d.name === "constructorValue" && d.d === "skipped"));

  fs.writeFileSync(path.join(dir, "entry.ts"), 'import { f } from "./other"; console.log(f(1))');
  fs.writeFileSync(path.join(dir, "other.ts"), 'export function f(x: number) { return x + 1 }');
  const project = translate("tsconfig.json", JSON.stringify({
    compilerOptions: { target: "es2022", module: "commonjs", outDir: "out", types: [] }, files: ["entry.ts"]
  }));
  assert.equal(JSON.parse(project).decls.filter(d => d.d === "module").length, 2);

  // No typing verdict, JS text, or output files for a broken translation.
  const bad = JSON.parse(project);
  bad.decls.find(d => d.d === "fun").lam.ret = { t: "tvar", name: "free" };
  for (const cmd of ["typecheck", "js", "emit"]) {
    const r = run(bin, [cmd, "-"], JSON.stringify(bad), 2);
    assert.match(r.stderr, /ill-formed: .*type variable 'free is not bound/);
    assert.equal(r.stdout, "");
    assert.ok(!fs.existsSync(path.join(dir, "out")));
  }
  console.log("translation regressions passed");
} finally {
  fs.rmSync(dir, { recursive: true, force: true });
}
