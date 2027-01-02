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
  const adapted = checked(`
    function left<A, B>(x: A, y: B): A { return x }
    const same: <T>(x: T, y: T) => T = left
    function once(): () => undefined { console.log("once"); return () => undefined }
    function make(): <X>() => X | undefined { return once() }
    const f = make()
    console.log(same === left, same(2, 1), f<number>(), f<string>())
    type Both = { (x: number, y: string): number; (x: number): string }
    function unary(op: Both) { return op(1) }
    function binary(op: Both) { return op(1, "s") }
  `);
  assert.ok(JSON.stringify(adapted).includes('"e":"poly"'));
  assert.equal(adapted.find(d => d.name === "Both").ty.t, "and");

  const views = checked(`
    function display(x: {text?: string}) { return x.text || "empty" }
    function fromRequired(x: {text: string}) { return display(x) }
    function item(x: number | string[] | undefined): string {
      if (Array.isArray(x)) return x.map(v => v + "!").join(",")
      return String(x)
    }
    function render(d: Record<string, number | string[] | undefined>) {
      return Object.keys(d).map(k => item(d[k])).filter(Boolean).join("/")
    }
    function narrow(d: Record<string, "x"[]>) { return render(d) }
    console.log(fromRequired({text:"ok"}), narrow({k:["x"]}), ["", "a", ""].filter(Boolean).join())
  `);
  assert.match(JSON.stringify(views.find(d => d.name === "render")), /ReadonlyDict/);
  assert.match(JSON.stringify(views.find(d => d.name === "item")), /ReadonlyArray/);

  checked(`
    interface Leaf { readonly kids?: Leaf[]; readonly n: number }
    interface Tree extends Leaf { kids?: Tree[]; n: number }
    function makeLeaf(): Leaf | undefined {
      let current: Tree | undefined = undefined
      const leaf: Tree = { n: 0 }
      function set() { leaf.n = 1; current = leaf }
      set()
      return current
    }
    console.log(makeLeaf()?.n)
    interface Box<A> { readonly value: A }
    function step(b: Box<(n: number) => number>): Box<(n: number) => number> { return b }
    function loop(initial: Box<(n: number) => number>) {
      let b: Box<any> = initial
      for (let i = 0; i < 2; i++) b = step(b)
      return step(b).value(3)
    }
    console.log(loop({value: n => n + 1}))
  `);

  const negatives = translate("test.ts", `
    function change(x: {text?: string}) { x.text = undefined }
    function writer(x: {text: string}) { change(x) }
    function alias(x: {text?: string}) { const y = x; y.text = undefined }
    function aliasWriter(x: {text: string}) { alias(x) }
    interface PublicNode { readonly kids?: PublicNode[]; readonly n: number }
    interface Tree extends PublicNode { kids?: Tree[]; n: number }
    function expose(tree: Tree): PublicNode { return tree }
    interface Box<A> { readonly value: A }
    function consume(b: Box<(n: number) => number>) { return b.value(2) }
    function erased(b: Box<any>) { return consume(b) }
    function loses(b: Box<(n: number) => number>, bad: Box<any>) {
      let x: Box<any> = b
      for (let i = 0; i < 2; i++) { consume(x); x = bad }
    }
    type Ambiguous = { (x: number): number; (x: string): string }
    function ambiguous(f: Ambiguous) { return f(1) }
    type Optional = { (x: number): number; (x: number, y?: string): string }
    function optional(f: Optional) { return f(1) }
  `);
  const errors = run(bin, ["typecheck", "-"], negatives, 1).stdout;
  for (const n of ["writer", "aliasWriter", "expose", "erased", "loses"])
    assert.ok(errors.split("\n").some(l => l.startsWith("error  " + n + " ")), errors);
  assert.match(errors, /lacks a callable signature/);
  for (const n of ["ambiguous", "optional"])
    assert.ok(JSON.parse(negatives).decls.some(d => d.name === n && d.d === "skipped"));

  // A separately emitted fallback must see the namespace object that
  // originalMain initializes. It still counts as skipped.
  const ns = translate("test.ts", `
    namespace Settings { export const defaults = { n: 7 } }
    function fallback(x = Settings.defaults) { return x.n }
    console.log(fallback())
  `);
  assert.ok(JSON.parse(ns).decls.some(d => d.name === "fallback" && d.d === "skipped" && d.original));
  const nsJS = run(bin, ["js", "-"], ns).stdout;
  assert.equal(run(process.execPath, ["-"], nsJS).stdout, "7\n");

  const symbols = translate("test.ts", `
    const badge = Symbol.for("badge")
    interface Info { [badge]?: boolean; badge: string }
    function getBadge(i: Partial<Info>) { return i[badge] }
  `);
  assert.ok(JSON.parse(symbols).decls.some(d => d.name === "getBadge" && d.d === "fun"));
  run(bin, ["typecheck", "-"], symbols);
  const symbolJS = run(bin, ["js", "-"], symbols).stdout;
  assert.equal(run(process.execPath, ["-"], symbolJS +
    '\nconsole.log(getBadge({[Symbol.for("badge")]: true, badge: "string"}))').stdout, "true\n");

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
