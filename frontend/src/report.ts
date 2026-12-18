// What the translation did, for a person to read: which functions it
// translated or skipped, and how each narrowing tsc made was justified.

import * as path from "path";
import * as ts from "typescript";

// How a read that tsc narrows is justified in the core.
//   snapshot         read from an immutable variable bound by the test
//   local            the variable itself was narrowed by a match in the core
//   cast             a run-time cast at the use that needs the narrower type
//   presence + cast  the object is cast to "has this field", the value read is cast
//   no cast needed   every use accepts the declared type
//   neither          no cast can express tsc's type; the core sees the declared type
//   pending          internal: not yet decided
export type How =
  | "snapshot" | "local" | "cast" | "presence" | "presence + cast"
  | "no cast needed" | "neither" | "pending";

export interface NarrowEntry {
  src: string; text: string; declared: string; narrowed: string; how: How;
}

export interface SkipEntry { name: string; src: string; reason: string }

export class Report {
  narrowings: NarrowEntry[] = [];
  skips: SkipEntry[] = [];
  translated: string[] = [];
  // For each skipped function, whether the output still runs it, as its
  // original code, and why not.
  runs = new Map<string, string>();
  anyCasts = 0;  // casts inserted where a value of type any meets a typed use

  constructor(private checker: ts.TypeChecker, readonly root: string) {}

  where(node: ts.Node): string {
    const sf = node.getSourceFile();
    const { line } = sf.getLineAndCharacterOfPosition(node.getStart());
    return `${this.file(sf.fileName)}:${line + 1}`;
  }

  // A file name relative to the input's directory, so output does not depend
  // on where the tool runs.
  file(name: string): string {
    return relative(this.root, name);
  }

  narrow(node: ts.Node, declared: ts.Type, narrowed: ts.Type, how: How): NarrowEntry {
    const entry: NarrowEntry = {
      src: this.where(node),
      text: node.getText(),
      declared: this.checker.typeToString(declared),
      narrowed: this.checker.typeToString(narrowed),
      how,
    };
    this.narrowings.push(entry);
    return entry;
  }

  // An entry whose declared type is not a single tsc type, such as an array
  // element, which the core reads as T | undefined.
  narrowText(node: ts.Node, declared: string, narrowed: string): NarrowEntry {
    const entry: NarrowEntry = { src: this.where(node), text: node.getText(), declared, narrowed, how: "pending" };
    this.narrowings.push(entry);
    return entry;
  }

  render(): string {
    const out: string[] = [];
    const total = this.translated.length + this.skips.length;
    out.push(`functions: ${total} (${this.translated.length} translated, ${this.skips.length} skipped)`);
    for (const s of this.skips) out.push(`  skipped ${s.name} at ${s.src}: ${s.reason}; ${this.runs.get(s.name) ?? "does not run"}`);
    const running = this.skips.filter((s) => this.runs.get(s.name) === "runs its original code").length;
    if (this.skips.length > 0) out.push(`skipped functions running their original code: ${running} of ${this.skips.length}`);
    if (this.skips.length > 0) {
      out.push("skip reasons:");
      for (const [reason, n] of count(this.skips.map((s) => s.reason.replace(/ \(line \d+\)$/, ""))))
        out.push(`  ${n}  ${reason}`);
    }
    for (const e of this.narrowings) if (e.how === "pending") e.how = "no cast needed";
    if (this.anyCasts > 0) out.push(`casts from any: ${this.anyCasts}`);
    out.push(`narrowed reads: ${this.narrowings.length}`);
    for (const e of this.narrowings)
      out.push(`  ${e.src}  ${e.text}  ${e.declared} -> ${e.narrowed}  [${e.how}]`);
    if (this.narrowings.length > 0) {
      out.push("by justification:");
      for (const [how, n] of count(this.narrowings.map((e) => e.how))) out.push(`  ${n}  ${how}`);
    }
    return out.join("\n") + "\n";
  }
}

function count(xs: string[]): [string, number][] {
  const m = new Map<string, number>();
  for (const x of xs) m.set(x, (m.get(x) ?? 0) + 1);
  return [...m.entries()].sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]));
}

function relative(root: string, file: string): string {
  return path.relative(root, path.resolve(file));
}
