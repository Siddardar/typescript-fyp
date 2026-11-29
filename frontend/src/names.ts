// Names in the core.
//
// Generated names contain "%", which no TypeScript identifier can, so they
// never collide with a source name: temporaries are %t1, %t2, ...; a local
// reassigned in the source gets a fresh name per assignment, x, x%1, x%2.

import * as path from "path";
import * as ts from "typescript";

// Top-level names: functions, type aliases, interfaces, and each file's main.
// A name stays as written unless two files declare it, when the later one
// gets its file's stem: helper, helper%util.
export class Globals {
  private byDecl = new Map<ts.Node, string>();
  private used = new Set<string>();

  declare(node: ts.Node, base: string, file: string): string {
    const existing = this.byDecl.get(node);
    if (existing) return existing;
    let name = base;
    if (this.used.has(name)) name = `${base}%${stem(file)}`;
    for (let i = 1; this.used.has(name); i++) name = `${base}%${stem(file)}%${i}`;
    this.used.add(name);
    this.byDecl.set(node, name);
    return name;
  }

  // Keep a name for the translation's own use, such as a library type.
  reserve(name: string): void {
    this.used.add(name);
  }

  of(node: ts.Node | undefined): string | undefined {
    return node && this.byDecl.get(node);
  }

  // The core name of a named type, declaring it on first use.
  typeName(sym: ts.Symbol): string {
    const decl = sym.declarations?.[0];
    if (!decl) return sym.name;
    return this.declare(decl, sym.name, decl.getSourceFile().fileName);
  }
}

export function stem(file: string): string {
  return path.basename(file).replace(/\.[cm]?tsx?$/, "").replace(/[^A-Za-z0-9_]/g, "_");
}

// Names inside one function.
export class Fresh {
  private used = new Set<string>();
  private n = 0;

  // A source variable: its own name the first time, then name%1, name%2.
  local(base: string): string {
    if (!this.used.has(base)) { this.used.add(base); return base; }
    for (let i = 1; ; i++) {
      const name = `${base}%${i}`;
      if (!this.used.has(name)) { this.used.add(name); return name; }
    }
  }

  // A name the translation introduces: %t1, %join2, %loop3.
  temp(prefix: string): string {
    return `%${prefix}${++this.n}`;
  }
}
