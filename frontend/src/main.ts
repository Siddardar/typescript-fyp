// The front end's command line.
//
//   node dist/main.js file.ts            print the core as JSON
//   node dist/main.js tsconfig.json      the same, for a whole project
//   node dist/main.js --report file.ts   what was translated, skipped, and
//                                        how each narrowing was justified
//
// tsc must accept the program first. If it reports any error, nothing is
// translated (step 1 decision D7).

import * as path from "path";
import * as ts from "typescript";
import { Report } from "./report";
import { translateProgram } from "./translate";

function load(input: string): ts.Program {
  if (input.endsWith(".json")) {
    const parsed = ts.getParsedCommandLineOfConfigFile(input, {}, {
      ...ts.sys,
      onUnRecoverableConfigFileDiagnostic: (d) => fail(format([d])),
    });
    if (!parsed) fail(`cannot read ${input}`);
    if (parsed!.errors.length > 0) fail(format(parsed!.errors));
    return ts.createProgram(parsed!.fileNames, { ...parsed!.options, strict: true, noEmit: true });
  }
  // types: [] keeps @types packages near the working directory out of a lone file.
  return ts.createProgram([input], { strict: true, noEmit: true, target: ts.ScriptTarget.ES2022, types: [] });
}

function format(ds: readonly ts.Diagnostic[]): string {
  return ts.formatDiagnostics(ds, {
    getCanonicalFileName: (f) => f,
    getCurrentDirectory: ts.sys.getCurrentDirectory,
    getNewLine: () => "\n",
  });
}

function fail(msg: string): never {
  process.stderr.write(msg.endsWith("\n") ? msg : msg + "\n");
  process.exit(2);
}

function main(argv: string[]): void {
  const report = argv[0] === "--report";
  const input = argv[report ? 1 : 0];
  if (!input) fail("usage: main.js [--report] <file.ts | tsconfig.json>");
  const program = load(input);
  const errors = ts.getPreEmitDiagnostics(program).filter((d) => d.category === ts.DiagnosticCategory.Error);
  if (errors.length > 0) fail(format(errors) + "tsc reports errors, so the program is not translated.");
  const root = path.dirname(path.resolve(input));
  const r = new Report(program.getTypeChecker(), root);
  const core = translateProgram(program, r);
  process.stdout.write(report ? r.render() : JSON.stringify(core) + "\n");
}

main(process.argv.slice(2));
