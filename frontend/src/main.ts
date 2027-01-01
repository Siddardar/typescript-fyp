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
import { Emit, translateProgram } from "./translate";

// The program, and the command line tsc would compile it with.
function load(input: string): { program: ts.Program; config: ts.ParsedCommandLine } {
  if (input.endsWith(".json")) {
    const parsed = ts.getParsedCommandLineOfConfigFile(input, {}, {
      ...ts.sys,
      onUnRecoverableConfigFileDiagnostic: (d) => fail(format([d])),
    });
    if (!parsed) fail(`cannot read ${input}`);
    if (parsed!.errors.length > 0) fail(format(parsed!.errors));
    if (parsed!.options.outFile) fail("outFile, which bundles every file into one, is not supported");
    return { program: ts.createProgram(parsed!.fileNames, { ...parsed!.options, strict: true, noEmit: true }), config: parsed! };
  }
  // types: [] keeps @types packages near the working directory out of a lone
  // file. A lone file is written as CommonJS, which node runs as it is.
  const options: ts.CompilerOptions = { strict: true, target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.CommonJS, types: [] };
  return { program: ts.createProgram([input], { ...options, noEmit: true }), config: { options, fileNames: [input], errors: [] } };
}

// Where tsc would write each file, and in which module format.
function emitOf(program: ts.Program, config: ts.ParsedCommandLine): Emit {
  const ignoreCase = !ts.sys.useCaseSensitiveFileNames;
  // Imported source files need not be explicit roots. getOutputFileNames
  // requires the full input list, also for computing the common source root.
  const inputs = program.getSourceFiles().filter((f) => !f.isDeclarationFile && !program.isSourceFileFromExternalLibrary(f));
  const emitConfig = { ...config, fileNames: inputs.map((f) => f.fileName) };
  return {
    out: (f) => {
      const outs = ts.getOutputFileNames(emitConfig, f.fileName, ignoreCase).filter((o) => /\.[cm]?js$/.test(o));
      return path.resolve(outs[0] ?? f.fileName.replace(/\.[cm]?tsx?$/, ".js"));
    },
    format: (f) => {
      const o = config.options;
      const k = o.module ?? ((o.target ?? ts.ScriptTarget.ES5) >= ts.ScriptTarget.ES2015 ? ts.ModuleKind.ES2015 : ts.ModuleKind.CommonJS);
      // Under node's module resolution, a file's format follows its extension
      // and the nearest package.json's "type".
      if (k >= ts.ModuleKind.Node16 && k <= ts.ModuleKind.NodeNext) return f.impliedNodeFormat === ts.ModuleKind.ESNext ? "esm" : "cjs";
      if (k === ts.ModuleKind.CommonJS) return "cjs";
      if (k >= ts.ModuleKind.ES2015) return "esm";
      fail(`${f.fileName}: the module format ${ts.ModuleKind[k]} is not supported; use CommonJS or ES modules`);
    },
  };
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
  const { program, config } = load(input);
  const errors = ts.getPreEmitDiagnostics(program).filter((d) => d.category === ts.DiagnosticCategory.Error);
  if (errors.length > 0) fail(format(errors) + "tsc reports errors, so the program is not translated.");
  const root = path.dirname(path.resolve(input));
  const r = new Report(program.getTypeChecker(), root);
  const core = translateProgram(program, r, emitOf(program, config));
  process.stdout.write(report ? r.render() : JSON.stringify(core) + "\n");
}

main(process.argv.slice(2));
