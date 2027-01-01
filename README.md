# TypeScript to the tagged-row core

A sounder `tsc`. The front end translates TypeScript into the core of
*Semantic Subtyping for Mutable Tagged Rows*, the checker type-checks the
core, and the printer writes JavaScript for the programs it accepts.

## Build

```sh
dune build
(cd frontend && npm install && npm run build)
```

## Run

```sh
./tshl.sh file.ts             # translate, type-check, write file.js next to it
./tshl.sh tsconfig.json       # the same for a project
./tshl.sh translate file.ts   # print the core
./tshl.sh report file.ts      # what was translated, skipped, and cast
./tshl.sh run file.ts         # translate, type-check, and run with node
./tshl.sh diff file.ts        # run the original and the translation side by side
```

## Test

```sh
dune test                     # the checker, the printer, and the run-time tests
./tshl.sh test-frontend       # the front end, differential runs, and projects
node test/translation.cjs     # focused translation and CLI regressions after building
```

The checker validates core bindings, predicate arities and row keys before
checking functions or emitting JavaScript. An `ill-formed` error (exit 2)
indicates a broken translation. A typing rejection (exit 1) means a core rule
failed. The report lists skipped source bodies separately. Their signatures
may be trusted even when all translated functions pass.
