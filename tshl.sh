#!/bin/sh
# Build if needed, then run the tool.
#
#   ./tshl.sh file.ts              translate and type-check, then write the
#                                  JavaScript to file.js, next to file.ts
#   ./tshl.sh translate file.ts    translate to the core and print it
#                                  (a tsconfig.json translates a whole project)
#   ./tshl.sh report file.ts       what was translated, skipped, and cast
#   ./tshl.sh js file.ts           translate, then print the core as JavaScript
#   ./tshl.sh run file.ts          translate, then run that JavaScript with node
#   ./tshl.sh diff [file.ts ...]   run the original and the translation side by
#                                  side (frontend/test/run without files)
#   ./tshl.sh demo [file.ts ...]   each stage on a file, from source to running
#                                  (demo/examples without files)
#   ./tshl.sh test-frontend        the front end's golden and differential tests
#
# The semester 1 checker, which has its own parser and is no longer developed:
#   ./tshl.sh check file.ts        type-check a file
#   ./tshl.sh -s "let x = 1;"      type-check a string
#   ./tshl.sh parse file.ts        print the parsed AST
#   ./tshl.sh bench                run the benchmark comparison
#
# Everything but check, parse, and bench needs the front end built once:
#   (cd frontend && npm install && npm run build)
#
# Any other argument is passed straight through to the binary.

set -e
root=$(cd "$(dirname "$0")" && pwd)
dune build --root "$root" 2>&1 >/dev/null || { dune build --root "$root"; exit 1; }
bin="$root/_build/default/bin/main.exe"

case "$1" in
  '')         exec "$bin" ;;
  -s)         shift; exec "$bin" check-string "$@" ;;
  bench)      exec sh "$root/_refs/ts/testing/run.sh" ;;
  translate)  shift
              json=$(node "$root/frontend/dist/main.js" "$@") || exit $?
              printf '%s\n' "$json" | exec "$bin" core - ;;
  report)     shift; exec node "$root/frontend/dist/main.js" --report "$@" ;;
  js|run)     cmd=$1; shift
              json=$(node "$root/frontend/dist/main.js" "$@") || exit $?
              if [ "$cmd" = js ]; then printf '%s\n' "$json" | exec "$bin" js -; fi
              printf '%s\n' "$json" | "$bin" js - | exec node - ;;
  diff)       shift; exec sh "$root/frontend/test/diff.sh" "$@" ;;
  demo)       shift; exec sh "$root/demo/demo.sh" "$@" ;;
  test-frontend)
              exec sh "$root/frontend/test/run.sh" ;;
  check|check-string|parse|parse-string)
              exec "$bin" "$@" ;;
  *.ts|*.tsx) # Write to a temporary file first, so a refused program leaves
              # no file.js behind.
              out="${1%.*}.js"
              json=$(node "$root/frontend/dist/main.js" "$1") || exit $?
              printf '%s\n' "$json" | "$bin" js - >"$out.tmp" || { rm -f "$out.tmp"; exit 1; }
              mv "$out.tmp" "$out"
              echo "wrote $out" ;;
  *)          exec "$bin" "$@" ;;
esac
