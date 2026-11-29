#!/bin/sh
# Translate a TypeScript file into the core and print it.
#
#   ./translate.sh file.ts
#   ./translate.sh path/to/tsconfig.json     a whole project
#
# Builds the OCaml side and the front end first if needed.

set -e
root=$(cd "$(dirname "$0")" && pwd)

if [ $# -ne 1 ]; then
  echo "usage: $0 <file.ts | tsconfig.json>" >&2
  exit 1
fi

# The front end: install TypeScript and compile it the first time.
if [ ! -d "$root/frontend/node_modules" ]; then
  (cd "$root/frontend" && npm install --silent)
fi
if [ ! -f "$root/frontend/dist/main.js" ]; then
  (cd "$root/frontend" && npm run --silent build)
fi

# The OCaml side: dune only rebuilds what changed.
dune build --root "$root" 2>/dev/null || dune build --root "$root"

# TypeScript -> core JSON -> printed core. If tsc rejects the file, the front
# end prints tsc's errors and exits 2, and nothing is printed.
json=$(node "$root/frontend/dist/main.js" "$1")
printf '%s\n' "$json" | "$root/_build/default/bin/main.exe" core -
