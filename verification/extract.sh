#!/usr/bin/env bash
# Regenerate SparqlOptCore/{Types,Funs}.lean from rust/core with Charon and Aeneas.
# Needs `charon` and `aeneas` on PATH, built from the Aeneas commit pinned in lakefile.toml.
# With `--check`, fail if the committed files differ from freshly generated ones.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
(cd "$here/../rust/core" && charon cargo --preset=aeneas --dest-file "$tmp/core.llbc")
aeneas -backend lean -split-files -dest "$tmp/out" -subdir SparqlOptCore "$tmp/core.llbc"
if [[ "${1:-}" == "--check" ]]; then
  diff -r "$tmp/out/SparqlOptCore" "$here/SparqlOptCore"
  echo "SparqlOptCore is up to date."
else
  cp "$tmp/out/SparqlOptCore/"*.lean "$here/SparqlOptCore/"
fi
