#!/usr/bin/env bash
# Prove and replay the developments of bootstrap/proofs/ from their Geb sources: each proof
# document that no other imports (a root), with the documents it imports, against the program it
# names. `proofs.sh` proves every root, side by side; `proofs.sh ROOT...` proves the roots named,
# side by side; `proofs.sh --roots` prints the roots' names, one a line, proving none. The
# datatype-soundness development takes hours, so slow-checks.yml runs this script, one runner a
# root, and scripts/tests/test-proof-scripts.sh proves the development of tree-cases.proofs.geb
# alone.
#
# `proofs.sh --cache DIRECTORY [ROOT...]` resumes each development from the caches of
# `geb-author prove --cache` in DIRECTORY, and proves first, imports before importers, each
# document of a root's development that has no cache there, its cache begun from the largest
# cache of the documents it imports: a cache is read for the theorems it holds, whichever
# document left it. Each document so proved leaves its cache when its search ends, so a run
# stopped partway keeps the documents it finished, and slow-checks.yml keeps the directory
# between runs. Such a document is proved as a stage (`geb-author prove --stage`): the
# derivations of its cache's items whose dependencies are unchanged are taken unchecked, and its
# certificate is not replayed. The root is proved without the option, and each root's
# certificate is replayed as without `--cache`, so a stage's cache adds no trust.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

caches=
if [ "${1:-}" = --cache ]; then
  caches=$(mkdir -p "$2" && cd "$2" && pwd)
  shift 2
fi

dir=bootstrap/proofs
roots=()
for doc in "$dir"/*.proofs.geb; do
  name=$(basename "$doc")
  # A document that another imports is proved with it.
  if ! grep -qF "(import $name)" "$dir"/*.proofs.geb; then roots+=("$name"); fi
done
if [ "${1:-}" = --roots ]; then
  printf '%s\n' "${roots[@]}"
  exit 0
fi
if [ "$#" -gt 0 ]; then
  for name in "$@"; do
    if ! printf '%s\n' "${roots[@]}" | grep -qxF "$name"; then
      echo "proofs: $name is not a root of $dir; the roots are ${roots[*]}" >&2
      exit 2
    fi
  done
  roots=("$@")
fi

lake build geb-author
runner=.lake/build/bin/geb-author
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# The documents a document imports.
imports() {
  grep -oE '\(import [^)]+\.proofs\.geb\)' "$dir/$1" | sed 's/^(import //; s/)$//' || true
}

# The documents of a development, each after those it imports.
declare -A seen
closure() {
  [ -n "${seen[$1]:-}" ] && return
  seen[$1]=1
  local i
  for i in $(imports "$1"); do closure "$i"; done
  echo "$1"
}

# The file of a document's cache in the directory of caches.
cachefile() {
  "$runner" cache-path --cache "$caches" "$dir/$1"
}

# Begin a document's cache, where it has none, from the largest cache of the documents it
# imports; fail where it has one.
seed() {
  local own from= i
  own=$(cachefile "$1")
  [ -e "$own" ] && return 1
  for i in $(imports "$1"); do
    i=$(cachefile "$i")
    if [ -e "$i" ] && { [ -z "$from" ] || [ "$(wc -c < "$i")" -gt "$(wc -c < "$from")" ]; }; then
      from=$i
    fi
  done
  if [ -n "$from" ]; then cp "$from" "$own"; fi
}

# Prove, imports first, the documents of a root's development that have no cache, each against
# the manifest of the program the root names, as the root's development proves them, and begin the
# root's cache where it has none.
stages() {
  local name manifest
  manifest=$("$runner" manifest "$dir/$1")
  seen=()
  for name in $(closure "$1"); do
    if seed "$name" && [ "$name" != "$1" ]; then
      echo "proofs: $1: proving $name" >&3
      "$runner" prove --cache "$caches" --stage "$manifest" "$dir/$name" "$tmp/$name.stage.cert"
    fi
  done
}

exec 3>&1
names=()
pids=()
for name in "${roots[@]}"; do
  doc="$dir/$name"
  (
    if [ -n "$caches" ]; then
      stages "$name"
      "$runner" prove --cache "$caches" "$doc" "$tmp/$name.cert"
    else
      "$runner" prove "$doc" "$tmp/$name.cert"
    fi
    "$runner" replay "$doc" "$tmp/$name.cert"
  ) > "$tmp/$name.log" 2>&1 &
  names+=("$name")
  pids+=($!)
done

status=0
for i in "${!pids[@]}"; do
  if wait "${pids[$i]}"; then
    echo "proofs: ${names[$i]} proved and replayed"
  else
    cat "$tmp/${names[$i]}.log"
    echo "proofs: ${names[$i]} failed" >&2
    status=1
  fi
done
exit "$status"
