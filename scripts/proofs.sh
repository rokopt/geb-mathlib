#!/usr/bin/env bash
# Prove and replay the developments of bootstrap/proofs/ from their Geb sources: each proof
# document that no other imports (a root), with the documents it imports, against the program it
# names. `proofs.sh` proves every root, side by side; `proofs.sh ROOT...` proves the roots named,
# side by side; `proofs.sh --roots` prints the roots' names, one a line, proving none. The
# datatype-soundness development takes hours, so slow-checks.yml runs this script, one runner a
# root, and scripts/tests/test-proof-scripts.sh proves the development of tree-cases.proofs.geb
# alone.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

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

names=()
pids=()
for name in "${roots[@]}"; do
  doc="$dir/$name"
  (
    "$runner" prove "$doc" "$tmp/$name.cert"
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
