#!/usr/bin/env bash
# The API docs' data for the dependencies (Mathlib, Foundation, Lean, ...)
# and the build of doc-gen4 itself, kept in the Cachix cache `revmat` so
# that a run of site.yml documents only this library's modules (about two
# minutes instead of about sixteen). They depend on the toolchain, the
# dependencies' versions and this library's bibliography (every module's docs
# link into it), so the key is a hash of `lean-toolchain',
# `lake-manifest.json' and `docs/references.bib'. The data is one store path,
# found by a Cachix pin named after the key. It has to be made in CI: the
# docs data records the hash of the doc-gen4 binary that made it.
#
#   docs-cache.sh restore   put the cached data in .lake, if there is any
#   docs-cache.sh save      store the data of a finished docs build
#
# Run from the repository root, after `lake build' (restore) and after the
# docs build (save). `save' needs CACHIX_AUTH_TOKEN.
set -euo pipefail

cache=revmat
key=$(cat lean-toolchain lake-manifest.json docs/references.bib | sha256sum | cut -c1-16)
pin=docs-deps-$key
# The packages that only the docs need, built from source otherwise.
tools=(doc-gen4 leansqlite MD4Lean BibtexQuery Cli UnicodeBasic)

case ${1:-} in
restore)
  path=$(curl -sf "https://app.cachix.org/api/v1/cache/$cache/pin?q=$pin" |
    jq -r --arg n "$pin" \
      '[.[] | select(.name == $n) | .. | objects | .storePath? // empty] | first // empty')
  if [ -z "$path" ]; then
    echo "No cached docs data for $pin: the docs are built from scratch."
    exit 0
  fi
  nix-store --realise "$path" >/dev/null
  # Copies, not links: Lake writes to these directories. Fresh file times
  # are fine, as Lake compares hashes.
  mkdir -p .lake/build
  cp -r --no-preserve=ownership,timestamps "$path/doc-data" "$path/api-docs.db" .lake/build/
  for p in "${tools[@]}"; do
    mkdir -p ".lake/packages/$p/.lake"
    cp -r --no-preserve=ownership,timestamps "$path/packages/$p/build" ".lake/packages/$p/.lake/"
  done
  chmod -R u+w .lake/build/doc-data .lake/build/api-docs.db
  # The bibliography step also writes doc/references.bib, which is not kept:
  # drop its record so that it runs again (its output is the same, so the
  # dependencies' docs stay valid).
  rm -f .lake/build/doc-data/references.json*
  for p in "${tools[@]}"; do chmod -R u+w ".lake/packages/$p/.lake/build"; done
  echo "Restored the docs data of $pin from $path."
  ;;
save)
  if curl -sf "https://app.cachix.org/api/v1/cache/$cache/pin?q=$pin" |
    jq -e --arg n "$pin" 'any(.[]; .name == $n)' >/dev/null; then
    echo "$pin is cached already."
    exit 0
  fi
  dir=$RUNNER_TEMP/$pin
  mkdir -p "$dir/packages"
  cp -r .lake/build/doc-data .lake/build/api-docs.db "$dir/"
  # This library's own entries change with every commit; the bibliography
  # step runs again on restore.
  find "$dir/doc-data" -maxdepth 1 \( -name 'ReverseMath*' -o -name 'references.json*' \) -delete
  for p in "${tools[@]}"; do
    mkdir -p "$dir/packages/$p"
    cp -r ".lake/packages/$p/.lake/build" "$dir/packages/$p/"
  done
  path=$(nix-store --add "$dir")
  cachix push "$cache" "$path"
  cachix pin "$cache" "$pin" "$path" --keep-revisions 1
  echo "Saved the docs data as $pin: $path."
  ;;
*)
  echo "usage: $0 restore|save" >&2
  exit 2
  ;;
esac
