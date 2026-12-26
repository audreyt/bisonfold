#!/bin/bash
# Create isolated source bundles. No login, publish or link action.
set -euo pipefail
cd "$(dirname "$0")/.."
stage=$(mktemp -d "$PWD/build/hub-XXXXXX")
printf '%s\n' "$stage"
for module in json wire bisonfold; do
  dst=$stage/$module
  mkdir "$dst"
  cp "hub/$module/README.md" "hub/$module/package.bend" "$dst/"
  if [[ $module != bisonfold ]]; then
    cp "skeleton/$module.bend" "skeleton/${module}_laws.bend" "skeleton/${module}_proof.bend" "$dst/"
  fi
  case "$module" in
    json) cp skeleton/{jchar,jchar_word,jnum,jtext,jwrite,jcontainers,jvalue}.bend "$dst/" ;;
    wire) cp skeleton/wproof_{bits,bounds,chunks,div,lead,mul}.bend "$dst/" ;;
    bisonfold) cp skeleton/{kernel,LAWS,kernel_proof,kproof_nat,session,session_laws,session_proof,sproof_base}.bend "$dst/" ;;
  esac
  (
    cd "$dst"
    BEND_NO_TELEMETRY=1 bend package.bend --verdict
    shasum -a 256 ./*.bend README.md > "../$module.sha256"
    awk '/^law / {n++} END{print n,"laws"}' ./*.bend
  )
done
