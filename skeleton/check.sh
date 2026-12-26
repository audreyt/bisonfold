#!/bin/bash
# Positive gates: the entire proof graph, then the actual effectful entry.
# Negative gates: mutate a single conclusion in each law while keeping its
# proof fixed, then mutate production logic while keeping every law fixed.
set -euo pipefail
cd "$(dirname "$0")"
export BEND_NO_TELEMETRY=1
check=${BEND:-bend}
for entry in PROOF main; do
  "$check" "$entry.bend" --verdict
done
root=$PWD
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp ./*.bend "$scratch/"
cd "$scratch"

reject() {
  local file=$1 where=$2 output rc
  if output=$("$check" "$file.bend" --check-only 2>&1); then
    echo "Unexpectedly accepted $where" >&2
    exit 1
  else
    rc=$?
  fi
  if [[ $rc != 1 || $output != *"SOME PROOFS FAIL"* ||
        $output != *"expected"* || $output != *"observed"* ]] ||
     ! awk -v expected="$where" '$1=="Location:" && $2 ~ ("^([A-Za-z_]+\\.)?" expected "$") {ok=1}
        END {exit !ok}' <<< "$output"; then
    printf 'Wrong rejection for %s:\n%s\n' "$where" "$output" >&2
    exit 1
  fi
}

# Each terminal equation occupies a single line. Negate it, not its
# hypotheses. A new format must get a matching control or fail this run.
total=0
for source in LAWS *_laws.bend; do
  case "$source" in
    LAWS) source=LAWS.bend; entry=kernel_proof ;;
    pproof_softmax_laws.bend) entry=pproof_softmax ;;
    *) entry=${source%_laws.bend}_proof ;;
  esac
  awk '/^law / {sub(/:$/, "", $2); print $2}' "$source" > names
  count=0
  while read -r law; do
    awk -v law="$law" '
      /^law / {active=($2==law ":")}
      active && /^  \{/ {n+=sub(/ == /, " != "); active=0}
      {print}
      END {if (n!=1) exit 1}' "$root/$source" > "$source"
    reject "$entry" "$law"
    count=$((count+1))
  done < names
  cp "$root/$source" .
  echo "$source: $count negated conclusions rejected"
  total=$((total+count))
done
echo "Checked $total law controls"

# Each fault must still be well typed and fail in the proof, not in the
# changed implementation. A helper may be the first place a fault shows up.
while IFS='|' read -r module entry location old new; do
  awk -v old="$old" -v new="$new" '
    (i=index($0,old)) { $0=substr($0,1,i-1) new substr($0,i+length(old)); n++ }
    {print}
    END {if(n!=1) exit 1}' "$root/$module.bend" > "$module.bend"
  "$check" "$module.bend" --check-only >/dev/null
  reject "$entry" "$location"
  cp "$root/$module.bend" .
  echo "$module: rejected at $location"
done < "$root/faults.txt"
