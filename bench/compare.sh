#!/bin/bash
# Compare two resident engines, one request in flight, alternating which goes first.
# bash bench/compare.sh FFI_PORT IPC_PORT [EVEN_ROUNDS]
set -euo pipefail
ffi=${1:?provide the baseline port}
ipc=${2:?provide the candidate port}
rounds=${3:-6}
[[ $ffi =~ ^[0-9]+$ && $ipc =~ ^[0-9]+$ && $ffi != "$ipc" &&
   $rounds =~ ^[1-9][0-9]*$ && $((rounds % 2)) == 0 ]] || exit 2
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
seed=$(date +%s)-$$

request() {
  local port=$1 hit=$2
  curl --noproxy '*' --fail-with-body -sS --max-time 180 \
    -H 'Content-Type: application/json' --data-binary "@$dir/request" \
    -w '\n%{time_total}\n' "http://127.0.0.1:$port/v1/systemone" |
    jq -ecs --argjson hit "$hit" --argjson count "$count" '
      .[0] as $r |
      if ($r.timing.state_cached != $hit or ($r.answers|length) != $count or
          ($r.timing.forward_ms|type) != "number" or ($r.usage.input_tokens|type) != "number")
      then error("wrong cache state or incomplete reply: \($r)")
      else {ms: (.[1]*1000), gpu: $r.timing.forward_ms, tokens: $r.usage.input_tokens,
            answers: ($r.answers | to_entries | map([.key, .value.noul]))} end'
}

compare() {
  local words=$1 count=$2 round port hit
  for ((round=0;round<=rounds;round++)); do
    jq -cn --arg id "$seed-$count-$words-$round" --argjson words "$words" --argjson count "$count" '
      {state: ("Batch " + $id + "\n" + ([range($words) | "Order \(.) was late."] | join(" "))),
       questions: ([range($count) | {key: "q\(.)", value: {type:"noul",
        instructions: "Does the text say that order \(.) was late?"}}] | from_entries)}' > "$dir/request"
    if (( round % 2 )); then order=("$ffi" "$ipc"); else order=("$ipc" "$ffi"); fi
    for hit in false true; do
      for port in "${order[@]}"; do
        request "$port" "$hit" > "$dir/$port"
      done
      jq -ecs --argjson hit "$hit" --argjson round "$round" '
        .[0] as $a | .[1] as $b |
        if $a.tokens != $b.tokens or ($a.answers|map(first)) != ($b.answers|map(first))
        then error("token counts or answer order differ")
        else
          [range($a.answers|length) | ($a.answers[.][1] - $b.answers[.][1]) | fabs] as $gaps |
          if ($gaps | max) > 0.000001 then error("probability mismatch: \($gaps)")
          else {hit:$hit, round:$round, tokens:$a.tokens, ffi:$a.ms, ipc:$b.ms, gap:($gaps|max),
                ffi_forward:$a.gpu, ipc_forward:$b.gpu,
                overhead:(($b.ms - $b.gpu) - ($a.ms - $a.gpu))} end
        end' "$dir/$ffi" "$dir/$ipc"
    done
  done | jq -cs --argjson count "$count" --argjson rounds "$rounds" '
    def med: sort | length as $n | (.[($n/2)-1]+.[($n/2)])/2;
    def ms: (.*1000|round)/1000;
    if length != (2*($rounds+1)) then error("incomplete trials") else
    map(select(.round>0)) | group_by(.hit)[] |
    {questions:$count, cached:.[0].hit, pairs:length, tokens:map(.tokens)|max,
     ffi_ms:(map(.ffi)|med|ms), ipc_ms:(map(.ipc)|med|ms),
     paired_pct:(map((.ipc/.ffi-1)*100)|med|ms),
     ffi_forward_ms:(map(.ffi_forward)|med|ms), ipc_forward_ms:(map(.ipc_forward)|med|ms),
     extra_outside_forward_ms:(map(.overhead)|med|ms), max_delta:(map(.gap)|max)} end'
}

compare 1 1
compare 320 1
compare 40 8
