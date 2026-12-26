#!/bin/bash
# Same prompt, different pixels. These fixtures are solid red PNG and blue WebP.
set -euo pipefail
port=${1:-11538}
[[ $port =~ ^[0-9]+$ ]] || exit 2
url=http://127.0.0.1:$port/v1/systemone
red='data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAEcAAABHCAIAAADa0s1IAAAAhklEQVR4nN3OAQ0AMAjAsH3+PXMVhGRV0DcESZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZEUSZHXgRUf01wBjbx2BxEAAAAASUVORK5CYII='
blue='data:image/webp;base64,UklGRiIAAABXRUJQVlA4TBUAAAAvRoARAAcQ0f/+B4CE8H++FNH/tA8A'
state="Compare the images. Trial $$-$(date +%s)"
ask() {
  local want=$1 cached=$2
  shift 2
  jq -cn --arg state "$state" --args '{state:$state,images:$ARGS.positional,questions:{first:{type:"choice",instructions:"What color is the first image?",criteria:{red:null,blue:null,green:null}}}}' "$@" |
    curl -q --noproxy '*' --max-time 120 -fsS -H 'Content-Type: application/json' --data-binary @- "$url" |
    jq -e --arg want "$want" --argjson count "$#" --argjson hit "$cached" '
      if .answers.first.choice == $want and .usage.image_count == $count and .timing.state_cached == $hit
      then {color:.answers.first.choice, count:.usage.image_count, cached:.timing.state_cached}
      else error(tostring) end'
}
ask red false "$red"
ask blue false "$blue"
ask blue true "$blue"
ask red false "$red" "$blue"
ask blue false "$blue" "$red"
for invalid in '["data:image/png;base64,AAAA"]' '["https://example.invalid/p.png"]' '["data:image/png;base64,AA==\ndata:image/png;base64,AA=="]' '[1]' '"wrong"' "[\"$red\",\"$red\",\"$red\",\"$red\",\"$red\"]"; do
  code=$(jq -cn --argjson images "$invalid" '{state:"OK",images:$images,questions:{ok:{type:"noul",instructions:"Is it OK?"}}}' |
    curl -q --noproxy '*' --max-time 15 -sS -H 'Content-Type: application/json' --data-binary @- -o /dev/null -w '%{http_code}' "$url")
  [[ $code == 422 ]] || { echo "Invalid image returned $code" >&2; exit 1; }
done
echo 'PASS image boundary'
