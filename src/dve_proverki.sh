#!/bin/bash
# both independent checks (check.py and proverka2) for the placement files given; prints a line per board, exit code 1 if any fails
cd "$(dirname "$0")/.." || exit 2; bad=0
for f in "$@"; do n=$(basename "$f" | sed 's/q\([0-9]*\)_.*/\1/')
 a=$(python3 check.py "$f" | tail -1); b=$(python3 -c "
import json,sys
for x,y in json.load(open(sys.argv[1]))['queens']: print(x,y)" "$f" | build/proverka2 "$n")
 if [[ "$a" == "n=$n "*" OK" && "$b" == "n=$n "*" OK" ]]; then echo "$n both OK | $b"; else echo "$n FAILED | $a | $b"; bad=1; fi; done; exit $bad
