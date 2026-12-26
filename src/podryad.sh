#!/bin/sh
# Boards one after another, several rounds with different seeds; solved boards are skipped. usage: podryad.sh "n n ..." rounds seconds threads T
cd "$(dirname "$0")/.."
for r in $(seq 1 $2); do for n in $1; do
  ls rezultaty/q${n}_*.json >/dev/null 2>&1 && continue
  PARTS=36 PAIRS=8 python3 src/povorot.py $n 4 $3 $4 1 $5 $4 $r >> zhurnal/podryad_$n.log 2>&1
done; done
