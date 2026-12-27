#!/bin/bash
# a rented machine with an NVIDIA card: build, compare with the results of the OpenGL version, measure.   usage: arenda.sh [seconds per measurement=15]
cd "$(dirname "$0")/.." || exit 2; S=${1:-15}; T=$(nproc); echo "threads $T, memory $(free -g | awk '/Mem/{print $2}') GB"; nvidia-smi --query-gpu=name,memory.total,driver_version --format=csv,noheader 2>/dev/null; src/sobrat.sh $2 || exit 1
echo "== the same states, the same result?"; ok=1
for z in "1 501 800" "1 1101 800" "1 1765 400" "2 1121 2000"; do set -- $z; f=zamer/karta/etap$1_$2; LS1=256 LS2=128 build/proba_karty $f.bin $1 $3 2>/tmp/err | sort > /tmp/out; c=$(comm -12 /tmp/out <(sort $f.txt) | wc -l); n=$(wc -l < $f.txt); echo "stage $1 board $2: $c of $n lines agree | $(tail -1 /tmp/err)"; [ $c = 0 ] && ok=0; done
d=$(for r in 1 2 3 4 5 6 7 8; do LS1=256 build/proba_karty zamer/karta/etap1_1765.bin 1 100 2>/dev/null | sort | md5sum; done | sort -u | wc -l); echo "8 repeats of the same work: $d different answer(s)"; [ $d = 1 ] || ok=0     # more than one: the card or the program is unsound
[ $ok = 1 ] || { echo "A TEST FAILED COMPLETELY, no measurements"; exit 1; }     # a rounded logarithm may part some chains, never all of them
echo "== stage 1 and the sieve (laptop, Radeon 680M: 1329 7.3e5 moves/s, 1765 4.6e5)"
for n in 1329 1765; do for c in ${CHAINS_LIST:-68 136}; do echo "board $n, $c chains: $(MORE=1 SBOR=2 build/karta4 7 $S $c 800 $((T-1)) < zamer/karta/doska_$n.txt 2>&1 >/dev/null | tail -1)"; done; done
echo "== completing leftovers of 1121 (laptop: card 3.7 M moves/s, 12 threads 2.4)"
for c in ${CARD_LIST:-128 256 512}; do echo "$c chains: $(TUNE=1 CARD=$c build/dostroyka zamer/karta/ostatki_1121.txt $S 0 24 400000 .45 .80 .025 5 2>&1 | grep '^card' | sed 's/| threads.*//')"; done
