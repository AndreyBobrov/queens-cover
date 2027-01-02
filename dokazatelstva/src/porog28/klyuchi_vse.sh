#!/bin/bash
# klyuchi_vse.sh ПАПКА_ЖУРНАЛОВ ПРОЦЕССОВ СЕК_НА_ПРОЦЕСС: собрать все цены леммы 33 из журналов первой программы (PROV2=1 KLYUCHI=1) и проверить каждую линейной задачей. Проверено всё, только если в каждой строке «ключей N из N».
cd "$(dirname "$0")"; T=$(mktemp -d); g++ -O3 -march=native -std=c++17 -w -o $T/c cena_lp.cpp || exit 1
cat "$1"/*.txt | tr -d '\000' | grep -a '^KL ' | LC_ALL=C sort -u > $T/kl; echo "разных ключей $(wc -l < $T/kl), из них с d > 40: $(awk '$3>40' $T/kl | wc -l)"
for i in $(seq 0 $(($2-1))); do $T/c $T/kl $3 1 1 91 $i $2 | head -2 > $T/o$i & done; wait; cat $T/o*; rm -r $T
