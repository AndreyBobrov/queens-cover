#!/bin/bash
# Порог 2801, первая программа razbor_u.cpp, k0 = 700: весь счёт с пересчётом каждого закрытия (PROV2=1) и выпиской цен леммы 33 (KLYUCHI=1).
# ./schet700.sh ПРОЦЕССОВ. Прервать и продолжить можно: готовое в папке f700 не повторяется (после обрыва удалить f700/*.lock). Потом полнота счёта и проверка всех выписанных цен.
cd "$(dirname "$0")"; P=${1:-4}; T="1 45 2 130 3 185 4 270 5 395 6 560"; mkdir -p sk700
g++ -O3 -march=native -std=c++17 -w -DNMAX=44 -o razbor_u razbor_u.cpp || exit 1
export UL=80 GR=40 POPYT=12 LAM=0 LIMO=1000 PROBO=300 LIMF=1000 DIJ=0 KRAJ=7 NP2=0 KLYUCHI=1 PROV2=1
for c in "2 4" "3 3"; do for m in "1 45" "2 130" "3 185" "4 270" "5 395" "6 560"; do echo "$c $m"; done; done | xargs -P $P -I{} sh -c 'set -- {}; K=700 MARG=220 XM=200 VV=160 ZAP1=65536 BMAX=3000000 SROK=3000 ./razbor_u skop $1 $2 0.6 $3 $4 -1 80 | tr -d "\000" > sk700/sk_$1$2_$3.txt'
BIN=razbor_u python3 lestnica.py 700 619 "$T" f700 $P 3600 PROV2
python3 polnota.py 700 619 "$T" f700 sk700
mkdir -p vse; cp f700/*.txt sk700/*.txt vse/; bash klyuchi_vse.sh "$PWD/vse" $P 9000 | grep -v "по d"
