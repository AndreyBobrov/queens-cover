#!/bin/bash
# Вторая программа, k = 800: пересчёт КАЖДОГО закрытия (обычный PROV=1 смотрит каждое второе), задания из zadachi800.txt (деление|аргументы).
# Запуск: ./vse_zakrytiya.sh 11   (число процессов). Ответы в папке vse/.
cd "$(dirname "$0")"; g++ -O3 -march=native -std=c++17 -w -o rvse razbor_m_vse.cpp || exit 1
rm -rf vse; mkdir vse; i=0; while IFS='|' read d a; do i=$((i+1)); echo "$i $d $a"; done < zadachi800.txt | xargs -P ${1:-4} -I{} sh -c 'set -- {}; n=$1; d=$2; shift 2; [ "$d" = "-" ] || export DELENIE=$d; PROV=1 ./rvse "$@" > vse/$n.txt 2> vse/$n.err'
echo "заданий закрыто: $(grep -l '^ok' vse/*.txt | wc -l) из $(wc -l < zadachi800.txt); незаконных: $(grep -ho 'НЕЗАКОННЫХ [0-9]*' vse/*.txt | awk '{s+=$2}END{print s+0}')"
cat vse/*.err | sort -u
