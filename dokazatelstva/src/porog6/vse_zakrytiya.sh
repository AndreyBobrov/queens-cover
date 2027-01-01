#!/bin/bash
# Вторая программа, k = 1500: пересчёт КАЖДОГО закрытия (обычный PROV=1 смотрит каждое второе), 236 заданий из zadachi.txt. Спорные наборы печатаются и идут в точный пересчёт test_spor.
# Запуск: ./vse_zakrytiya.sh 9   (число процессов). Ответы в папке vse/.
cd "$(dirname "$0")"; F="g++ -O3 -march=native -std=c++17 -w"; $F -o rvse razbor_m_vse.cpp && $F -o test_spor test_spor.cpp || exit 1
rm -rf vse; mkdir vse; i=0; while IFS='|' read d a; do i=$((i+1)); echo "$i $a"; done < zadachi.txt | xargs -P ${1:-4} -I{} sh -c 'set -- {}; n=$1; shift; L7P=1 PROV=1 ./rvse "$@" > vse/$n.txt 2> vse/$n.err'
echo "заданий закрыто: $(grep -l '^ok' vse/*.txt | wc -l) из $(wc -l < zadachi.txt)"
cat vse/*.err | sort -u | while read _ vid K L S _ rest; do L7P=1 PROV=1 ./test_spor $K $L $S 1050 "${rest%% zak*}"; done
