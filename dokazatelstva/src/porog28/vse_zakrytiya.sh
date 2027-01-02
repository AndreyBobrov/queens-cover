#!/bin/bash
# Вторая программа, k = 700: пересчёт КАЖДОГО закрытия (обычный PROV=1 смотрит цены через две, память через одно), задания из zadachi700.txt (деление|SNIZ|аргументы; SNIZ это sigma нижней строки скопления по лемме 15 во втором проходе, «-» нет).
# Запуск: ./vse_zakrytiya.sh 11   (число процессов). Ответы в папке vse/. Закрытия, которые не повторила дополнительная выборочная проверка (точное замыкание), пересчитываются ещё раз усиленно, папка us/.
cd "$(dirname "$0")"; G="nice g++ -O3 -march=native -std=c++17 -w"; $G -o rvse razbor_m_vse.cpp && $G -o rprov razbor_m_prov.cpp || exit 1
rm -rf vse us; mkdir vse us; i=0; while IFS='|' read d z a; do i=$((i+1)); echo "$i $d $z $a"; done < zadachi700.txt > vse/spisok
xargs -P ${1:-4} -I{} sh -c 'set -- {}; n=$1; d=$2; z=$3; shift 3; [ "$d" = "-" ] || export DELENIE=$d; [ "$z" = "-" ] || export SNIZ=$z; PROV=1 nice -n 19 ./rvse "$@" > vse/$n.txt 2> vse/$n.err' < vse/spisok
for n in $(grep -lE 'не повторено [1-9]' vse/*.txt | sed 's#vse/##;s#.txt##'); do grep "^$n " vse/spisok; done | xargs -r -P ${1:-4} -I{} sh -c 'set -- {}; n=$1; d=$2; z=$3; shift 3; [ "$d" = "-" ] || export DELENIE=$d; [ "$z" = "-" ] || export SNIZ=$z; PROV=1 nice -n 19 ./rprov "$@" > us/$n.txt 2> us/$n.err'
echo "заданий закрыто: $(grep -l '^ok' vse/*.txt | wc -l) из $(wc -l < zadachi700.txt); незаконных: $(cat vse/*.txt us/*.txt | grep -ao 'НЕЗАКОННЫХ [0-9]*' | awk '{s+=$2}END{print s+0}'); не повторила выборка: $(grep -aho 'не повторено [0-9]*' vse/*.txt | awk '{s+=$3}END{print s+0}'), из них усиленно не повторено: $(cat us/*.txt 2>/dev/null | grep -ao 'не повторено [0-9]*' | awk '{s+=$3}END{print s+0}')"
cat vse/*.err | sort -u | head; echo konec
