#!/bin/bash
# skopy.sh: все 30 скоплений из таблиц tabl_l_s.txt, каждое ниже и выше высоты 38900. Последняя строка: сколько закрыто.
# У (0,4) m = 1 нужно более глубокое начальное деление (последний аргумент 4), иначе не хватает времени.
cd "$(dirname "$0")"; export SROK=${SROK:-110} DALN=45
odno(){ if ./razbor2 skop "$@" > /dev/null; then echo "закрыто $*"; else echo "НЕТ (код $?) $*"; fi; }; export -f odno
for x in "0 4 0.395" "1 4 0.44" "3 4 0.558" "4 4 0.603" "0 6 0.44" "2 5 0.4985"; do set -- $x
  while read m A B; do g=2; [ "$1 $2 $m" = "0 4 1" ] && g=4; echo "$1 $2 $3 $m $A 38900 1000 $g"; echo "$1 $2 $3 $m 38900 -1"; done < tabl_$1_$2.txt
done > skopy_spisok.txt
xargs -P ${POTOKOV:-6} -L 1 bash -c 'odno "$@"' _ < skopy_spisok.txt | tee skopy_itog.txt
echo "закрыто $(grep -c ^закрыто skopy_itog.txt) из $(wc -l < skopy_spisok.txt)"
