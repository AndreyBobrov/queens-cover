#!/bin/bash
# vse.sh l sigma c: основной разбор одного случая с таблицей скоплений tabl_l_s.txt. Без аргументов: все шесть случаев сразу.
cd "$(dirname "$0")"; export SROK=${SROK:-110}
[ $# = 0 ] && { for x in "0 4 0.395" "1 4 0.44" "3 4 0.558" "4 4 0.603" "0 6 0.44" "2 5 0.4985"; do echo $x; done | xargs -P 6 -L 1 bash "$0"; exit; }
./razbor2 osn $1 $2 $3 3 0 1 0 $(cat tabl_$1_$2.txt) > osn_$1_$2.txt; k=$?
echo "($1,$2) c=$3: $([ $k = 0 ] && echo закрыто || echo "НЕТ (код $k)")"
