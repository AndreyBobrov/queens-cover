#!/bin/bash
# obman.sh программа : настоящие накрытия (сплошные, не больше двух дыр) закрываться не должны; порчи 7-11 обязаны закрывать лишнее
p=${1:-./rmera}; for k in 3500 9000 40000; do for L in 4 0; do echo -n "k=$k l=$L "; KRAJ=14 OBMAN=$k $p осн $k $L 4 1500 4 0 1 | tail -3; done; done; for a in "3 3 5" "7 7 9" "12 12 14"; do set -- $a; echo -n "скопление $a "; KRAJ=14 OBMAN=5 $p скоп 3500 4 4 388 3 $1 $2 $3 | tail -2; done
echo "порчи:"; for c in 6 7 8 9 10 11; do echo -n "PORCHA=$c "; PORCHA=$c KRAJ=14 OBMAN=7 $p осн 3500 4 4 1500 4 0 1 | tail -1; done; for c in 3 4 5 7; do echo -n "KPOR=$c "; KPOR=$c KRAJ=14 OBMAN=7 $p скоп 3500 4 4 388 3 7 7 9 | tail -1; done; echo -n "с КР: "; KRAJ=31 OBMAN=7 $p осн 9000 4 4 1500 3 0 1 | tail -1
