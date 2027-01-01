#!/bin/bash
# Переносы и поля прямым счётом, потом порчи исходника: 15 сдвиг вниз без поля слева, 16 сдвиг вверх без поля справа, 17 сдвиг вверх без +d, 18 поля цепочки ноль, 19 цена шага без R
D=$(mktemp -d); r(){ cp *.h *.cpp $D/; [ -n "$1" ] && { sed -i "$1" $D/razbor_m.cpp; cmp -s razbor_m.cpp $D/razbor_m.cpp && echo "не вписалась"; }; g++ -O3 -march=native -std=c++17 -w -o $D/r $D/test_okno.cpp; PRAV=22 KRAJ=0 PAM=0 $D/r ${2:-2} ${3:-5}; }
r "" 1 ${1:-10}; echo -n "15 "; r 's#l=L_\[a+d\]+d,#l=L_[a+d],#'; echo -n "16 "; r 's#q=QB\[i\]+d; l=l>l2#q=QB[i]; l=l>l2#'; echo -n "17 "; r 's#vv=sh?d+e:s.su\[i\]#vv=sh?e:s.su[i]#'; echo -n "18 "; r 's#L1=Y.cL;Q1=Y.cP;#L1=0;Q1=0;#'; echo -n "19 "; r 's#e=s.N\[x\]+R_\[p\],d=T_#e=s.N[x],d=T_#'; rm -rf $D
