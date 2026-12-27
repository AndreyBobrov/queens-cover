#!/bin/bash
# builds the programs that the search needs (noch.py, pravilo.py, chetyre.py, ugol.py, tri.py). The card: CUDA if nvcc is there, else OpenGL; or say it: sobrat.sh cuda | gl | emu (emu: no card, for tests, very slow)
cd "$(dirname "$0")/.." || exit 2; mkdir -p build; F="-Ofast -march=native -std=c++17 -include array -include cmath -pthread"; export PATH=$PATH:/usr/local/cuda/bin
K=${1:-$(command -v nvcc >/dev/null && echo cuda || echo gl)}; echo "card: $K"; J=()
for p in linii mesta ocenka ocenka2 otzhig2 proverka2 uzly zapret skachki2 chasti chasti_peel chetnye skolko perebor_ostatka yadro_mc; do g++ $F -o build/$p src/$p.cpp & J+=($!); done
case $K in
 cuda) nvcc -O3 -std=c++17 -use_fast_math -arch=native -c src/karta_cuda.cu -o build/karta_cuda.o || nvcc -O3 -std=c++17 -use_fast_math -c src/karta_cuda.cu -o build/karta_cuda.o || exit 1; nvcc -O3 -std=c++17 -use_fast_math -c src/karta_perebor.cu -o build/karta_perebor.o || exit 1; D=-DCUDA; L="build/karta_cuda.o build/karta_perebor.o"; LD="nvcc -std=c++17";;
 emu) g++ $F -DEMU -x c++ -c src/karta_cuda.cu -o build/karta_cuda.o || exit 1; D="-DCUDA -DNOPEREBOR"; L="build/karta_cuda.o"; LD="g++ -pthread";;
 gl) D=; L="-lEGL -lOpenGL"; LD="g++ -pthread";;
esac
for p in karta4 dostroyka proba_karty; do (g++ $F $D -c src/$p.cpp -o build/$p.o && $LD -o build/$p.new build/$p.o $L && mv build/$p.new build/$p && rm build/$p.o) & J+=($!); done
bad=0; for j in "${J[@]}"; do wait $j || bad=1; done; [ $bad = 0 ] && echo "built" || { echo "BUILD FAILED"; exit 1; }
