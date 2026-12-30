# History of the search
These programs solved the boards before 27 December 2026. The search as it works now is described in [README.md](../README.md).

**An extra symmetry** (`povorot.py`, `sborka.cpp`, `skachki90.cpp`). Outside a knot the placement can also be symmetric under a turn by 90°, which halves the number of objects. This gave 17 of the boards, up to 721, before the search in step 4 existed. On the graphics card (`karta90.cpp`) it was slower than the ordinary search in our tests up to 833, so it is not used at present. It needs a special knot; a chain of odd diagonal numbers from A to B can close on its own only if A² + B² = 2 mod 16.

**Two parts instead of one** (`src/chasti.cpp`). A pair always joins diagonal numbers of one parity, so every placement splits into odd pairs (about 79%) and even pairs (about 21%), and the even pairs reach only the rows near the centre. The search now places the odd pairs first: they must fill the far rows exactly but may leave gaps near the centre, in the amount the even pairs can usually take. The even pairs then fill the gaps, a small problem of its own. In our test the second part could always be completed (24 of 24 runs on fixed leftovers at n = 673 and 24 of 24 at n = 801, each in at most 0.26 s). This removes about a third of the exact conditions from the hard part.

Seconds of one processor thread per finished placement, rough figures from small samples:

| n | search in one piece | two parts |
|---:|---:|---:|
| 601 | 48 | 2 |
| 673 | about 190 | 5.5 |
| 801 | none found in tests | about 80 |

**Three stages** (`src/chasti_peel.cpp`, written by Gemini). The odd pairs are split once more: about 32% of the odd labels, a random half of those around 0.8k, are held back. Stage 1 places the other odd pairs, which leaves only about a quarter of the exact conditions. Before going on, the program tests in about a millisecond whether the leftover can still be completed, and drops most leftovers. Stage 2 places the held-back pairs, with an exact search over one or two exchanges when few violations remain; stage 3 places the even pairs. An earlier split of ours by the parity of the larger magnitude had failed, and we had wrongly blamed a lack of freedom.

Paired runs at the same time on the same instances, 6 threads each, our own check with new seeds; seconds of one thread per solution:

| n | two parts | three stages |
|---:|---:|---:|
| 673 | 4.3 (28 solutions) | 1.0 (116) |
| 801 | 43 (10, measured earlier) | 5.5 (65) |
| 901 | about 240 (only 2) | 10.7 (45) |

In Gemini's paired runs from 601 to 901 the time doubled about every 79 steps of n, against 37 to 40 for the search in two parts.

**Which boards are easy?** Look at the multipliers of the rows in the fractional solution. The five solved boards we looked at (785, 805, 861, 885, 905) each have a start whose multipliers span 27 to 48 units; two boards that resisted, 769 and 781, had none below 78 among the starts tried. Cores of eight queens gave 781 a start with 62, and the board was solved; for 769 nothing below 225 was found. `pravilo.py` now tries the starts with the smallest span first. The span is a guide, not a guarantee: 813 has a start with 23 and still resisted 24 runs of `chasti_peel`, while 821 (67), 837 (73) and 873 (73) were solved on the graphics card, as was 813 in the end. The boards that still failed (761, 769, 793, 853) had no start below 89; the general recipe above gave them better ones.

**Three stages on the graphics card** (`src/karta3.cpp`). The card runs stage 1 for 24 different splits at once and writes down every leftover without stopping. Processor threads test the leftovers and prepare new splits. The good ones go back to the card for stage 2, two chains each, 96 chains at once; a chain that is one exchange away from a solution takes it at once. The processor adds the even pairs and does stage 2 itself when leftovers pile up. The test (`src/ostatok.h`) solves the same entropy equations as before with fewer unknowns and a good start, and gives up a hopeless leftover at once: about twice as fast as the old one on our samples, and it lost none of the good ones. For every solution up to 20 different endings are made, because the pairs of a solution cannot always be turned into queens (with a core of eight queens, by our estimate, three times in four they cannot). Unlike the older card programs it is not limited to n <= 1021.

| instance | time | 12 threads, `chasti_peel` | stage 1 on the card, 10 threads | stages 1 and 2 on the card, 10 threads |
|---|---:|---:|---:|---:|
| 801 | 9 s | not measured | 40 solutions | 68 |
| 901 | 2 x 14 s | 11 in 22 s | 29 and 20 | 56 and 41 |

Boards 821 and 873, which every earlier search had failed on, took 6 and 15 seconds; 813 and 837 followed. Build: `g++ -Ofast -march=native -std=c++17 -pthread -o build/karta3 src/karta3.cpp -lEGL -lOpenGL`; the fast estimate of the starts: `g++ -Ofast -march=native -std=c++17 -o build/ocenka2 src/ocenka2.cpp` and `g++ -Ofast -march=native -std=c++17 -pthread -o build/linii src/linii.cpp`. `pravilo.py` uses both by itself when they are built.

**The same three stages, faster on tight boards** (`src/karta4.cpp`, written by Gemini to our specification, 26-27 December 2026). Unlikely pairs are penalised instead of forbidden in stage 1; the labels put aside lie around the middle of their range; stage 2 starts from multipliers half as large, runs longer, and takes the leftovers with the smallest span first; the even pairs get a fractional solution of their own; the shader fits into 32 KB of shared memory. We tested it on four boards its author had not been told about, two seeds of 50 seconds each, both programs in turn: 1049 58 solutions against 23, 1117 36 against 0, 1145 68 against 11, 1185 38 against 9. Results vary a lot from seed to seed. `pravilo.py` uses it when it is built: `g++ -Ofast -march=native -std=c++17 -pthread -o build/karta4 src/karta4.cpp -lEGL -lOpenGL`; `CARD4=0` returns to `karta3`.

**A quick sieve for the leftovers** (`src/otsev.h`, 27 December 2026). Over 99% of the leftovers of stage 1 cannot be completed, and the full test spent most of the processor time on them. Now one matrix serves a whole split, cheap descent steps on the dual function prove a leftover impossible, and each proof also rejects other leftovers of the same split. It is 5 to 8 times faster and loses none of the good ones.

**NVIDIA cards** (`src/karta_cuda.cu`, 27 December 2026). The same card program for CUDA, with the rest of the code unchanged. It gives the same pairs as the OpenGL version, both on an RTX 2080 Ti and played on the processor by a small stand-in (`src/cuda_na_cpu.h`). On the RTX 2080 Ti stage 1 is 8 times and the completion of leftovers 6 times faster than on the laptop's Radeon 680M. `src/proverka_gpu.cu` tests whether a rented card is healthy. `src/sobrat.sh` builds everything for the card it finds, `src/arenda.sh` also checks and measures.

**Long work on a few leftovers** (`src/dostroyka.cpp`, `src/starye/upornye.py`; `CARD=96` lets the graphics card do it, which helps only if the card is not already busy with the first stage). Do the good leftovers that stage 2 gives up have a solution at all? On two boards most of those we tried do: given up to 28 seconds each, 18 of 24 leftovers of board 1121 were completed, and 6 of 12 of board 1173 in up to 45 seconds. So for stubborn boards the card collects leftovers for 25 seconds, and then all processor threads work for 40 seconds on the 24 leftovers with the smallest span. Board 1009, on which `karta4` alone had failed, was solved this way. Later the settings were tuned and the two parts made to run at the same time (`src/noch.py`, for long runs over many boards). Boards 1109, 1113, 1153, 1161, 1169 and 1201 were solved at this stage. A complete solution gives queens only when its paths join the right ends, once in 4 to 8 times on these boards, so starts with few loose ends are preferred and many solutions are taken from one leftover. Usage: `python3 src/starye/upornye.py 1009 25 40 4 1`; build: `g++ -Ofast -march=native -std=c++17 -include array -include cmath -pthread -o build/dostroyka src/dostroyka.cpp`.

**Graphics card** (`src/karta.cpp`, optional). The same search as an OpenGL 4.5 compute shader. One chain is served by a group of 256 invocations, and its price table lives in the card's fast shared memory. On an integrated Radeon 680M the card alone makes about 1.9 times as many moves per second as 12 processor threads (Ryzen 7 7735HS) at n = 401 and about the same number at 601 and 673. Card and processor together give about 1.7 times the processor alone at 673. If the program is built, `pravilo.py` uses it by itself (`CARD=0` turns it off). `src/karta2.cpp` (replaced by `karta3.cpp` above when both are built) does the same for the two-part search: the card places the odd pairs, the processor completes them. Alone it finished a placement in about 0.5 s on average at n = 601 and about 16 s at n = 801 (4 successes in 64 s), roughly the work of four to six processor threads. Build: `g++ -O3 -march=native -std=c++17 -o build/karta src/karta.cpp -lEGL -lOpenGL`, and the same for `karta2`. Both handle boards up to n = 1021.
