# Benchmark for the last step
The hard part of a board is a matching problem, and this folder lets you compare your own search with ours on fixed instances.

**Problem.** Given difference labels U and sum labels V (equally many), find a bijection between them so that u and v have the same parity and the numbers (u+v)/2 and |u-v|/2, taken over all pairs, give every m from 1 to k = (n-1)/4 exactly twice, less what the list A already uses.

**Instances** `zadachi/z<n>.txt`: `r U_1..U_r V_1..V_r a A_1..A_a c`, then c plausible pairs `u v`, then k multipliers of the magnitudes and k mean uses by even pairs. The last three blocks come from the fractional solution and are only hints. `z<n>.json` holds the core, from which a full placement is built.

**Run** (from this folder, with the programs built as in the main README):
```sh
python3 zamer.py 801 60 6 1 -- ../build/chasti_peel SEED SEC
```
Arguments: board, seconds, threads, first seed. Your program reads the instance on stdin and prints `FOUND`, the pairs `u v` one per line, and an empty line. Every solution is checked exactly.

**Results so far**, thread-seconds per solution on a Ryzen 7 7735HS, 6 threads per program, two programs at the same time (number of solutions in brackets):

| instance | chasti (two parts) | chasti_peel (three stages) |
|---|---:|---:|
| z601 | 2.45 (61)* | 0.70 (214)* |
| z673 | 4.28 (28) | 1.03 (116) |
| z801 | 43 (10), measured separately | 5.54 (65) |
| z901 | 240 (2) | 10.7 (45) |
| z761, z873, z889, z1001 | none* | none* |

With the graphics card (Radeon 680M) and 10 threads, `MORE=1 ../build/karta3 SEED SEC 24 800 10 < zadachi/z901.txt` found 57, 65 and 67 solutions of z901 in 22 s each (12 threads of chasti_peel: 11), and 100 and 141 of z801. It also solved z873: 2 solutions in 16 s and 2 more in 45 s. z761, z889 and z1001 gave none in 16 s. (These are figures of the first version of karta3, with stage 2 on the processor; with both stages on the card it finds 1.7 to 2 times as many.)

\* measured by Gemini, the rest by us. The last four come from tight starts; a solution of z761, z889 or z1001 would be news.
