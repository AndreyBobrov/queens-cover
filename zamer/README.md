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

\* measured by Gemini, the rest by us. The last four come from tight starts, and a solution there would be news.
