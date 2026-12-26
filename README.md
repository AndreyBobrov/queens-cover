# Covering a chessboard with queens
[Русская версия](README.ru.md)

How few queens can occupy or attack every square of an n×n board? For n = 4k+1 at least (n+1)/2 are needed (Weakley). **On which boards is (n+1)/2 enough, and is there one method that finds the placements?** Each board is a separate task, and an answer can be checked in seconds, so anyone can join, with or without an AI agent.

## Results so far
Placements of (n+1)/2 queens, which is optimal, for 39 boards. Thirty-six have n = 4k+1:

**205, 209, 217, 241, 245, 249, 253, 257, 261, 265, 269, 273, 277, 281, 285, 289, 293, 297, 305, 317, 337, 349, 365, 369, 377, 389, 401, 417, 421, 429, 509, 521, 561, 569, 593, 721** (files in [rezultaty](rezultaty))

The other three are **211**, **223** and **295**, see the section on n = 4k+3. Together with earlier work by others, **every board n = 4k+1 up to 300 is now covered**; the first open one is 301. See [BOARDS.md](BOARDS.md) for the status up to 500 and the larger boards.

We did not find these 39 orders in the sources listed below or in web searches on 25-26 December 2026. If you know an earlier placement, please open an issue and it will be credited. Every placement was checked on all squares by two separate programs. Nothing here has been peer reviewed.

The other files in `rezultaty/` are boards that were already known; they served as tests.

## Method
Use coordinates centred on the board and halved, so rows and columns run from -k to k. One queen stands in the centre and every row and column is used once. The number of queens leaves room for exactly four diagonals beyond the required ones.

1. **Symmetric pairs** (an approach used by Davies). If all other queens form pairs symmetric about the centre, the sum-of-squares identity needs a certain number R, fixed by the board and the choice of diagonals, to be a sum of two squares, R = a² + b². For some boards, 205 and 209 among them, no choice works.
2. **Knots.** Let a few queens break the symmetry. With four queens at (p,a), (q,b), (-p,-b), (-q,-a), where a+b = p+q = P, the condition relaxes to R = 2P² + (a-q)² + (a-p)². Some boards, such as 217 and 241, still have no suitable knot of four, but have knots of six or eight. Each type of knot is a small system of linear equations, so `uzly.cpp` lists them all in under a second per board.
   The centre queen is a convenience, not a necessity. Board 265 resisted until we dropped it: its 133 queens leave the centre empty (`bez_centra.py`).
3. **Ranking.** `ocenka.cpp` estimates how many completions a knot has, using maximum entropy. All the symmetric placements found before the estimate existed (16 boards from 153 to 305) lie in cases it rates as possible.
4. **Search.** `otzhig2.cpp` fills in the symmetric pairs at a constant temperature and learns a correction for each row that is hard to fill.

5. **Quarter turns** (`povorot.py`, new). Outside a small knot the placement can also be symmetric under a turn by 90°. A half-turn symmetric placement is a bijection from difference diagonals to sum diagonals, and four queens that a quarter turn permutes are simply two diagonal numbers that swap. The rest of the board becomes a pairing problem with half as many objects. On board 305 a success took about 6 s instead of about 140 s (small samples).
6. **Assembling the knot** (`sborka.cpp`, new). The knot is a core of four queens that carries the four excess diagonals (not needed if the line set is symmetric), short chains of diagonal numbers and closing cycles. Even and odd numbers meet only through the rows they use, so we list half-knots of each parity with at most four loose ends and join halves whose loose ends agree. A chain of odd numbers from A to B can close without the other half only if A² + B² = 2 mod 16; on many boards this fails, which is why joining is needed.

7. **Search without rejected moves** (`skachki90.cpp`, new). Near the end 99.9% of random exchanges are rejected. This version keeps the price of every exchange in a table and always moves. It visits 8 to 30 times as many different near-solutions per second as the previous search. The larger the board, the lower the temperature it needs (0.7 near 500, 0.6 near 720).

Steps 5 to 7 gave boards **317, 337, 349, 365, 369, 377, 389, 401, 417, 421, 429, 509, 521, 561, 569, 593 and 721**. Once a good knot was known, each took under a minute on one core, some under two seconds. Size matters less than room: the estimated entropy per remaining object. In our runs boards with at least about 0.6 were usually solved quickly, while 309, smaller but tighter, is still open.

**How far does this reach?** The largest board solved so far is 721. Symmetric line sets with room to spare exist well beyond it (965, 1029, 1129, 1229 and others), and usable knots were found for 773, 813 and 833. There the search is the limit: 12 cores for five to seven minutes per board brought no placement. The number of near-solutions that must be visited seems to grow quickly with the size. This is a limit of our search, not evidence that placements do not exist.

What is a proof and what is not: the placements are fully checked. The estimate in step 3 is a heuristic and does not prove that a placement is impossible.

**Correction, 26 December 2026.** An earlier version said that our tests rejected every set of diagonals on boards 245 and 265. That was wrong: the arithmetic filter looked at only part of the board. With the filter repaired neither board is excluded, and a placement for 245 was found with the method above.

## How far can this go for n = 4k+1?
`granica.py` counts the sets of excess diagonals that still admit a fractional solution (even rows and columns occupied, no assumption about the centre). We sampled single boards:

| n | 601 | 801 | 1001 | 1101 | 1201 | 1301 | 1401 | 1501 | 1601 | 1701 | 1801 | 1901 | 1953 | 2001 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| sets | 77 | 116 | 93 | 137 | 124 | 361 | 133 | 197 | 326 | 221 | 161 | 254 | 179 | 445 |
| possible | 51 | 48 | 28 | 23 | 14 | 30 | 5 | 3 | 12 | **0** | 1 | **0** | **0** | **0** |

On 2053, 2101, 2201, 2301 and 2401 every set is ruled out as well. So for this kind of placement (n+1)/2 queens seem to stop being enough between about 1700 and 1900. This agrees with the asymptotic value 0.500458·n of [Babichev and Babicheva](https://arxiv.org/abs/2612.30243), which gives no explicit threshold.

This is numerical evidence, not a proof: the computations are in floating point, the boards were sampled, one set each on 1101 and 1601 is undecided, and other kinds of placements were not checked at this size.

*Correction, 26 December 2026.* An earlier version gave larger counts (35% at 1101, 6% at 1501, 3% at 1901) and put the end near 2000. Its tolerance was too loose.

## Boards n = 4k+3
On these boards (n+1)/2 queens are sometimes enough and sometimes not. Below 120 the open cases are 79, 87, 95, 103, 111 and 119.

Call a placement *orthodox* if it occupies all rows of one parity and all columns of one parity. For such placements we can now decide the question board by board:

- `perebor.cpp` lists every way an orthodox placement can use its rows, columns and diagonals. A short lemma ([plan.md](plan.md), stage 5, in Russian) shows that the list is complete: an extra row or column can excuse at most two missing diagonals on each side.
- `dokazatelstvo.py` refutes a line set with one integer weight per line. Every square on four listed lines has weight sum at most 0, while the required lines add up to more than 0, which is a contradiction. The check uses integers only.

**Result.** For n = 4k+3 from 15 to 303, orthodox placements of (n+1)/2 queens

- exist for n = 19, 23, 27, 31, 39, 43, 55, 71, 83, 91, 99, 107, 115, 131, 143, 163, 183, **211**, **223**, 239 and **295**. The three in bold are new;
- are undecided for n = **235, 255, 271, 291**. Line sets survive there, so these boards are good places to search;
- do not exist for any other n in this range, **including the six open boards 79, 87, 95, 103, 111 and 119**: every line set is refuted. Certificates are in [sertifikaty](sertifikaty).

**Boards 211, 223 and 295 were predicted first and found afterwards.** The list left line sets for them, and the search (`reshatel3.py`) then produced [106 queens](rezultaty/q211_106.json), [112 queens](rezultaty/q223_112.json) and [148 queens](rezultaty/q295_148.json).

Tests of the list: on all boards up to 17 it contains the lines of every orthodox placement found by brute force (`v_lob.cpp`), and it contains 14 large known placements by several authors.

**What is missing for the open boards.** Non-orthodox placements still have to be excluded. S. Dubiel ([2026](https://doi.org/10.5281/zenodo.25230024)) shows that they split evenly between the two square colours, but that alone does not rule them out. Until then the answer for the six boards stays open: (n+1)/2 or one more. Nothing here has been peer reviewed.

*Correction, 26 December 2026.* An earlier version of this section used a list that contained some invalid line sets and left out some valid ones. The conclusions did not change.

## Join in
1. Pick a board marked open in [BOARDS.md](BOARDS.md). You may open an issue to say you are working on it.
2. Build (Linux, g++, Python 3, no packages needed):
   ```sh
   mkdir -p build
   for p in otzhig otzhig2 otzhig90 uzly90 vstrecha detali sborka skachki90 ocenka ocenka4 uzly zapret zapret2 perebor proverka2; do g++ -O3 -march=native -std=c++17 -include array -include cmath -pthread -o build/$p src/$p.cpp; done
   ```
3. Search: `python3 src/yadra90.py 361 8`, then `CORE=4 PAIRS=9 python3 src/povorot.py 361 20 60 8 12345 0.7 16` (board, seconds for knots, seconds per search, processes, seed, temperature, number of searches). For line sets that are already symmetric use `PARTS=240` instead of `CORE=4`. The older method: `python3 src/reshatel.py 301 301 120 8 12345 16`.
4. Check: `python3 check.py rezultaty/q301_151.json`, then send the file as a pull request or in an issue. Any method is welcome; only the check matters.
5. No luck? The settings you tried are useful too. A failed search does not prove that no placement exists.

**Open questions we would like help with**
- Board 301 and beyond: possible sets of diagonals exist. The quarter-turn method is fast when a roomy knot exists. Tight boards (301, 309, 325, 329, 361) are now the obstacle. How can one choose or construct knots that leave the most room?
- Where exactly does the method stop? See the next section.
- Boards 79, 87, 95, 103, 111 and 119: can non-orthodox placements of (n+1)/2 queens be excluded without months of SAT solving?
- Is there an independent proof of the lemma, or a formal one in Lean?
- For large n about 0.500458·n queens are needed ([Babichev and Babicheva](https://arxiv.org/abs/2612.30243)), so (n+1)/2 suffices on finitely many boards. Which is the last one?

Search settings and ranges are recorded in [itogi.md](itogi.md) (in Russian) and `zhurnal/`.

## Sources
- P. Östergård, W. Weakley, [Values of domination numbers of the queen's graph](https://doi.org/10.37236/1573) (2001)
- S. Neuhaus, [solutions for queens domination](https://github.com/stefanneuhaus/queens-domination-solutions)
- Y. Kong, [q221-queen-domination](https://github.com/YixiangKong/q221-queen-domination)
- J. Davies, [queen-domination](https://github.com/jasondavies/queen-domination), including boards 201, 225, 229, 233, 237 and 239

## Use of AI
The programs, the searches and this text were made with Claude (Anthropic), directed by the repository owner.

## License
[MIT](LICENSE), for the programs and the placements.
