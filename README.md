# Covering a chessboard with queens
[Русская версия](README.ru.md)

How few queens can occupy or attack every square of an n×n board? For n = 4k+1 at least (n+1)/2 are needed (Weakley). **On which boards is (n+1)/2 enough, and is there one method that finds the placements?** Each board is a separate task, and an answer can be checked in seconds, so anyone can join, with or without an AI agent.

## Results so far
Placements of (n+1)/2 queens, which is optimal, for 357 boards. 342 have n = 4k+1:

**205, 209, 217, 241, 245, 249, 253, 257, 261, 265, 269, 273, 277, 281, 285, 289, 293, 297, 301** and **305-1385, 1393-1413, 1421-1433, 1441, 1449-1493, 1505-1517, 1525-1537, 1545, 1553-1565, 1581, 1585, 1593, 1601, 1621, 1641, 1645, 1661, 1677, 1689, 1697, 1765, 1789, 1981, 1993, 2033** (ranges in steps of 4; files in [rezultaty](rezultaty))

The other 15 have n = 4k+3: **211**, **223**, **271**, **295**, **311**, **315**, **323**, **327**, **331**, **347**, **355**, **363**, **367**, **431** and **443**, see the section on these boards. Together with earlier work by others, **every board n = 4k+1 up to 1385 is now covered**; the first open one is 1389. The largest solved board is 2033. See [BOARDS.md](BOARDS.md).

We did not find these 357 orders in the sources listed below or in web searches on 25-26 December 2026. If you know an earlier placement, please open an issue and it will be credited. Every placement was checked on all squares by two separate programs. Nothing here has been peer reviewed.

The other files in `rezultaty/` are boards that were already known; they served as tests.

## Method
Use coordinates centred on the board and halved, so rows and columns run from -k to k. One queen usually stands in the centre and every row and column is used once. The number of queens leaves room for exactly four diagonals beyond the required ones.

1. **Symmetric pairs** (an approach used by Davies). If all other queens form pairs symmetric about the centre, the sum-of-squares identity needs a certain number R, fixed by the board and the choice of diagonals, to be a sum of two squares, R = a² + b². For some boards, 205 and 209 among them, no choice works.
2. **Knots.** Let a few queens break the symmetry. With four queens at (p,a), (q,b), (-p,-b), (-q,-a), where a+b = p+q = P, the condition relaxes to R = 2P² + (a-q)² + (a-p)². Some boards, such as 217 and 241, still have no suitable knot of four, but have knots of six or eight. Each type of knot is a small system of linear equations, so `uzly.cpp` lists them all in under a second per board.
   The centre queen is a convenience, not a necessity. Board 265 resisted until we dropped it: its 133 queens leave the centre empty (`bez_centra.py`).
3. **Ranking.** `ocenka.cpp` estimates how many completions a knot has, using maximum entropy. All the symmetric placements found before the estimate existed (16 boards from 153 to 305) lie in cases it rates as possible.
4. **Search without rejected moves** (`skachki2.cpp`). The remaining task is a bijection between difference diagonals and sum diagonals. Near the end of a search 99.9% of random exchanges are rejected, and this was the real obstacle. The program keeps the price of every exchange in a table, updates it after each move and always moves, choosing cheap exchanges more often. It also learns a correction for each row that is hard to fill. On board 305 a success took 0.07 to 0.7 s in all 12 runs; the previous search (`otzhig2.cpp`) needed about 140 s on average (small samples).

`polovina.py` does all of this: symmetric line sets first, then cores of 4, 6 and 8 queens. **All boards from 301 to 449 that were still open were solved this way, most in under two seconds of search on one core.** The rule below replaces the search for cores, and the search in stages further down replaces step 4 from n = 450 on.

### The general recipe
`src/nachala.py` finds the start for any n = 4k+1 without trial searches; it replaced the older rule described after it. Every board from 761 to 957 that had resisted our searches (761, 769, 793, 853, 869, 889, 893, 909, 917, 929, 933, 945, 949, 953) was solved within a day of finding it, most of them in under 20 seconds each including the preparation (761, 769 and 917 needed only the full list of cores of step 3).

1. **Two families of lines.** The required diagonals can have few even or few odd numbers. How much room a board has depends on R/k², where R comes from the sum of squares, and R/k² moves in steps of 4.62 as the split of the lines changes. In the second family the values lie half a step (2.31) from the first. So when one family is unlucky the other is good. The second family needs an **empty centre**: with a queen there the fractional problem just fails.
2. **A stand-in for the centre queen.** Without it, row 0, column 0 and the two central diagonals must be taken by other queens, and everything else these queens use must come in opposite pairs. The conditions are linear, so a solution can be scaled to any board. `zamena.cpp` lists the types: none with five queens, one family with seven, for any a and b:
   (-a-b, a-b), (-b, a), (-a, -b), (0, b-a), (a, -a), (b, b), (a+b, 0).
   On large boards its queens stand in bad places, so we use stand-ins of eleven queens, of which there are hundreds of families (`zamena.txt`).
3. **Natural places.** The fractional solution for the lines alone (`linii.cpp`) gives the odds of a queen on every square. Each core for the four extra diagonals (all with 4, 6 and 8 queens and a sample with 10, `uzly.cpp`) and each stand-in (`mesta.cpp`) is scored by the sum over its queens, and the best ones are joined.
4. **Parity.** A large part of the starts (15 to 57% in our samples) can never be completed. The free odd rows and columns must equal, modulo 4, the sum of the remaining even diagonal numbers plus the number of odd pairs. On 800 starts this short test never rejected one that the full lattice test accepts, and it caught 195 of the 204 impossible ones.
5. **The third kind of lines.** About one board in ten allows one extra pair of differences ±t and one extra pair of sums ±u instead of four extra sums (formula in the section on the upper limit). It leaves much more room. The queens on these two far lines must be placed first, as a core of four: each needs two free rows that fit together, and a search that leaves rows free one by one almost never leaves the right pairs. With few odd lines the stand-in of eleven queens is needed as well (`third` and `third_empty` in `nachala.py`). The span fell from 138 to 49 on board 1265 and from 82 to 60 on 1301. Of the solved boards above 1309 all but 1329, 1337, 1345, 1357, 1365, 1373, 1385, 1393 and 1413 have such lines. This kind gave 1129, 1181, 1209, 1221, 1229, 1313, 1321, 1493, 1525, 1533, 1585, 1677, 1789 with a queen in the centre, 1265, 1301, 1317, 1421, 1465, 1765 without.

The gain is large. The span of the multipliers (small means roomy) fell from 89 to 32 on board 761, from 98 to 38 on 793, from 95 to 36 on 853 and from 96 to 45 on 869. Board 265, the odd one out for the older rule, has starts with a span of 6.

*What is not proved:* that such a start exists for every board below the bound, and that it can always be completed.

### The older rule: cores by formula
For n = 4k+1 with a centre queen the line set and the core can be written down from n (`src/pravilo.py`):

1. Let the required difference diagonals be the even numbers up to 2p and the odd numbers up to 2q-1, with p + q = k. The sum diagonals then need the even numbers up to 2p-2 and the odd ones up to 2q-3. Take p close to k(1 - 1/√3)/2 ≈ 0.211k; one or two values are suitable.
2. The sum of squares gives R = (-4k³ + 24kpq + 6k² + 2k + 12q² - 4p - 10q + 3)/3, and R = 2q+1 mod 4. The four excess sums are P+t, P-t, -P+u, -P-u with **2P² + t² + u² = R**. P has the parity of q. Such P, t, u always exist, because R is odd and x² + y² + 2z² misses only the numbers 4^a(16b+14).
3. The core: none if P = 0; four queens with differences ±t, ±u if P is odd; six queens with differences ±P/2, ±(P/2+t-u), ±(P/2-t+u) if P is even.
4. Prefer solutions without short excess diagonals.

The formulas for R and the parities hold on all 3557 line sets we listed for n = 205 to 501, and the rule reproduces all 64 stored four-queen cores in its range. There is also a second symmetric kind of line set, described in the program.

If none of these cores fits the board, there is a family of **eight-queen cores with a free parameter α** (parity of P+t). With w = t-u it has differences ±α, ±(w-α). For odd P put c = (u+α)/2: the two extra pairs of sums are P-c, P+c and the extra differences c-w, c+w, or the other way round. For even P the same holds with P/2-w, P/2+w and P/2-u-α, P/2+u+α. (t and u may carry either sign.)

*Test.* Given only n, the rule followed by the search in step 4 solved **74 of the 75 boards n = 4k+1 from 205 to 501**, with a median search time of 0.4 s and a maximum of 9 s. The exception is 265, which is known to need an empty centre. Choices are filtered by the numerical estimate of step 3; without it more searches are wasted. The boards up to 501 were also used to find the rule, so this is not an independent test.

*What is not proved.* The solutions of the equation may use diagonals or rows that the board does not have, the filter is numerical, and the last step is still a search. So this is a recipe that works on almost every board tried, not a theorem that placements exist.

### How the search works now
Once the start is chosen, the difference numbers have to be matched with the sum numbers so that every magnitude comes out twice. `src/noch.py` runs all of it.

1. **Collecting leftovers** (`src/karta4.cpp`, graphics card, written by Gemini). The pairs fall into two classes. The card places about two thirds of the larger class, the other numbers are set aside. Every arrangement without a conflict gives a leftover. The present kernel keeps no table of all exchanges (one bit per allowed place instead), so boards up to about 4000 fit a card with 64 KB of shared memory per block, and the stiffness of the magnitudes agrees with their variance in the fractional solution; together this gave 10 to 24 times more roomy leftovers on boards 1341 and 1401.
2. **The sieve** (`src/otsev.h`). More than 99% of the leftovers cannot be completed. Cheap descent steps on the dual function prove it, and every proof rejects other leftovers as well.
3. **Removing the bias** (`AIM` in `karta4`). Stage 1 holds the mean over all states, but only states without conflicts become leftovers, and their mean is different. On board 1133 this made every one of 30 thousand leftovers useless. Now the error is measured and the target moved. Board 1133 then gave 400 good leftovers in 18 seconds and was solved in 43 seconds. The corrections of different boards turned out to have one common shape, if the magnitudes are counted as fractions of k. On board 1341 the 12th best leftover has a span of 56 with the mean correction of other boards and 102 with one learned anew. Gemini then found that the correction has two parts: one removes the bias and gets weaker as the split gets tighter, the other steers towards roomy leftovers and is the same for all boards. Now it is computed for every split and nothing is tuned for a new board (`AIMAUTO=1` in `karta4`, `AIMS=a` in `src/noch.py`). On seven boards it was not tuned on, the mean span of the 12th leftover fell from 76.5 to 72.2; twice as many leftovers are worth about 7.
4. **Completing by exact search** (`src/perebor_ostatka.h`, `DFS=1` in `src/dostroyka.cpp`). A number in a leftover has only about 10 possible partners, and only 8-11% of all swaps of two pairs are allowed. So instead of swapping, a search with backtracking takes the most constrained item first, tries its options by their weight in the fractional solution with some chance mixed in, and starts again after 5000 nodes. The second version (`src/perebor2.h`, `DFS=2`, method by Gemini) balances the probabilities anew after every second pair, takes the surest pair first and starts again after 40 dead ends. Counting different completions only, it does about as well on board 1121, twice as well on 1173 and some 20 times better on 1441. It also runs on the graphics card (`src/karta_perebor.cu`, `CARD=2720`).
5. **Choosing leftovers.** How good a leftover is, is a matter of chance. Out of hundreds the 10 best are taken by two signs: a small span of the multipliers and a large estimated number of solutions.
6. **The ending and the queens.** If two loose ends of the same kind are already joined inside the larger class, the solution can never be turned into queens. Such leftovers and solutions are dropped at once. The smaller class, the ending, is completed by the same exact search. Swaps found 3 of 6 recorded endings of boards 1621 and 2033 in 25 seconds each, the exact search 5 of them in 0.01-3 seconds; before that board 2033 had lost all of its 13 completed larger classes at this step.

Seconds of one processor thread per completed larger class:

| Leftovers of board | Swaps | Exact search |
|---|---:|---:|
| 1121 | about 7 | 0.06 |
| 1173 | about 48 | 1 |

Boards 1237, 1257, 1273, 1285, 1293 and 1297 (span 103-110) had resisted an RTX 2080 Ti with swaps; with the exact search a laptop solved four of them in one visit of 3-4 minutes, 1273 in two and 1285 in three (10 minutes).

**How tight a board can be.** The span of the multipliers in the fractional solution of a start tells how hard the board is. The tightest board solved so far is 1661 with a span of 211; 1277, 1473 and 2033 (span 148-149) took 27, 29 and 38 visits, most of about a minute, on an RTX 2080 Ti. The first open board, 1389, has 178. The last possible one, 2345, has 204 and is harder for its size: the search stops there with about 49 of 148 pairs open, on 1369 with 31 of 85. The span is not everything: starts of one board with nearly the same span give quite different leftovers, so all starts are tried for a few seconds first.

**Hard boards are not special.** The multipliers of the magnitudes have the same profile on all boards, on hard ones it is only taller. **Cards.** The card program exists for OpenGL and for CUDA (`src/karta_cuda.cu`); `src/sobrat.sh` builds everything for the card it finds, `src/arenda.sh` and `src/proverka_gpu.cu` check a rented machine. How the search developed and what did not help: [search-history.md](search-history.md); all experiments with numbers, in Russian: [itogi.md](itogi.md).

**Is there a pattern in the pairs?** Apparently not. We compared 60 placements that share one line set and one core (n = 241). Two of them have 3.7 of 57 pairs in common on average; independent random choices with the weights of the fractional solution would give 3.6. The mean log weight of the pairs is the expected one as well (-2.91). So the placements look like random samples, and there are very many of them. The weights are still useful: about half of all label pairs carry almost no weight, and the search now avoids them.

A closed formula for all boards is impossible in any case: since about 0.500458·n queens are needed for large n, (n+1)/2 suffices on finitely many boards only.

What is a proof and what is not: the placements are fully checked. The estimate in step 3 is a heuristic and does not prove that a placement is impossible.

**Correction, 26 December 2026.** An earlier version said that our tests rejected every set of diagonals on boards 245 and 265. That was wrong: the arithmetic filter looked at only part of the board. With the filter repaired neither board is excluded, and a placement for 245 was found with the method above.

## How far can this go for n = 4k+1?
`granica.py` counts the sets of excess diagonals that still admit a fractional solution (even rows and columns occupied, no assumption about the centre). We sampled single boards:

| n | 601 | 801 | 1001 | 1101 | 1201 | 1301 | 1401 | 1501 | 1601 | 1701 | 1801 | 1901 | 1953 | 2001 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| sets | 77 | 116 | 93 | 137 | 124 | 361 | 133 | 197 | 326 | 221 | 161 | 254 | 179 | 445 |
| possible | 51 | 48 | 28 | 23 | 14 | 30 | 5 | 3 | 12 | **0** | 1 | **0** | **0** | **0** |

On 2053, 2101, 2201, 2301 and 2401 every set is ruled out as well.

**A quick look at every board** (`SHAPE=10 python3 src/sverhu.py 1501 2201 4 9`). The sets that survive longest look alike: two excess diagonals almost through the centre and two at a distance of about 1.0k to 1.6k from it. So for every board from 1501 to 2201 we tested only the ten sets per value of p that are closest to this shape. On the six boards where the full list was known (1201, 1301, 1401, 1501, 1601, 1801) the quick look found a survivor, as the full list does.

| boards | tested | with a possible set |
|---|---:|---:|
| 1501-1597 | 25 | 20 |
| 1601-1697 | 25 | 14 |
| 1701-1797 | 25 | 6 (1717, 1725, 1733, 1745, 1753, 1761) |
| 1801-1897 | 25 | 1 (**1801**) |
| 1901-2201 | 76 | 0 |

Boards 1773 and 1829 are undecided: one and two sets there are neither confirmed nor refuted. A possible set does not mean that a placement exists; the largest board actually solved is given at the top.

**Correction (26 December 2026): 1801 is not an upper bound.** We used to say here that 1801, or possibly 1829, looks like the last board where (n+1)/2 queens could be enough. Both tables above cover only the line sets whose four extra diagonals all run the same way. We had left out the **third kind**: one extra pair ±t among the differences and one extra pair ±u among the sums, with

t² + u² = R' = (4k³ + 6k² + 2k - 4p(p+1)(2p+1) - 2q(4q²-1))/3, p + q = k-1,

where t and u are new lines (even if the even lines are the few ones, odd if the odd ones are). R' is seldom a sum of two suitable squares, so only about one board in ten has such a set. But these sets leave much more room: the span of the multipliers is 38 on board 1209, 42 on 1181 (76 without it), 57 on 1585 and 111 on 1981. With a strict tolerance (27 December 2026) fractional solutions exist on 1829, 1869, 1909, 1981, 1993, 2021, 2033, 2253, 2293, 2297, 2333, 2337 and 2345, and on no board after that: checked up to 4400 with a queen in the centre and up to 3400 without. Board 2785, which we named here before, passed only because the tolerance was too soft. So **the last board where (n+1)/2 queens could still be enough seems to be 2345**. (Added on 28 December 2026: this is about placements that occupy all even rows and columns. Placements on the odd rows and columns, and mixed ones, have been tested above 2345 on single boards only or not at all; board 2785 is now refuted exactly, in integers.) This is a computation, not a proof, and the present search cannot find a placement there: the span is 237. With few even lines these placements are symmetric about the centre.

The first tables agree with the asymptotic value 0.500458·n of [Babichev and Babicheva](https://arxiv.org/abs/2612.30243), which gives no explicit threshold; the third kind does not contradict it.

This is numerical evidence, not a proof: the computations are in floating point, the full list was used on sampled boards only and the quick look tests part of the list, one set each on 1101 and 1601 is undecided, and other kinds of placements were not checked at this size.

*Correction, 26 December 2026.* An earlier version gave larger counts (35% at 1101, 6% at 1501, 3% at 1901) and put the end near 2000. Its tolerance was too loose.

## Boards n = 4k+3
On these boards (n+1)/2 queens are sometimes enough and sometimes not. Below 120 the open cases are 79, 87, 95, 103, 111 and 119.

Call a placement *orthodox* if it occupies all rows of one parity and all columns of one parity. For such placements we can now decide the question board by board:

- `perebor.cpp` lists every way an orthodox placement can use its rows, columns and diagonals. A short lemma ([plan.md](plan.md), stage 5, in Russian) shows that the list is complete: an extra row or column can excuse at most two missing diagonals on each side.
- `dokazatelstvo.py` refutes a line set with one integer weight per line. Every square on four listed lines has weight sum at most 0, while the required lines add up to more than 0, which is a contradiction. The check uses integers only.

**Result.** For n = 4k+3 from 15 to 303, orthodox placements of (n+1)/2 queens

- exist for n = 19, 23, 27, 31, 39, 43, 55, 71, 83, 91, 99, 107, 115, 131, 143, 163, 183, **211**, **223**, 239, **271** and **295**. Those in bold are new;
- are undecided for n = **235, 255, 291**. Line sets survive there, so these boards are good places to search;
- do not exist for any other n in this range, **including the six open boards 79, 87, 95, 103, 111 and 119**: every line set is refuted. Certificates are in [sertifikaty](sertifikaty).

**Beyond 303** the search with the new program found placements for **315, 323, 327, 331, 347, 363, 367 and 443**. Other boards n = 4k+3 up to 503 were tried once, briefly; most of them have no line set of the kind this program uses. Other kinds were not tried there, so nothing is claimed about those boards.

**Boards 211, 223, 271 and 295 were predicted first and found afterwards.** The list left line sets for them, and the search (`reshatel3.py`) then produced [106 queens](rezultaty/q211_106.json), [112 queens](rezultaty/q223_112.json), [148 queens](rezultaty/q295_148.json) and [136 queens](rezultaty/q271_136.json).

Tests of the list: on all boards up to 17 it contains the lines of every orthodox placement found by brute force (`v_lob.cpp`), and it contains 14 large known placements by several authors.

**What is missing for the open boards.** Non-orthodox placements still have to be excluded. S. Dubiel ([2026](https://doi.org/10.5281/zenodo.25230024)) shows that they split evenly between the two square colours, but that alone does not rule them out. Until then the answer for the six boards stays open: (n+1)/2 or one more. Nothing here has been peer reviewed.

*Correction, 26 December 2026.* An earlier version of this section used a list that contained some invalid line sets and left out some valid ones. The conclusions did not change.

## Join in
1. Pick a board marked open in [BOARDS.md](BOARDS.md). You may open an issue to say you are working on it.
2. Build: `src/sobrat.sh` (Linux, g++, Python 3, a graphics card with OpenGL 4.5 or CUDA; no Python packages).
3. Search: `DFS=2 VAR=20 SBOR=1 STARTS=1 python3 src/noch.py N 1 240 240 12345 4 12` (board, hours, seconds of the first and of later visits, seed, threads for collecting and for completing). On a large NVIDIA card `SBOR=2 CHAINS=68 CARD=2720 AIMFRESH=1 AIMS=a`. Boards up to 450 are quicker with `python3 src/pravilo.py`.
4. Check: `src/dve_proverki.sh rezultaty/qN_M.json` (M = (N+1)/2), then send the file as a pull request or in an issue. Any method is welcome; only the check matters.
5. No luck? The settings you tried are useful too. A failed search does not prove that no placement exists.

**Open questions we would like help with**
- Board 1389 and beyond: boards up to a span of 211 have been done, the open ones up to 1500 have 178-291. Are there starts (four excess lines and a core) with a smaller span on these boards? And how can the collecting be aimed at roomier leftovers?
- The last possible board seems to be 2345, as far as placements on all even rows and columns go; placements on the odd rows and mixed ones have been tested on a few boards only. Can the numerical refutations of the other sets be turned into exact certificates?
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
The programs, the searches and this text were made with Claude (Anthropic), directed by the repository owner. Several programs (`chasti_peel.cpp`, `dvizhok_peel.h`, `karta4.cpp`, the program for the card) and the method of `perebor2.h` are by Gemini (Google).

## License
[MIT](LICENSE), for the programs and the placements.
