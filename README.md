# Covering a chessboard with queens
[Русская версия](README.ru.md)

How few queens can occupy or attack every square of an n×n board? For n = 4k+1 at least (n+1)/2 are needed (Weakley). **On which boards is (n+1)/2 enough, and is there one method that finds the placements?** Each board is a separate task, and an answer can be checked in seconds, so anyone can join, with or without an AI agent.

## Results so far
Placements of (n+1)/2 queens, which is optimal, for 18 boards:

**205, 209, 217, 241, 245, 249, 253, 257, 261, 269, 273, 277, 281, 285, 289, 293, 297, 305** (files in [rezultaty](rezultaty))

Together with earlier work by others, every board n = 4k+1 up to 300 is now covered except **265**. See [BOARDS.md](BOARDS.md) for the status up to 500.

We did not find these 18 orders in the sources listed below or in web searches on 25-26 December 2026. If you know an earlier placement, please open an issue and it will be credited. Every placement was checked on all squares by two separate programs. Nothing here has been peer reviewed.

The other files in `rezultaty/` are boards that were already known; they served as tests.

## Method
Use coordinates centred on the board and halved, so rows and columns run from -k to k. One queen stands in the centre and every row and column is used once. The number of queens leaves room for exactly four diagonals beyond the required ones.

1. **Symmetric pairs** (an approach used by Davies). If all other queens form pairs symmetric about the centre, the sum-of-squares identity needs a certain number R, fixed by the board and the choice of diagonals, to be a sum of two squares, R = a² + b². For some boards, 205 and 209 among them, no choice works.
2. **Knots.** Let a few queens break the symmetry. With four queens at (p,a), (q,b), (-p,-b), (-q,-a), where a+b = p+q = P, the condition relaxes to R = 2P² + (a-q)² + (a-p)². Some boards, such as 217 and 241, still have no suitable knot of four, but have knots of six or eight. Each type of knot is a small system of linear equations, so `uzly.cpp` lists them all in under a second per board.
3. **Ranking.** `ocenka.cpp` estimates how many completions a knot has, using maximum entropy. All the symmetric placements found before the estimate existed (16 boards from 153 to 305) lie in cases it rates as possible.
4. **Search.** `otzhig2.cpp` fills in the symmetric pairs at a constant temperature and learns a correction for each row that is hard to fill.

What is a proof and what is not: the placements are fully checked. The estimate in step 3 is a heuristic and does not prove that a placement is impossible.

**Correction, 26 December 2026.** An earlier version said that our tests rejected every set of diagonals on boards 245 and 265. That was wrong: the arithmetic filter looked at only part of the board. With the filter repaired neither board is excluded, and a placement for 245 was found with the method above.

## Boards n = 4k+3
On these boards (n+1)/2 queens are sometimes enough and sometimes not. Below 120 the open cases are 79, 87, 95, 103, 111 and 119.

`vidy2.py` lists the ways an *orthodox* placement (all rows of one parity and all columns of one parity occupied) can use its lines, and estimates each of them. We compared it with 23 boards up to 131 whose answer is known:

- it rates 7, 19, 23, 27, 31, 39, 43, 55, 71, 83, 91, 99, 107, 115 and 131 as possible, and placements exist for all of them;
- it rates 15, 35, 47, 51, 59, 63, 67 and 75 as impossible, and (n+1)/2 queens are known not to suffice there.

**It rates all six open boards as impossible.** From 123 to 203 it accepts 131, 163 and 183, where placements are known, and rejects all others except 143, which was too slow to finish (a placement is known).

For 79, 87, 95, 111 and 119 every listed set of lines also has an exact certificate of impossibility, checked in integers (`sertifikat.py`, data in [sertifikaty](sertifikaty)). For 103 one set, up to symmetry, has no certificate yet.

This is **not** a proof that (n+1)/2 queens fail on these boards. Two gaps remain: we have not proved that our list of line sets is complete, and non-orthodox placements need a separate argument.

## Join in
1. Pick a board marked open in [BOARDS.md](BOARDS.md). You may open an issue to say you are working on it.
2. Build (Linux, g++, Python 3, no packages needed):
   ```sh
   mkdir -p build
   for p in otzhig otzhig2 ocenka uzly zapret zapret2 proverka2; do g++ -O3 -march=native -std=c++17 -include array -o build/$p src/$p.cpp; done
   ```
3. Search: `python3 src/reshatel.py 301 301 120 8 12345 16` (first board, last board, seconds per knot, processes, seed, number of knots to try).
4. Check: `python3 check.py rezultaty/q301_151.json`, then send the file as a pull request or in an issue. Any method is welcome; only the check matters.
5. No luck? The settings you tried are useful too. A failed search does not prove that no placement exists.

**Open questions we would like help with**
- Board 265 has a single possible set of diagonals of the kind used here, (-129, -64, 69, 124), and no usable knot with up to ten queens. It also has a single possible set of the other kind, with the odd rows and columns occupied (extra line 129, excess sums 104 and 154 in board coordinates). Does either lead to a placement?
- Boards 79, 87, 95, 103, 111 and 119: is our list of line sets complete, and can non-orthodox placements be excluded?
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
