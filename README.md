# Covering a chessboard with queens
[Русская версия](README.ru.md)

How few queens can occupy or attack every square of an n×n board? For n = 4k+1 at least (n+1)/2 are needed (Weakley). **On which boards is (n+1)/2 enough?** Each board is a separate task, and an answer can be checked in seconds, so anyone can join, with or without an AI agent.

## Results so far
Placements of (n+1)/2 queens, which is optimal, for five boards:

| n | queens | file |
|---:|---:|---|
| 249 | 125 | [q249_125.json](rezultaty/q249_125.json) |
| 269 | 135 | [q269_135.json](rezultaty/q269_135.json) |
| 281 | 141 | [q281_141.json](rezultaty/q281_141.json) |
| 285 | 143 | [q285_143.json](rezultaty/q285_143.json) |
| 305 | 153 | [q305_153.json](rezultaty/q305_153.json) |

We did not find these orders in the sources listed below or in web searches on 25 December 2026. If you know an earlier placement, please open an issue and it will be credited. Every placement was checked on all squares by two separate programs and reproduced from its seed. Nothing here has been peer reviewed.

The other files in `rezultaty/` are boards that were already known; they served as tests.

## Join in
1. Pick a board marked open in [BOARDS.md](BOARDS.md). You may open an issue to say you are working on it.
2. Build (Linux, g++, Python 3, no packages needed):
   ```sh
   mkdir -p build
   for p in otzhig otzhig2 zapret proverka2; do g++ -O3 -march=native -std=c++17 -o build/$p src/$p.cpp; done
   ```
3. Search: `python3 src/obzor.py 241 241 60 8 12345` (first board, last board, seconds per label set, processes, seed).
4. Check: `python3 check.py rezultaty/q241_121.json`, then send the file as a pull request or in an issue. Any method is welcome; only the check matters.
5. No luck? The settings you tried are useful too. A failed search does not prove that no placement exists: ours also missed the known boards 197 and 225.

Boards marked "needs a different method" have no placement of the symmetric kind used here. An idea for 205 or 209 would be especially welcome.

## Method
One queen stands in the centre and the rest come in pairs symmetric about it, an approach used by Davies. Every row and column of one parity is used once, so the search only has to match difference diagonals with sum diagonals.

- `src/nabory.py` lists the label sets allowed by the sum-of-squares identity (Östergård and Weakley).
- `src/zapret.cpp` discards sets that fail modulo a prime power.
- `src/otzhig2.cpp` searches at a constant temperature and learns a correction for each row that is hard to fill.
- `src/proverka2.cpp` is the second checker; it shares no code with the search.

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
