# Queen domination: covering an n×n chessboard with (n+1)/2 queens
[Русская версия](README.ru.md)

How few queens can occupy or attack every square of an n×n board? This is the *queen domination problem*; the answer is the domination number γ(Qₙ) of the queen's graph. For n = 4k+1 at least (n+1)/2 are needed (Weakley). **On which boards is (n+1)/2 enough, which of them is the last, and how can such placements be found?**

## Results
| Question | Answer | Details |
|---|---|---|
| Which boards are solved? | 357, the largest is 2033; together with work by others the series n = 4k+1 is complete up to 1385 | [BOARDS.md](BOARDS.md), files in [rezultaty](rezultaty) |
| Which board n = 4k+1 is the last? | at most **2345**, if all rows of one parity and all columns of one parity are occupied | [granica.en.md](granica.en.md), checked in Lean: [lean](lean/README.en.md) |
| And without the parity condition? | at most **2800**; no exceptions on boards 21 to 41 | [dokazatelstva](dokazatelstva/README.md) (proofs in Russian) |
| Boards n = 4k+3 | on 79, 87, 95, 103, 111 and 119 no such placement satisfies the parity condition | [boards-4k3.en.md](docs/boards-4k3.en.md) |

**How reliable is this?** Every placement was checked on all squares by two separate programs. The limit 2345 is fully formalised in Lean 4. The proofs without the parity condition were written by AI models and checked by separate programs; no human has read them yet. More than half of the lemmas [are formalised in Lean](lean/Granica/Porog/README.md), the threshold itself is not. Nothing here has been peer reviewed.

## Placements found
Placements of (n+1)/2 queens, which is optimal, for 357 boards. 342 have n = 4k+1:

**205, 209, 217, 241, 245, 249, 253, 257, 261, 265, 269, 273, 277, 281, 285, 289, 293, 297, 301** and **305-1385, 1393-1413, 1421-1433, 1441, 1449-1493, 1505-1517, 1525-1537, 1545, 1553-1565, 1581, 1585, 1593, 1601, 1621, 1641, 1645, 1661, 1677, 1689, 1697, 1765, 1789, 1981, 1993, 2033** (ranges in steps of 4; files in [rezultaty](rezultaty))

The other 15 have n = 4k+3: **211**, **223**, **271**, **295**, **311**, **315**, **323**, **327**, **331**, **347**, **355**, **363**, **367**, **431** and **443**, see [the page on these boards](docs/boards-4k3.en.md). Together with earlier work by others, **every board n = 4k+1 up to 1385 is now covered**; the first open one is 1389. The largest solved board is 2033. See [BOARDS.md](BOARDS.md).

We did not find these 357 orders in the sources listed below or in web searches on 25-26 December 2026. If you know an earlier placement, please open an issue and it will be credited. The other files in `rezultaty/` are boards that were already known; they served as tests.

## How it works
1. From n we choose the diagonals that will carry queens and a core of a few queens.
2. All other queens stand in pairs symmetric about the centre. What remains is to match the numbers of one kind of diagonal with those of the other so that every row and column is used once.
3. A graphics card lays about two thirds of the pairs, a fast sieve drops the hopeless leftovers, and an exact search completes the rest.

The full story with numbers: [docs/method.en.md](docs/method.en.md). This is not a formula: the last step is still a search.

## Where the series n = 4k+1 ends
**With the parity condition** (all our placements satisfy it) (n+1)/2 queens are not enough for n > 2345. That the series is finite was proved before by [Kong](https://arxiv.org/abs/2609.01513) for n >= 400001; we lower the threshold. Of the 212 boards from 1501 to 2345, 29 are solved, 149 have exact proofs of impossibility and 34 are open. Below 1501 the open boards are 1389, 1417, 1437, 1445 and 1497. The list is in section 5 of [granica.en.md](granica.en.md).

**Without the condition** finiteness was known, but with no explicit threshold (Korsky; Babichev and Babicheva; [Kong](https://github.com/YixiangKong/queen-domination-limit)). Our thresholds went down as follows: 10^(1.5·10^15), 2.8·10^12, 6·10^7, 2 000 001, 960 001, 400 001, 320 001, 160 001, 80 001, 14 001, 6001, 3201, **2801**. Between 41 and that number the question is open.

## Join in
1. Pick a board marked open in [BOARDS.md](BOARDS.md). You may open an issue to say you are working on it.
2. Build: `src/sobrat.sh` (Linux, g++, Python 3, a graphics card with OpenGL 4.5 or CUDA; no Python packages).
3. Search: `DFS=2 VAR=20 SBOR=1 STARTS=1 python3 src/noch.py N 1 240 240 12345 4 12` (board, hours, seconds of the first and of later visits, seed, threads for collecting and for completing). On a large NVIDIA card `SBOR=2 CHAINS=68 CARD=2720 AIMFRESH=1 AIMS=a`. Boards up to 450 are quicker with `python3 src/pravilo.py`.
4. Check: `src/dve_proverki.sh rezultaty/qN_M.json` (M = (N+1)/2), then send the file as a pull request or in an issue. Any method is welcome; only the check matters.
5. No luck? The settings you tried are useful too. A failed search does not prove that no placement exists.

**Open questions we would like help with**
- Board 1389 and beyond: boards up to a span of 211 have been done, the open ones up to 1500 have 178-291. Are there starts (four excess lines and a core) with a smaller span on these boards?
- Is the parity condition necessary? Bring the threshold 2801 down to 2345, or find an exception above board 17.
- Boards 79, 87, 95, 103, 111 and 119: can placements that violate the parity condition be excluded without months of SAT solving?
- **Read the proofs.** If you find a mistake, please open an issue.

## Where things are
| Folder | Contents |
|---|---|
| [BOARDS.md](BOARDS.md), [rezultaty](rezultaty) | table of boards and the placements |
| [granica.en.md](granica.en.md), [lean](lean/README.en.md), [sertifikaty](sertifikaty) | the limit 2345, its Lean proof, certificates of impossibility |
| [dokazatelstva](dokazatelstva/README.md) | proofs without the parity condition and their programs |
| [src](src/README.md) | the search for placements |
| [docs](docs/README.md) | method, boards 4k+3, other boards, history and all experiments with numbers |
| [zamer](zamer/README.md) | fixed instances to compare your search with ours |
| [chetnye](chetnye) | placements on even boards |
| [zhurnal](zhurnal/README.md) | run logs |

Check a single placement: `python3 check.py rezultaty/q1385_693.json`.

## Sources
- P. Östergård, W. Weakley, [Values of domination numbers of the queen's graph](https://doi.org/10.37236/1573) (2001)
- S. Neuhaus, [solutions for queens domination](https://github.com/stefanneuhaus/queens-domination-solutions)
- Y. Kong, [q221-queen-domination](https://github.com/YixiangKong/q221-queen-domination)
- J. Davies, [queen-domination](https://github.com/jasondavies/queen-domination), including boards 201, 225, 229, 233, 237 and 239

## Use of AI
The programs, the searches and the text were made with Claude (Anthropic), directed by the repository owner. Gemini (Google), working on tasks set by the owner, wrote several programs (`chasti_peel.cpp`, `karta4.cpp`, the program for the card), devised the method of `perebor2.h`, and found the proof of the limit 2345 and some of the thresholds without the parity condition. Each file says at the top who proved what.

## License
[MIT](LICENSE), for the programs and the placements.
