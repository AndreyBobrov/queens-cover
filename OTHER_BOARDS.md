# Other boards

The search was made for boards n = 4k+1. This page collects what the same programs give for the other three kinds (since 27 December 2026).

| n | Queens | Least possible? | Boards here | Largest |
|---|---|---|---:|---:|
| 4k+1 | (n+1)/2 | yes, Weakley | 295 | 1789 |
| 4k+2 | n/2+1 | yes above 238 | 295 | 1790 |
| 4k | n/2+1 | yes above 238 | 64 | 1160 |
| 4k+3 | (n+1)/2 | yes above 11, Finozhenok and Weakley | 21 | 443 |

**Half the side is almost never enough.** An even board can be covered by n/2 queens only for n = 2, 4, 6, 10, 12, 18, 30, 130 and 238; this is a theorem of [J. Davies](https://github.com/jasondavies/queen-domination) (2026), who built on [Weakley](https://doi.org/10.37236/10617) and found the placement for 238. We did not check his proof. Our own test of fractional solutions (`src/chetnye.cpp`) agrees for the one-coloured placements: of Weakley's candidates 6, 10, 18, 30, 130 and 238 are possible, 38, 54, 142, 234, 530, 726, 870 and 938 are not. So on the even boards above 238 the numbers here are the exact domination numbers. Davies has the exact values for all even boards up to 240.

**n = 4k+2.** Take a solved board 4k+1 and put one more queen into the new corner: it covers the new row and the new column. Every such board was checked square by square (`src/dva.py`): 54, 62, 98-106, 130, 142, 154-166, 174, 182, 198-1130, 1138-1186, 1194-1214, 1222-1234, 1242-1250, 1262-1270, 1282, 1290, 1302, 1310-1322, 1330, 1338, 1394, 1422, 1466, 1494, 1526, 1534, 1586, 1678, 1766, 1790.

**n = 4k.** Two constructions, both used by Davies for boards up to 236: reflected pairs with a queen in the centre and two on the edges (`src/chetyre.py`), or reflected pairs and a queen in the corner (`src/ugol.py`). In the first one all paths of pairs are closed, so every solution of the pairs gives queens. Placements in [chetnye](chetnye), each checked by both programs: 252, 268, 280, 288, 292, 300, 308, 312, 320-328, 340, 352, 360, 368, 372, 380, 392, 400, 408, 412, 420, 432, 452, 472, 492, 500, 504, 512, 524, 532, 544, 552, 564, 584, 592, 596, 604, 612, 624, 632, 644, 652, 664, 676, 684, 696, 704, 716, 736-744, 756, 776, 784, 796, 828, 848, 868, 888, 980, 1080, 1100, 1160.

**n = 4k+3.** The rarest kind. A placement symmetric about the centre leaves only one diagonal label free, and it exists only if a certain number is a perfect square: up to 1800 this happens for 24 boards, and most of those have no fractional solution (`src/tri.py`). Found here so far (some with less symmetric cores): 211, 223, 239, 271, 295, 311, 315, 323-331, 347, 363, 367, 443.
