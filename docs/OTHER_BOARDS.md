# Other boards

The search was made for boards n = 4k+1. This page collects what the same programs give for the other three kinds (since 27 December 2026).

| n | Queens | Least possible? | Boards here | Largest |
|---|---|---|---:|---:|
| 4k+1 | (n+1)/2 | yes, Weakley | 363 | 2033 |
| 4k+2 | n/2+1 | yes above 238 | 363 | 2034 |
| 4k | n/2+1 | yes above 238 | 194 | 1232 |
| 4k+3 | (n+1)/2 | yes above 11, Finozhenok and Weakley | 23 | 443 |

**Half the side is almost never enough.** An even board can be covered by n/2 queens only for n = 2, 4, 6, 10, 12, 18, 30, 130 and 238; this is a theorem of [J. Davies](https://github.com/jasondavies/queen-domination) (2026), who built on [Weakley](https://doi.org/10.37236/10617) and found the placement for 238. We did not check his proof. Our own test of fractional solutions (`src/chetnye.cpp`) agrees for the one-coloured placements: of Weakley's candidates 6, 10, 18, 30, 130 and 238 are possible, 38, 54, 142, 234, 530, 726, 870 and 938 are not. So on the even boards above 238 the numbers here are the exact domination numbers. Davies has the exact values for all even boards up to 240.

**n = 4k+2.** Take a solved board 4k+1 and put one more queen into the new corner: it covers the new row and the new column. Every such board was checked square by square (`src/dva.py`): 54, 62, 98-106, 130, 142, 154-166, 174, 182, 198-1386, 1394-1414, 1422-1434, 1442, 1450-1494, 1506-1518, 1526-1538, 1546, 1554-1566, 1582, 1586, 1594, 1602, 1622, 1642, 1646, 1662, 1678, 1690, 1698, 1766, 1790, 1982, 1994, 2034.

**n = 4k.** Two constructions, both used by Davies for boards up to 236: reflected pairs with a queen in the centre and two on the edges (`src/chetyre.py`), or reflected pairs and a queen in the corner (`src/ugol.py`). In the first one all paths of pairs are closed, so every solution of the pairs gives queens. Placements in [chetnye](../chetnye), each checked by both programs: 248, 252, 260-328, 336-440, 448-460, 468-492, 500-536, 544-552, 560-632, 640-668, 676, 684-708, 716-796, 804-828, 840-852, 860-872, 880, 888, 900-908, 920-932, 940-948, 956, 960, 968, 976-992, 1000, 1004, 1012-1028, 1040-1048, 1056-1068, 1080, 1088-1100, 1116, 1120, 1128, 1148, 1160-1168, 1176, 1180, 1188, 1200, 1212, 1232.

**n = 4k+3.** The rarest kind. A placement symmetric about the centre leaves only one diagonal label free, and it exists only if a certain number is a perfect square: up to 1800 this happens for 24 boards, and most of those have no fractional solution (`src/tri.py`). Found here so far (some with less symmetric cores): 211, 223, 239, 271, 295, 311, 315, 323-331, 347, 355, 363, 367, 431, 443.
