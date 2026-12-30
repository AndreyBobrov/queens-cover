# Boards n = 4k+3
[По-русски](doski-4k3.md) · [Back to the project page](../README.md)

Programs named without a folder are in `src/`, the older ones in `src/starye/`.
On these boards (n+1)/2 queens are sometimes enough and sometimes not. Below 120 the open cases are 79, 87, 95, 103, 111 and 119.

Call a placement *orthodox* if it occupies all rows of one parity and all columns of one parity. For such placements we can now decide the question board by board:

- `perebor.cpp` lists every way an orthodox placement can use its rows, columns and diagonals. A short lemma ([plan.md](plan.md), stage 5, in Russian) shows that the list is complete: an extra row or column can excuse at most two missing diagonals on each side.
- `dokazatelstvo.py` refutes a line set with one integer weight per line. Every square on four listed lines has weight sum at most 0, while the required lines add up to more than 0, which is a contradiction. The check uses integers only.

**Result.** For n = 4k+3 from 15 to 303, orthodox placements of (n+1)/2 queens

- exist for n = 19, 23, 27, 31, 39, 43, 55, 71, 83, 91, 99, 107, 115, 131, 143, 163, 183, **211**, **223**, 239, **271** and **295**. Those in bold are new;
- are undecided for n = **235, 255, 291**. Line sets survive there, so these boards are good places to search;
- do not exist for any other n in this range, **including the six open boards 79, 87, 95, 103, 111 and 119**: every line set is refuted. Certificates are in [sertifikaty](../sertifikaty).

**Beyond 303** the search with the new program found placements for **315, 323, 327, 331, 347, 363, 367 and 443**. Other boards n = 4k+3 up to 503 were tried once, briefly; most of them have no line set of the kind this program uses. Other kinds were not tried there, so nothing is claimed about those boards.

**Boards 211, 223, 271 and 295 were predicted first and found afterwards.** The list left line sets for them, and the search (`reshatel3.py`) then produced [106 queens](../rezultaty/q211_106.json), [112 queens](../rezultaty/q223_112.json), [148 queens](../rezultaty/q295_148.json) and [136 queens](../rezultaty/q271_136.json).

Tests of the list: on all boards up to 17 it contains the lines of every orthodox placement found by brute force (`v_lob.cpp`), and it contains 14 large known placements by several authors.

**What is missing for the open boards.** Non-orthodox placements still have to be excluded. S. Dubiel ([2026](https://doi.org/10.5281/zenodo.25230024)) shows that they split evenly between the two square colours, but that alone does not rule them out. Until then the answer for the six boards stays open: (n+1)/2 or one more. Nothing here has been peer reviewed.

*Correction, 26 December 2026.* An earlier version of this section used a list that contained some invalid line sets and left out some valid ones. The conclusions did not change.
