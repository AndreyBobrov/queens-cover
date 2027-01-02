# Where the series n = 4k+1 ends
[Русская версия](granica.md)

**Theorem.** Let n = 4k+1 > 2345 and place (n+1)/2 = 2k+1 queens on the n×n board so that all rows of one parity and all columns of one (possibly different) parity are occupied. Then the queens do not dominate the board.

In the terms of Kong and Neuhaus: for n = 4k+1 > 2345 there is no *orthodox cover* of the queen's graph Qₙ with (n+1)/2 queens. Queens may attack each other. Below we call the parity assumption *condition O*. The theorem does not say that (n+1)/2 queens suffice on board 2345 itself; that is open. The largest board solved so far is 2033.

**Status.** The argument and the first set of programs were found by the AI model Gemini (Google) in answer to a task we wrote; the AI model Claude (Anthropic) checked them with separately written programs. There has been no peer review. The theorem is fully verified in Lean 4: [lean/README.en.md](lean/README.en.md). The Lean proof also replaces most of the enumeration in Section 4 by an argument. If you find a mistake, please open an issue.

**Earlier work.** That the series is finite was proved before us:
- Y. Kong ([arXiv 2609.01513](https://arxiv.org/abs/2609.01513), September 2026, Theorem 2.3): under condition O and for n >= 400001 more than (1/2 + 1/80000)n - 2 queens are needed, so (n+1)/2 are not enough. This was the first explicit threshold, and the proof is formalised in Lean.
- S. Korsky ([Hexagon 2612.00069](https://hexagonmath.org/2612.00069v1)), Babichev and Babicheva ([arXiv 2612.30243](https://arxiv.org/abs/2612.30243)) and Y. Kong ([queen-domination-limit](https://github.com/YixiangKong/queen-domination-limit), Lean), all December 2026: without condition O, for all sufficiently large n, with no threshold given.

Here the threshold under condition O goes down from 400001 to 2345. We found no smaller threshold elsewhere (search of 29 December 2026). We have not re-checked the proofs of others. Without condition O we have an explicit threshold for n >= 2801: [porog28.md](dokazatelstva/porog28.md) (in Russian, not yet read by a human; the earlier thresholds are 400 001 in [porog400.md](dokazatelstva/porog400.md), 960 001 in [porog960.md](dokazatelstva/porog960.md), 2 000 001 in [porog2m.md](dokazatelstva/porog2m.md), 6·10^7 in [porog7.md](dokazatelstva/porog7.md) and 2.8·10^12 in [porog12.md](dokazatelstva/porog12.md)).

**Check it yourself.** `mkdir -p build && g++ -O3 -march=native -std=c++17 dokazatelstva/src/granica/granica_proverka.cpp -o build/granica_proverka -lpthread`, then `build/granica_proverka 2349 2709 111 10 1` (all types) and `build/granica_proverka 2713 3633 011 10 1` (types 11 and 10), together a few minutes on 10 threads; `python3 dokazatelstva/src/granica/granica_dok.py` takes a fraction of a second.

## 1. Which lines can be occupied
Put the origin at the centre; x and y run from -2k to 2k, d = y - x, s = x + y. Each of the four families of lines carries 2k+1 queens, counted with repetition. Always:
- sum of d = sum of y - sum of x, and sum of s = sum of x + sum of y;
- 2·(sum of x²) + 2·(sum of y²) = (sum of d²) + (sum of s²) (the parallelogram law, Weakley);
- every square whose row and column are both empty lies on an occupied diagonal.

By the parity of the occupied columns and rows there are three types, up to rotation and reflection: 00 (even, even), 11 (odd, odd) and 10 (mixed). Type 00 has no spare rows or columns. Type 11 has one excess column α and one excess row β; type 10 has only an excess column.

In the notation of Östergård and Weakley, type 00 consists of 0-covers and type 11 of 1-covers. The number of excess lines below corresponds to their constructions with e = f and e = f+2 (type 00) and e = f+1 (type 11).

**Lemma on gaps.** Split the diagonals into classes within which they meet in squares with empty row and column: by the parity of d/2 and s/2 (types 00 and 11), by the residue modulo 4 (type 10). In a class take the unoccupied D* and S* nearest to the centre.
- *Ordinary case:* the square (D*, S*) is off the board. Then all difference diagonals nearer than D* are occupied, and so are all sum diagonals that still meet D* on the board. Their total number is constant; only the point of division moves.
- *Special case:* the square (D*, S*) is on the board. Then it must lie in the excess column or row, and for a given S* there are at most two such diagonals. So within the board there are at most two gaps on each side, and they lie at the very end of the segment.

Counting the required lines against 2k+1 gives:
- **type 00:** exactly four excess lines remain: either ±t among the differences and ±u among the sums, or four sums adding up to zero (or four differences, by reflection);
- **type 11:** at most four excess lines. α and β of different parity occur only for n = 5. Two queens on odd diagonals occur only for α = β = ±2k and rare n (5, 13, 41, 145, 533, 1981, ...);
- **type 10:** at most two excess lines.

The numbers of the excess lines are then restricted by their sum and sum of squares. So for each board the list of line sets is finite and can be written out in full.

**Checking the list.** Two separately written programs give the same list on all boards from 5 to 125. A blind enumeration that does not use the lemma agrees with them up to 69. All covers satisfying condition O on boards 5, 9, 13, 17 (and types 00 and 10 on board 21), found by enumerating the queens themselves, are in the list. So are the line sets of 363 solved boards.

## 2. How a line set is refuted
Give every occupied line a weight. A queen stands on four occupied lines, so the sum of the line weights (with repetition) equals the sum of the weights of the queens' squares, where the weight of a square is the sum of its four line weights. If every square has weight at most 1 while the lines together have more than 2k+1, there is no placement.

One formula gives the weights for all boards. For rows and columns use c(u), u = |x|/2k; for diagonals of the short class S(t), of the long class L(t), t = |d|/2k:

    p0 = r1·u²             pH = 1/4 - r2·(u-m)²       ps = 0.1376 + r1·(u-w)²
    qi = 0.0898 + r2·t²/2  qm = 0.4312 - r1·(t-w)²/2  qo = 0.4102 + r2·(t-2m)²/2
    r1 = 2.1419   r2 = 1.2249   m = 0.5484   w = 0.923

    c = p0 up to its second intersection with pH (0.268), then the smaller of pH and ps
    L = qi up to 0.662, qm up to 0.912, then qo
    S = the larger of 0 and 1/2 - r1·t²/2, and for t >= 2m: r2·(t-2m)²/2

**Lemma.** For 0 <= u <= v <= 1 both sums c(u) + c(v) + L(v-u) + L(v+u) and c(u) + c(v) + S(v-u) + S(v+u) are at most 1.

*Proof.* Three identities hold (the constants above are rounded): pH(u)+pH(v)+qi(v-u)+qo(v+u) = 1; p0(u)+ps(v)+qm(v-u)+qm(v+u) = 1; p0(u)+p0(v)+(1/2-r1(v-u)²/2)+(1/2-r1(v+u)²/2) = 1. The relevant intersections are p0 = pH at 0.131 and 0.268; qi = qm at 0.512 and 0.662; qo = qm at 0.912 and 1.060. Everywhere L <= qi and L <= qo, and between 0.512 and 1.060 also L <= qm; c <= p0, c <= 1/4, and for u >= 0.131 also c <= pH.
- Long diagonals, u >= 0.131: the first identity.
- Long diagonals, u < 0.131 and v from 0.643 to 0.929: the second. For smaller v use qi twice, for larger v use qo twice; the maxima are 0.984 and 0.986. If v < 0.131 too, the sum is below 0.31.
- Short diagonals, u+v <= 0.683: the third. From there to 2m: 1/4 + 1/4 + 1/2. For u+v > 2m and u >= 0.131: c(u)+c(v) <= 1/2 - r2(v-u)²/2 - r2(u+v-2m)²/2, and the last term cancels S(v+u). For u < 0.131 the sum is below 0.29. ∎

For every queen of type 00, and for all but one or two queens of types 11 and 10, the two diagonals are both short or both long, so the lemma applies. The remaining one or two queens are treated separately.

## 3. All large boards
As k grows, the short lines take the share b0 = 1 - 1/√3 and the long ones 1 + 1/√3; this follows from the parallelogram law. The total weight of the lines is 2k·I plus corrections, where

    I = 2∫c + ∫L (from 0 to 1+1/√3) + ∫S (from 0 to 1-1/√3) >= 1.0014006.

The surplus 2k·0.0014 grows with the board, while the corrections are bounded:
- one may add λu² to the row and column weights and subtract λt²/2 from the diagonal weights: by the parallelogram law the total does not change. With λ = 0.2104, moving the boundary between the short and the long class costs almost nothing;
- an excess line takes away at most 0.1528;
- replacing sums by integrals, and the deviation of the share from b0, cost C1/k + C2/k².

`dokazatelstva/src/granica/granica_dok.py` computes all this in exact fractions:

| line sets | impossible for n >= |
|---|---:|
| type 00, excess ±t and ±u | 2713 |
| type 00, four excess sums | 2669 |
| type 11 | 3637 |
| type 10 | 1997 |

## 4. The remaining boards
From 2349 to 2709 for type 00, and from 2349 to 3633 for types 11 and 10, every line set was checked separately in integers: the weights are multiplied by 10⁷ and rounded down, and max(0, weight of the square) is summed over all admissible squares. There are 30972 + 2185 + 4 = 33161 sets, and the same formula refutes them all. Two independent computations gave the same numbers. ∎

## 5. What remains
- **Condition O.** For 2k+1 queens and n >= 17 a violation forces an almost exact balance: among the empty rows, the empty columns, the occupied sums and the occupied differences, even and odd ones number about k each (within 3). Babichev and Babicheva ([2026](https://arxiv.org/abs/2612.30243), Theorem 1.4) prove that violations do not occur for sufficiently large n, without a threshold; Kong has a Lean proof (Conjecture 5.1 in the thesis of Neuhaus). A full enumeration without condition O (`dokazatelstva/src/perebor/bez_chetnosti.cpp`): on board 17, 12 of the 124 placements violate it, and all 12 occupy the rows and columns from -3 to 3 and the diagonals from -4 to 4; on board 21 none of the 160 placements does; on boards 25, 29, 33, 37 and 41 there are none either (a faster version, `dokazatelstva/src/perebor/bez_chetnosti_b.cpp`; proofs of its cuts in [otsevy.md](dokazatelstva/otsevy.md), in Russian). For placements with such lines (rows and columns up to k-1, diagonals up to k) the parallelogram law gives 2k² - 9k + 1 <= 0, that is n <= 17. Our explicit threshold above which there are no violations is 2801, see [porog28.md](dokazatelstva/porog28.md) (in Russian; the earlier ones are 3201 in [porog3.md](dokazatelstva/porog3.md), 6001 in [porog6.md](dokazatelstva/porog6.md), 14 001 in [porog14.md](dokazatelstva/porog14.md), 80 001 in [porog80.md](dokazatelstva/porog80.md), 160 001 in [porog160.md](dokazatelstva/porog160.md), 320 001 in [porog320.md](dokazatelstva/porog320.md), 400 001 in [porog400.md](dokazatelstva/porog400.md), 960 001 in [porog960.md](dokazatelstva/porog960.md), 2 000 001 in [porog2m.md](dokazatelstva/porog2m.md), 6·10^7 in [porog7.md](dokazatelstva/porog7.md), 2.8·10^12 in [porog12.md](dokazatelstva/porog12.md) and 10^(1.5·10^15) in [porog.md](dokazatelstva/porog.md)). Between 41 and that number the question is open; for the structure of possible violations see [stroenie.md](dokazatelstva/stroenie.md) (in Russian).
- **Boards from 1501 to 2345** (under condition O): 29 are solved, 149 impossible, 34 open. The weights of section 2 refute almost all line sets; for 78 more sets the weights were fitted separately and are stored in `sertifikaty/n4k1_1501_2345.jsonl.gz` (line number and multiplicity, then weights; checked by `dokazatelstva/src/granica/proverka_sert41.py`, which needs numpy). Each open board has a line set with a fractional solution, so weights cannot refute it.
  - Open: 1501, 1521, 1541, 1573, 1577, 1589, 1605, 1609, 1613, 1629, 1633, 1637, 1649, 1657, 1665, 1669, 1717, 1725, 1733, 1745, 1753, 1761, 1801, 1829, 1869, 1877, 1909, 2021, 2253, 2293, 2297, 2333, 2337, 2345.
  - Impossible: 1549, 1569, 1597, 1617, 1625, 1653, 1673, 1681, 1685, 1693, 1701, 1705, 1709, 1713, 1721, 1729, 1737, 1741, 1749, 1757, 1769, 1773, 1777, 1781, 1785, 1793, 1797, 1805, 1809, 1813, 1817, 1821, 1825, 1833, 1837, 1841, 1845, 1849, 1853, 1857, 1861, 1865, 1873, 1881, 1885, 1889, 1893, 1897, 1901, 1905, 1913, 1917, 1921, 1925, 1929, 1933, 1937, 1941, 1945, 1949, 1953, 1957, 1961, 1965, 1969, 1973, 1977, 1985, 1989, 1997, 2001, 2005, 2009, 2013, 2017, 2025, 2029, 2037, 2041, 2045, 2049, 2053, 2057, 2061, 2065, 2069, 2073, 2077, 2081, 2085, 2089, 2093, 2097, 2101, 2105, 2109, 2113, 2117, 2121, 2125, 2129, 2133, 2137, 2141, 2145, 2149, 2153, 2157, 2161, 2165, 2169, 2173, 2177, 2181, 2185, 2189, 2193, 2197, 2201, 2205, 2209, 2213, 2217, 2221, 2225, 2229, 2233, 2237, 2241, 2245, 2249, 2257, 2261, 2265, 2269, 2273, 2277, 2281, 2285, 2289, 2301, 2305, 2309, 2313, 2317, 2321, 2325, 2329, 2341.
  - From 1501 on, types 11 and 10 are never possible; from 1805 on, neither are sets with four excess sums.
