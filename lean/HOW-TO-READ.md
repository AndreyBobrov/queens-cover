# How to read these proofs
[По-русски](CHITAT.md)

There are 21,000 lines here, and you do not need to read them in order. Two different questions: can it be trusted, and why is it true.

## To trust it: 10 minutes
Lean checks the reasoning. What a human has to check is that the statement proved is the statement claimed:
1. [`Granica/Granica2345.lean`](Granica/Granica2345.lean), theorem `granica_2345`. It is stated without abbreviations: the queens are on the board, every square is attacked or occupied, all columns and all rows of one parity are occupied; then there are more than 2k+1 queens. No other definitions are needed.
2. [`Aksiomy.lean`](Aksiomy.lean): `lake env lean Aksiomy.lean` prints the axioms behind the main theorems. Only `propext`, `Classical.choice` and `Quot.sound` should appear.
3. [`Granica/Primery.lean`](Granica/Primery.lean): the hypotheses are not vacuous; real placements on the 17×17 board satisfy them.

## To understand it: the main ideas
**The bound 2345** (6,800 lines; text: [granica.en.md](../granica.en.md)). Four steps:

| Step | Idea | Where |
|---|---|---|
| 1 | The parallelogram law 2Σx²+2Σy² = Σd²+Σs² almost determines the occupied diagonals: two intervals around the centre and at most four extra lines. | `spisok00` in `Vid00`, `Vid11.*` in `Vid11`, `Vid10.*` in `Vid10` |
| 2 | Every line gets a weight so that the four weights at any square add up to at most 1. Two short lemmas about piecewise parabolas. **The best place to start.** | `lemma_dl`, `lemma_kor` in `Vesa` (70 lines) |
| 3 | The occupied lines together weigh more than the number of queens. Contradiction. | `Ploshchad`, `Summy`, `Klasy`, `Ferzi` |
| 4 | Just above the bound there is no slack left: a short check of 30 cases and one exact sum. | `Hod00`, `Tochno599`, `Konec00` |

The rest (`Kray`, `Otklon11`, `Ocenka11`, `Net11*`, `Net10*`, `Bolshie*`) estimates correction terms: long, but no new ideas.

**Without the parity condition** (folder [`Porog`](Granica/Porog/README.md), the theorem is unfinished). The board is replaced by a system of lines: empty columns and rows, occupied sums and differences (`Linii`). There are so few occupied diagonals that squares on empty lines are almost never covered twice. Extra coverings are called *losses*; the whole border has at most eight.

| Theorem | Meaning | Where to start |
|---|---|---|
| `kollaps_ot_3500` | if the edges of the board are almost entirely empty, there is no domination | `kray_ravenstvo` (balance on the border), then `lemma_dyra` |
| `net_so_sploshnymi_krayami`, `net_pochti_sploshnyh_krayov` | the edges are never solid or almost solid | `lemma_zh1` (15 lines: a parallelogram law for truncated squares), `splosh_linii` |
| `net_reshetki` | empty lines near a corner never have a common step of 2 or more | `kuski_dyry`, then `reshetka_587` |
| `net_razrezhennyh` | the three outermost empty rows are never far apart | `lemmaDveStroki` (few bad residue classes), then `razrezh_linii`; the whole file is about 200 lines |
| `ugol_reshetka_lev_niz` | if few occupied diagonals cross a corner, the empty lines near it form an arithmetic progression with few holes | `raznosti_podgruppa` (a set with few differences is a subgroup), then `Ugol.reshetka`; about 1100 lines |
| `ugol_sploshnoj` | without the parity condition this progression must have difference 1 | `kuski_h` (a run of diagonals that stops inside the board costs losses), then `shag_dva_linii` |
| `net_ugla_lev_niz` | a corner with many empty lines is crossed by many occupied diagonals | `net_sploshnogo_ugla` (no solid corner: its neighbours would be solid too, `sosed_verh`, and four solid corners contradict `pochti_finish`) |
| `net_12_podryad`, `net_cherez_d`, `net_reshetki_i_klassa` | no 12 consecutive empty lines and no 35 empty lines with step 2, 3, 4 at an edge | tails of differences on the outermost row (`KrajBez2`), then `net_sploshnogo_ugla` |
| `net_reshetki_sil` | no long progression of empty lines after a gap near an edge | `net_trojki_sil`: runs of diagonals cannot cross the gap, and inside the board they cost losses |
| `lemma_net_pustyh` | every residue class for a small modulus contains an empty line | `asimmetriya`: the set of classes is almost symmetric about every queen |
| `okno`, `granitsy`, `ugol` | what a covering looks like where there are no losses | self-contained |

**If you read only five proofs:** `lemma_dl` and `lemma_kor` (`Vesa`), `lemma_zh1` (`Porog/Potentsial`), `sosedi` and `granitsy` (`Porog/Okno`), `asimmetriya` (`Porog/FerziPoKlassam`), `kuski_dyry` (`Porog/Dyry`).

## Files in `Porog`
- `Osnova*.lean`: definitions and statements only. `LemmaX : Prop` is a statement; `theorem lemma_x : LemmaX` in another file is its proof. This made it easy to prove lemmas independently, but the reader has to look the statement up: it is always in an `Osnova*.lean` file, see the [tables](Granica/Porog/README.md).
- `Sborka*.lean`: assembly, lemmas plugged into each other. No ideas there, except `Sborka12`.

## Glossary
Identifiers are transliterated Russian.

| Name | Meaning |
|---|---|
| `A`, `B` or `E`, `F` | empty columns and rows |
| `S`, `D` or `U`, `V` | occupied sums x+y and differences y-x |
| `Nakryto` | every square on an empty column and an empty row lies on an occupied diagonal |
| `Nakryvaet` | the queens dominate the board |
| `Narushitel` ("violator") | 2k+1 queens dominate the board n = 4k+1 without the parity condition |
| `SUsloviemO` | domination with the parity condition |
| `Kraya A a b` | a and b are the smallest and largest elements of A |
| `zapas` ("slack") | \|S\|+\|D\|+2-\|A\|-\|B\|, between 0 and 4 for a violator |
| `otkl`, `potStr`, `potStolb` | losses: of a square, a row, a column |
| `klass A m r` | elements of A congruent to r modulo m |
| `Granica`, `Porog` | bound, threshold |
| `Osnova`, `Sborka` | foundations (statements), assembly |
| `Otrazhenie`, `Perestanovka` | reflection of the board, swapping the axes |
| `Vid`, `Vesa`, `Naboru` | type (of parity pattern), weights, sets of lines |
| `stolbets`, `stroka`, `ferz`, `kletka` | column, row, queen, square |
| `niz`, `verh`, `lev`, `prav` | bottom, top, left, right |
| `net…` | "there is no…" |
| `kray`, `ugol`, `okno`, `dyra`, `reshetka` | edge, corner, window, hole, lattice |
