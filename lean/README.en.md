# The threshold 2345 in Lean 4
[Русская версия](README.md)

**How to read it:** [HOW-TO-READ.md](HOW-TO-READ.md): what to check to trust it, the main ideas, a glossary of names.

**Main theorem** ([`Granica/Granica2345.lean`](Granica/Granica2345.lean), `granica_2345`). Let n = 4k+1 > 2345. If a set of queens dominates the n×n board and occupies all columns of one parity and all rows of one (possibly different) parity, it has more than 2k+1 = (n+1)/2 queens. The hypotheses are written out in full in the statement, so it can be read without the other files. The proof for human readers is [granica.en.md](../granica.en.md).

`teorema_o_granitse` is the same theorem for `SUsloviemO`, which is Y. Kong's `Orthodox` (arXiv 2609.01513, `Definitions.lean`) under a Russian name.

- Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. All files were replayed with `leanchecker`.
- The parity condition is a hypothesis; the theorem says nothing without it. Part of the argument for large boards without the condition is formalised in [Granica/Porog](Granica/Porog/README.md); the threshold itself (now 320 001) is not yet proved in Lean.
- Names and comments are in Russian. Types 00, 11 and 10 are the parities of the occupied columns and rows.

| Step | Files |
|---|---|
| definitions, examples on board 17, centred coordinates | `Opredeleniya`, `Primery`, `Tsentr` |
| weight lemma (Section 2 of the text) | `Vesa` |
| possible line sets (Section 1) | `Naboru`, `Vid00`, `Spisok00`, `Klassy`, `Vid11*`, `Vid10` |
| lower bounds for the weight of whole classes of lines | `Ploshchad`, `Summy`, `Klasy`, `Ferzi`, `Kray` |
| type 10 | `Bolshie10`, `Osnova10`, `Net10*` |
| type 00, including a kernel-checked search for k < 640 and one exact sum (board 2397) | `Bolshie00`, `Hod00`, `Perebor00*`, `Tochno599`, `Konec00` |
| type 11 | `Storona11`, `Otklon11`, `Ocenka11`, `Net11*`, `Geom11`, `Otrazhenie11` |

**Difference from the text.** The text checks 33161 line sets one by one. In Lean most of this is replaced by an argument, and a search is needed only for type 00 on boards 2349 to 2557.

Build: Lean 4.37.1, Mathlib v4.37.1, `lake exe cache get && lake build` (2 to 3 minutes on our laptop, up to 8 GB of memory), then `lake env lean Aksiomy.lean` for the axioms.

The Lean proof was written by the AI model Claude (Anthropic); the argument it started from was found by the AI model Gemini (Google). No human expert has reviewed it.
