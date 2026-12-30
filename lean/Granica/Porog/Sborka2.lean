import Granica.Porog.Sborka
import Granica.Porog.Svedenie2
import Granica.Porog.Kvadrat
import Granica.Porog.Dyra
import Granica.Porog.Dalyokie
import Granica.Porog.BezPromezhutka
import Granica.Porog.VTochke

/-!
# Порог: сборка второго круга

Каждая формулировка из `Osnova2.lean` здесь безусловная теорема.
-/

namespace Granica.Porog

theorem svedenie2' : Svedenie2 := svedenie2
theorem lemmaKvadrat : LemmaKvadrat := lemma_kvadrat lemma_zazor
theorem lemmaDyra : LemmaDyra := lemma_dyra
theorem lemmaLishnie : LemmaLishnie := lemma_lishnie
theorem lemmaDalyokie : LemmaDalyokie := lemma_dalyokie
theorem lemmaUgol : LemmaUgol := lemma_ugol krayChast
theorem lemmaBezPromezhutka : LemmaBezPromezhutka := lemma_bez_promezhutka lemma_uchastok

end Granica.Porog
