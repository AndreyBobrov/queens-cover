import Granica.Porog.Sborka4
import Granica.Porog.Razmery
import Granica.Porog.Dalnie
import Granica.Porog.LemmaC

/-!
# Порог 400 001: сборка пятого круга

-/

namespace Granica.Porog

theorem lemmaRazmery : LemmaRazmery := lemma_razmery
theorem lemmaByudzhet : LemmaByudzhet := lemma_byudzhet
theorem lemmaDalnie : LemmaDalnie := lemma_dalnie krayChast
theorem lemmaDveStrokiVerh : LemmaDveStrokiVerh := lemma_dve_stroki_verh krayChast
theorem lemmaC : LemmaC := lemma_c

end Granica.Porog
