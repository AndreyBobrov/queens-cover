import Granica.Porog.Sborka2
import Granica.Porog.Zakon
import Granica.Porog.Kollaps
import Granica.Porog.LemmaG

/-!
# Порог: сборка третьего круга

Теорема о коллапсе и лемма о промежутке без гипотез.
-/

namespace Granica.Porog

theorem lemmaZakon : LemmaZakon :=
  lemma_zakon svedenie2 lemmaKvadrat lemmaDyra lemmaLishnie lemmaDalyokie
theorem teoremaKollaps : TeoremaKollaps :=
  teorema_kollaps svedenie2 lemmaKvadrat lemmaDyra lemmaUgol lemmaPromezhutok lemmaBezPromezhutka
    lemmaPolovina lemmaZakon
theorem teoremaSeredina : TeoremaSeredina := teorema_seredina svedenie2 teoremaKollaps
theorem lemmaG : LemmaG := lemma_g krayChast

/-- **Коллапс без сокращений.** Пусть k ≥ 100000 и 2k+1 ферзей накрывают доску n×n, n = 4k+1, но заняты
не все столбцы одной чётности или не все строки одной чётности. Тогда свободных столбцов и строк,
которые дальше k от обоих крайних свободных, вместе больше k - 47.

English: let k ≥ 100000 and let 2k+1 queens dominate the n×n board, n = 4k+1, without occupying all columns
of one parity and all rows of one parity. Then more than k - 47 empty columns and rows lie farther than k
from both extreme empty ones. -/
theorem kollaps_yavno (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 100000 ≤ k) (hC : C.card = 2 * k + 1)
    (hn : Nakryvaet (4 * k + 1) C) (hO : ¬ SUsloviemO (4 * k + 1) C) (a₁ a₂ b₁ b₂ : ℤ)
    (ha : Kraya (svobStolbtsy k C) a₁ a₂) (hb : Kraya (svobStroki k C) b₁ b₂) :
    k < (seredina k (svobStolbtsy k C) a₁ a₂).card + (seredina k (svobStroki k C) b₁ b₂).card + 47 :=
  teoremaSeredina k C a₁ a₂ b₁ b₂ hk ⟨hC, hn, hO⟩ ha hb

end Granica.Porog
