import Granica.Porog.Sborka9
import Granica.Porog.Splosh
import Granica.Porog.KrajSplosh
import Granica.Porog.Otrezki
import Granica.Porog.Serediny
import Granica.Porog.Potentsial

/-!
# Сплошные края: теорема без допущений

`net_so_sploshnymi_krayami`: если с каждой стороны доски 19 крайних свободных линий идут подряд, то 2k+1 ферзей
не накрывают доску n = 4k+1 >= 2349 без условия чётности. Перелив и другие недоказанные оценки не используются.
-/

namespace Granica.Porog

open Finset

theorem splosh587 : SploshDo 587 :=
  splosh_587 lemma_kraj_niz lemma_kraj_verh lemma_otrezki lemma_serediny lemma_osi lemma_kuski lemma_ferzi

/-- **Сплошные края.** Пусть n = 4k+1 ≥ 2349 и 2k+1 ферзей накрывают доску n×n, но заняты не все столбцы одной
чётности или не все строки одной чётности. Тогда хотя бы с одной стороны 19 крайних свободных линий не идут подряд.
English: for n = 4k+1 ≥ 2349, if 2k+1 queens dominate the board without the parity condition, then on at least one
of the four sides the 19 outermost empty lines are not consecutive. No unproved hypotheses. -/
theorem net_so_sploshnymi_krayami (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : C.card = 2 * k + 1)
    (hN : Nakryvaet (4 * k + 1) C) (hO : ¬ SUsloviemO (4 * k + 1) C) (a₁ a₂ b₁ b₂ : ℤ)
    (hA : Kraya (svobStolbtsy k C) a₁ a₂) (hB : Kraya (svobStroki k C) b₁ b₂) :
    ¬ ∀ i, 0 ≤ i → i ≤ 18 → a₁ + i ∈ svobStolbtsy k C ∧ a₂ - i ∈ svobStolbtsy k C ∧
      b₁ + i ∈ svobStroki k C ∧ b₂ - i ∈ svobStroki k C :=
  fun hs => splosh587 k C a₁ a₂ b₁ b₂ hk ⟨hC, hN, hO⟩ hA hB hs

end Granica.Porog

#print axioms Granica.Porog.net_so_sploshnymi_krayami
