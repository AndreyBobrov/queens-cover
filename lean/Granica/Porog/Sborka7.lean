import Granica.Porog.Sborka6
import Granica.Porog.BezPromezhutka2
import Granica.Porog.Kollaps2
import Granica.Porog.TriStrokiPodryad

/-!
# Порог 320 001: сборка седьмого круга

`kollaps_ot_3500`: теорема K' (коллапс) без сокращений, при k ≥ 3500 вместо 100000.
-/

namespace Granica.Porog

open Finset

theorem bezPromezhutka444 : BezPromezhutkaDo 444 := bez_promezhutka_444 lemma_uchastok
theorem kollaps3500 : KollapsDo 3500 :=
  kollaps_do_3500 svedenie2 lemmaKvadrat lemmaDyra lemmaUgol lemma_promezhutok bezPromezhutka444
    lemma_polovina lemmaLishnie lemmaDalyokie
theorem seredina3500 : SeredinaDo 3500 := seredina_do (by norm_num) svedenie2 kollaps3500
theorem lemmaTriPodryad : LemmaTriPodryad := lemma_tri_podryad
theorem teoremaTri : TeoremaTri := teorema_tri

/-- **Коллапс без сокращений.** Пусть k ≥ 3500 и 2k+1 ферзей накрывают доску n×n, n = 4k+1, но заняты
не все столбцы одной чётности или не все строки одной чётности. Тогда свободных столбцов и строк,
которые дальше k от обоих крайних свободных, вместе больше k - 47.
English: the collapse theorem for every k ≥ 3500 (n ≥ 14001). -/
theorem kollaps_ot_3500 (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 3500 ≤ k) (hC : C.card = 2 * k + 1)
    (hN : Nakryvaet (4 * k + 1) C) (hO : ¬ SUsloviemO (4 * k + 1) C) (a₁ a₂ b₁ b₂ : ℤ)
    (hA : Kraya (svobStolbtsy k C) a₁ a₂) (hB : Kraya (svobStroki k C) b₁ b₂) :
    k < (seredina k (svobStolbtsy k C) a₁ a₂).card + (seredina k (svobStroki k C) b₁ b₂).card + 47 :=
  seredina3500 k C a₁ a₂ b₁ b₂ hk ⟨hC, hN, hO⟩ hA hB

end Granica.Porog
