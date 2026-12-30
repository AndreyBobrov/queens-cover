import Granica.Porog.Osnova5
import Granica.Porog.Polovina

/-!
# Усиленная лемма о половине диагоналей (`LemmaPolovinaSil`)

Подсчёт тот же, что в `Polovina.lean`: левая и верхняя стороны (`levo_verh`), а для широкого
прямоугольника ещё левая и правая (`levo_pravo`). Здесь случаи не смешиваются, поэтому оценка
сильнее. Для `U` отражаем `x ↦ -x`.
-/

namespace Granica.Porog

open Finset

variable {E F U V : Finset ℤ} {a b c t : ℤ}

/-- Прямоугольник не шире, чем выше: запас входит один раз. -/
lemma polovina_uzkij (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t)
    (h : b - a ≤ t - c) :
    2 * ((V.filter (· ≤ c - a)).card : ℤ) ≤ V.card + zapas E F U V + 1 := by
  have h1 := levo_verh hN hE hF
  have h2 := le_iz_lt V (c - a)
  have h3 := lt_mono V (show c - a ≤ t - b by omega)
  unfold zapas
  omega

/-- Прямоугольник шире, чем выше: разность размеров со знаком. -/
lemma polovina_shirokij (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t)
    (h : t - c < b - a) :
    2 * ((V.filter (· ≤ c - a)).card : ℤ)
      ≤ V.card + ((E.card : ℤ) - F.card) + 2 * zapas E F U V := by
  have h1 := levo_verh hN hE hF
  have h2 := le_iz_lt V (c - a)
  have h3 := levo_pravo hN hE hF h
  unfold zapas
  omega

/-- Усиленная лемма 5, без дополнительных гипотез. -/
theorem lemma_polovina_sil : LemmaPolovinaSil := by
  intro E F U V a b c t hN hE hF
  have hN' := otrazhenie_nakryto hN
  have hE' := otrazhenie_kraya hE
  have hk : (E.image fun x => -x).card = E.card := card_image_of_injective _ neg_injective
  refine ⟨fun h => ⟨polovina_uzkij hN hE hF h, ?_⟩, fun h => ⟨polovina_shirokij hN hE hF h, ?_⟩⟩
  · have h1 := polovina_uzkij hN' hE' hF (by linarith)
    unfold zapas at h1 ⊢
    rw [hk, sub_neg_eq_add] at h1
    linarith
  · have h1 := polovina_shirokij hN' hE' hF (by linarith)
    unfold zapas at h1 ⊢
    rw [hk, sub_neg_eq_add] at h1
    linarith

end Granica.Porog

#print axioms Granica.Porog.lemma_polovina_sil
