import Granica.Porog.Osnova10
import Granica.Porog.VTochke

/-!
# Леммы 19 и 20' в числах

Лемма 20', пункт 2 (строки p, p+u, p+v, p+u+v) доказана с двумя потерями вместо трёх:
чистота самого столбца `x` не нужна, хватает того, что клетка (x, p) накрыта.
-/

namespace Granica.Porog

open Finset

private theorem ind_dva (S : Finset ℤ) (x : ℤ) : ind S x = 0 ∨ ind S x = 1 := by
  unfold ind; split <;> simp

private theorem ind_da {S : Finset ℤ} {x : ℤ} (h : x ∈ S) : ind S x = 1 := by simp [ind, h]
private theorem ind_net {S : Finset ℤ} {x : ℤ} (h : x ∉ S) : ind S x = 0 := by simp [ind, h]

/-- Места с потерей на строке `p`. -/
private def poteri (A S D : Finset ℤ) (a b p : ℤ) : Finset ℤ :=
  (Icc a b).filter fun x => otkl A S D p x ≠ 0

private theorem otkl_neotr {A B S D : Finset ℤ} {p : ℤ} (hN : Nakryto A B S D) (hp : p ∈ B) (x : ℤ) :
    0 ≤ otkl A S D p x := by
  unfold otkl
  rcases ind_dva S (x + p) with h | h <;> rcases ind_dva D (p - x) with h' | h' <;>
    rcases ind_dva A x with h'' | h'' <;> try omega
  have hx : x ∈ A := by
    by_contra hx; rw [ind_net hx] at h''; omega
  rcases hN x hx p hp with q | q
  · rw [ind_da q] at h; omega
  · rw [ind_da q] at h'; omega

private theorem poteri_card {A B S D : Finset ℤ} {p : ℤ} (hN : Nakryto A B S D) (hp : p ∈ B) (a b : ℤ) :
    ((poteri A S D a b p).card : ℤ) ≤ ∑ x ∈ Icc a b, otkl A S D p x := by
  have h1 : ((poteri A S D a b p).card : ℤ) = ∑ x ∈ poteri A S D a b p, (1 : ℤ) := by simp
  rw [h1]
  calc ∑ x ∈ poteri A S D a b p, (1 : ℤ) ≤ ∑ x ∈ poteri A S D a b p, otkl A S D p x := by
        apply sum_le_sum
        intro x hx
        have h2 := (mem_filter.mp hx).2
        have h3 := otkl_neotr hN hp x
        omega
    _ ≤ ∑ x ∈ Icc a b, otkl A S D p x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => otkl_neotr hN hp x

/-- В точке, клетка (x, p) накрыта суммой. -/
private theorem tochka_summa {A S D : Finset ℤ} {p u v x : ℤ} (hs : x + p ∈ S)
    (h0 : otkl A S D p (x - u) = 0) :
    razn S D p (p + u) (x - u) = 1 ∨ razn S D p (p + (u + v)) (x - (u + v)) = 1 ∨
      razn S D p (p + v) (x - (u + v)) = -1 := by
  have a1 : x - u + (p + u) = x + p := by ring
  have a2 : x - (u + v) + (p + (u + v)) = x + p := by ring
  have a3 : x - (u + v) + (p + v) = x - u + p := by ring
  simp only [razn, otkl, ind_da hs, a1, a2, a3] at *
  rcases ind_dva A (x - u) with h | h <;> rcases ind_dva D (p - (x - u)) with h' | h' <;>
    rcases ind_dva D (p - (x - (u + v))) with h'' | h'' <;>
    rcases ind_dva S (x - u + p) with h3 | h3 <;> omega

/-- В точке, клетка (x, p) накрыта разностью. -/
private theorem tochka_raznost {A S D : Finset ℤ} {p u v x : ℤ} (hd : p - x ∈ D)
    (h0 : otkl A S D p (x + u) = 0) :
    razn S D p (p + u) x = -1 ∨ razn S D p (p + (u + v)) x = -1 ∨
      razn S D p (p + v) (x + (u + v) - v) = 1 := by
  have a1 : x + (p + u) = x + u + p := by ring
  have a2 : x + (u + v) - v = x + u := by ring
  have a3 : x + u + (p + v) = x + (p + (u + v)) := by ring
  simp only [razn, otkl, ind_da hd, a1, a2, a3] at *
  rcases ind_dva A (x + u) with h | h <;> rcases ind_dva S (x + u + p) with h' | h' <;>
    rcases ind_dva S (x + (p + (u + v))) with h'' | h'' <;>
    rcases ind_dva D (p - (x + u)) with h3 | h3 <;> omega

/-- Лемма 20', пункт 2, с двумя потерями; условия `v ≥ 1` и `Kraya` не нужны. -/
theorem trojka_chislo_dve (k : ℕ) (A B S D : Finset ℤ) (a b p u v : ℤ) (hN : Nakryto A B S D)
    (hp : p ∈ B) (hu : 0 ≤ u) (huk : u ≤ k) (huv : 0 ≤ u + v) :
    ((seredina k A a b).card : ℤ) ≤ dve k S D a b p u + dve k S D a b p v + dve k S D a b p (u + v)
      + 2 * (u + v) + 2 * ∑ x ∈ Icc a b, otkl A S D p x := by
  classical
  have hP := poteri_card hN hp a b
  set P := poteri A S D a b p with hPd
  set M := Ioo (a + (k : ℤ)) (b - k) with hM
  let F : ℤ → Finset ℤ := fun m => M.filter fun x => razn S D p (p + m) x = -1
  let H : ℤ → Finset ℤ := fun m => M.filter fun x => razn S D p (p + m) (x - m) = 1
  have hsub : seredina k A a b ⊆ (F u ∪ H u) ∪ (F (u + v) ∪ H (u + v)) ∪
      ((F v).image (· + (u + v)) ∪ (H v).image (· - (u + v))) ∪
      (Ioc (a + k) (a + k + (u + v)) ∪ Ico (b - k - (u + v)) (b - k)) ∪
      (P.image (· + u) ∪ P.image (· - u)) := by
    intro x hx
    obtain ⟨hxA, h1, h2⟩ := mem_filter.mp hx
    have hxM : x ∈ M := mem_Ioo.mpr ⟨h1, h2⟩
    by_cases hs : x + p ∈ S
    · by_cases h0 : otkl A S D p (x - u) = 0
      · rcases tochka_summa (v := v) hs h0 with h | h | h
        · have : x ∈ H u := mem_filter.mpr ⟨hxM, h⟩
          simp only [mem_union]; tauto
        · have : x ∈ H (u + v) := mem_filter.mpr ⟨hxM, h⟩
          simp only [mem_union]; tauto
        · by_cases hg : x ≤ a + k + (u + v)
          · have : x ∈ Ioc (a + (k : ℤ)) (a + k + (u + v)) := mem_Ioc.mpr ⟨h1, hg⟩
            simp only [mem_union]; tauto
          · have : x ∈ (F v).image (· + (u + v)) :=
              mem_image.mpr ⟨x - (u + v), mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, h⟩, by ring⟩
            simp only [mem_union]; tauto
      · have : x ∈ P.image (· + u) :=
          mem_image.mpr ⟨x - u, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h0⟩, by ring⟩
        simp only [mem_union]; tauto
    · have hd : p - x ∈ D := (hN x hxA p hp).resolve_left hs
      by_cases h0 : otkl A S D p (x + u) = 0
      · rcases tochka_raznost (v := v) hd h0 with h | h | h
        · have : x ∈ F u := mem_filter.mpr ⟨hxM, h⟩
          simp only [mem_union]; tauto
        · have : x ∈ F (u + v) := mem_filter.mpr ⟨hxM, h⟩
          simp only [mem_union]; tauto
        · by_cases hg : b - k - (u + v) ≤ x
          · have : x ∈ Ico (b - (k : ℤ) - (u + v)) (b - k) := mem_Ico.mpr ⟨hg, h2⟩
            simp only [mem_union]; tauto
          · have : x ∈ (H v).image (· - (u + v)) :=
              mem_image.mpr ⟨x + (u + v), mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, h⟩, by ring⟩
            simp only [mem_union]; tauto
      · have : x ∈ P.image (· - u) :=
          mem_image.mpr ⟨x + u, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h0⟩, by ring⟩
        simp only [mem_union]; tauto
  have c0 := card_le_card hsub
  have c1 := card_union_le ((F u ∪ H u) ∪ (F (u + v) ∪ H (u + v)) ∪
      ((F v).image (· + (u + v)) ∪ (H v).image (· - (u + v))) ∪
      (Ioc (a + k) (a + k + (u + v)) ∪ Ico (b - k - (u + v)) (b - k)))
      (P.image (· + u) ∪ P.image (· - u))
  have c2 := card_union_le ((F u ∪ H u) ∪ (F (u + v) ∪ H (u + v)) ∪
      ((F v).image (· + (u + v)) ∪ (H v).image (· - (u + v))))
      (Ioc (a + (k : ℤ)) (a + k + (u + v)) ∪ Ico (b - k - (u + v)) (b - k))
  have c3 := card_union_le ((F u ∪ H u) ∪ (F (u + v) ∪ H (u + v)))
      ((F v).image (· + (u + v)) ∪ (H v).image (· - (u + v)))
  have c4 := card_union_le (F u ∪ H u) (F (u + v) ∪ H (u + v))
  have c5 := card_union_le (F u) (H u)
  have c6 := card_union_le (F (u + v)) (H (u + v))
  have c7 := card_union_le ((F v).image (· + (u + v))) ((H v).image (· - (u + v)))
  have c8 := card_union_le (Ioc (a + (k : ℤ)) (a + k + (u + v))) (Ico (b - k - (u + v)) (b - k))
  have c9 := card_union_le (P.image (· + u)) (P.image (· - u))
  have i1 : ((F v).image (· + (u + v))).card ≤ (F v).card := card_image_le
  have i2 : ((H v).image (· - (u + v))).card ≤ (H v).card := card_image_le
  have i3 : (P.image (· + u)).card ≤ P.card := card_image_le
  have i4 : (P.image (· - u)).card ≤ P.card := card_image_le
  have l1 : ((Ioc (a + (k : ℤ)) (a + k + (u + v))).card : ℤ) = u + v := by
    rw [Int.card_Ioc, Int.toNat_of_nonneg (by omega)]; ring
  have l2 : ((Ico (b - (k : ℤ) - (u + v)) (b - k)).card : ℤ) = u + v := by
    rw [Int.card_Ico, Int.toNat_of_nonneg (by omega)]; ring
  have d (m : ℤ) : dve k S D a b p m = (F m).card + (H m).card := rfl
  rw [d u, d v, d (u + v)]
  push_cast
  omega

theorem lemma_trojka_chislo : LemmaTrojkaChislo := by
  intro k A B S D a b p u v hN _ hp hu huk hv
  have h := trojka_chislo_dve k A B S D a b p u v hN hp (by omega) huk (by omega)
  have hR : 0 ≤ ∑ x ∈ Icc a b, otkl A S D p x := sum_nonneg fun x _ => otkl_neotr hN hp x
  linarith

theorem lemma_tri_stroki_chislo : LemmaTriStrokiChislo := by
  classical
  intro k A B S D a b p q r hN hK hp
  have hP := poteri_card hN hp a b
  have hsub : seredina k A a b ⊆ poteri A S D a b p ∪
      ((Ioo (a + (k : ℤ)) (b - k)).filter fun x => razn S D p q (x - (q - p)) ≠ 0) ∪
      ((Ioo (a + (k : ℤ)) (b - k)).filter fun x => razn S D p r x ≠ 0) ∪
      ((Ioo (a + (k : ℤ)) (b - k)).filter fun x => razn S D q r x ≠ 0) := by
    intro x hx
    obtain ⟨hxA, h1, h2⟩ := mem_filter.mp hx
    have hxM : x ∈ Ioo (a + (k : ℤ)) (b - k) := mem_Ioo.mpr ⟨h1, h2⟩
    have hxI : x ∈ Icc a b := mem_Icc.mpr (hK.mezhdu x hxA)
    simp only [mem_union, poteri, mem_filter, hxM, hxI, true_and]
    by_contra hn
    push Not at hn
    obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := hn
    exact tri_stroki A S D p q r x hxA g0 g1 g2 g3
  have c0 := card_le_card hsub
  have c1 := card_union_le (poteri A S D a b p ∪
      ((Ioo (a + (k : ℤ)) (b - k)).filter fun x => razn S D p q (x - (q - p)) ≠ 0) ∪
      ((Ioo (a + (k : ℤ)) (b - k)).filter fun x => razn S D p r x ≠ 0))
      ((Ioo (a + (k : ℤ)) (b - k)).filter fun x => razn S D q r x ≠ 0)
  have c2 := card_union_le (poteri A S D a b p ∪
      ((Ioo (a + (k : ℤ)) (b - k)).filter fun x => razn S D p q (x - (q - p)) ≠ 0))
      ((Ioo (a + (k : ℤ)) (b - k)).filter fun x => razn S D p r x ≠ 0)
  have c3 := card_union_le (poteri A S D a b p)
      ((Ioo (a + (k : ℤ)) (b - k)).filter fun x => razn S D p q (x - (q - p)) ≠ 0)
  omega

#print axioms lemma_trojka_chislo
#print axioms lemma_tri_stroki_chislo
#print axioms trojka_chislo_dve

end Granica.Porog
