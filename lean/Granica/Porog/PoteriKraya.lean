import Granica.Porog.Osnova11
import Granica.Porog.Sborka

/-!
# Сплошные края: потери двух противоположных строк (splosh.md, раздел 1)
-/

namespace Granica.Porog

open Finset

/-- Прямые, не задевающие край, стоят по 2. -/
private theorem mimo (W : Finset ℤ) (h : ℤ → ℤ) (l r : ℤ) (h2 : ∀ s, h s ≤ 2) (h0 : ∀ s, s < l ∨ r < s → h s = 0) :
    2 * ((W.filter fun u => u < l ∨ r < u).card : ℤ) ≤ ∑ s ∈ W, (2 - h s) := by
  have e : 2 * ((W.filter fun u => u < l ∨ r < u).card : ℤ) = ∑ s ∈ W.filter fun u => u < l ∨ r < u, (2 - h s) := by
    rw [sum_congr rfl fun s hs => by rw [h0 s (mem_filter.1 hs).2], sum_const, nsmul_eq_mul]
    ring
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ => by linarith [h2 s]

theorem lemma_poteri_kraya : LemmaPoteriKraya := by
  intro E F U V a b c t hN hE hF hab hct
  obtain ⟨kn, kT⟩ := krayChast E F U V a b c t hN hE hF hab hct
  have hb := kray_ravenstvo E F U V a b c t hE hF hab hct
  constructor
  · -- обе строки лежат на краю и не пересекаются
    set G := (Icc a b).image (fun x => ((x, c) : ℤ × ℤ)) ∪ (Icc a b).image fun x => (x, t) with hG
    have hd : Disjoint ((Icc a b).image (fun x => ((x, c) : ℤ × ℤ))) ((Icc a b).image fun x => (x, t)) := by
      rw [disjoint_left]
      intro P h1 h2
      obtain ⟨x, _, rfl⟩ := mem_image.1 h1
      obtain ⟨y, _, h⟩ := mem_image.1 h2
      exact hct.ne' (congrArg Prod.snd h)
    have hs : G ⊆ granitsa a b c t := by
      intro P hP
      rcases mem_union.1 hP with h | h <;> obtain ⟨x, hx, rfl⟩ := mem_image.1 h <;>
        rw [granitsa, mem_filter, mem_product]
      · exact ⟨⟨hx, mem_Icc.2 ⟨le_rfl, hct.le⟩⟩, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨⟨hx, mem_Icc.2 ⟨hct.le, le_rfl⟩⟩, Or.inr (Or.inr (Or.inr rfl))⟩
    have h1 : ∑ P ∈ G, poterya E F U V P = potStr E U V a b c + potStr E U V a b t := by
      rw [hG, sum_union hd, sum_image (fun x _ y _ h => congrArg Prod.fst h),
        sum_image (fun x _ y _ h => congrArg Prod.fst h)]
      exact congrArg₂ _ (sum_congr rfl fun x _ => poterya_stroka hF.levyj x)
        (sum_congr rfl fun x _ => poterya_stroka hF.pravyj x)
    have h2 := sum_le_sum_of_subset_of_nonneg hs fun P hP _ => kn P hP
    have pS := fun s => (popadaniya a b c t s hab hct).1
    have pD := fun s => (popadaniya a b c t s hab hct).2
    have hU := mimo U (popadS a b c t) (a + c) (b + t) (fun s => by rw [pS]; split_ifs <;> norm_num)
      fun s hs => by rw [pS, ite_eq_left hs]
    have hV := mimo V (popadD a b c t) (c - b) (t - a) (fun s => by rw [pD]; split_ifs <;> norm_num)
      fun s hs => by rw [pD, ite_eq_left hs]
    linarith
  · have hs : (Icc c t).image (fun y => ((a, y) : ℤ × ℤ)) ⊆ granitsa a b c t := by
      intro P hP
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hP
      rw [granitsa, mem_filter, mem_product]
      exact ⟨⟨mem_Icc.2 ⟨le_rfl, hab.le⟩, hy⟩, Or.inl rfl⟩
    have h := kT _ hs
    rw [sum_image fun x _ y _ h => congrArg Prod.snd h] at h
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun y _ => ?_
    have : ind E a = 1 := ite_eq_left hE.levyj
    simp only [poterya, this, one_mul]

end Granica.Porog

#print axioms Granica.Porog.lemma_poteri_kraya
