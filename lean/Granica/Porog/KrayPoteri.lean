import Granica.Porog.Osnova

/-!
# Потери на краю: части края, строка у края, зазор

Леммы `KrayChast` (porog.md, 2.1), `LemmaStroka` (stroenie.md, 1), `LemmaZazor` (kraya.md, 6).
-/

namespace Granica.Porog

open Finset

/-- В накрытом прямоугольнике потеря в любой точке неотрицательна. -/
lemma poterya_neotr {E F U V : Finset ℤ} (h : Nakryto E F U V) (P : ℤ × ℤ) :
    0 ≤ poterya E F U V P := by
  have hP := h P.1
  unfold poterya ind
  by_cases hx : P.1 ∈ E
  · by_cases hy : P.2 ∈ F
    · rcases hP hx P.2 hy with h1 | h1 <;> simp only [h1, hx, hy, ite_true] <;> split_ifs <;> norm_num
    · simp only [hx, hy, ite_true, ite_false]; split_ifs <;> norm_num
  · simp only [hx, ite_false]; split_ifs <;> norm_num

theorem kray_chast (h1 : Popadaniya) (h2 : KrayRavenstvo) : KrayChast := by
  intro E F U V a b c t hN hE hF hab hct
  refine ⟨fun P _ => poterya_neotr hN P, fun T hT => ?_⟩
  have hR := h2 E F U V a b c t hE hF hab hct
  have hU : 0 ≤ ∑ s ∈ U, (2 - popadS a b c t s) := by
    refine sum_nonneg fun s _ => ?_
    rw [(h1 a b c t s hab hct).1]; split_ifs <;> norm_num
  have hV : 0 ≤ ∑ d ∈ V, (2 - popadD a b c t d) := by
    refine sum_nonneg fun d _ => ?_
    rw [(h1 a b c t d hab hct).2]; split_ifs <;> norm_num
  have hS : ∑ P ∈ T, poterya E F U V P ≤ ∑ P ∈ granitsa a b c t, poterya E F U V P :=
    sum_le_sum_of_subset_of_nonneg hT fun P _ _ => poterya_neotr hN P
  linarith

/-- На занятой строке `y` потеря равна отклонению. -/
lemma poterya_stroka {E F U V : Finset ℤ} {y : ℤ} (hy : y ∈ F) (x : ℤ) :
    poterya E F U V (x, y) = otkl E U V y x := by
  have h : ind F y = 1 := ite_eq_left hy
  simp only [poterya, otkl, h, mul_one]

/-- Строки ниже `y` убраны: запас вырос на их число. -/
lemma zapas_bez_nizhnih (E F U V : Finset ℤ) (y : ℤ) :
    zapas E (F.filter (y ≤ ·)) U V = zapas E F U V + (F.filter (· < y)).card := by
  have h := card_filter_add_card_filter_not (s := F) (y ≤ ·)
  simp only [not_le] at h
  unfold zapas
  omega

theorem lemma_stroka (h : KrayChast) : LemmaStroka := by
  intro E F U V a b y hN hE hab hy hz
  obtain ⟨z, hz, hyz⟩ := hz
  have hy' : y ∈ F.filter (y ≤ ·) := mem_filter.2 ⟨hy, le_refl y⟩
  have hN' : Nakryto E (F.filter (y ≤ ·)) U V :=
    fun x hx w hw => hN x hx w (mem_filter.1 hw).1
  have hF' : Kraya (F.filter (y ≤ ·)) y (F.max' ⟨y, hy⟩) :=
    { levyj := hy'
      pravyj := mem_filter.2 ⟨max'_mem _ _, le_max' _ _ hy⟩
      mezhdu := fun w hw => ⟨(mem_filter.1 hw).2, le_max' _ _ (mem_filter.1 hw).1⟩ }
  have hyt : y < F.max' ⟨y, hy⟩ := lt_of_lt_of_le hyz (le_max' _ _ hz)
  have hK := h E _ U V a b y _ hN' hE hF' hab hyt
  refine ⟨fun x _ => ?_, ?_⟩
  · rw [← poterya_stroka hy']; exact poterya_neotr hN' _
  · have hT : (Icc a b).image (fun x => (x, y)) ⊆ granitsa a b y (F.max' ⟨y, hy⟩) := by
      intro P hP
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hP
      exact mem_filter.2 ⟨mem_product.2 ⟨hx, mem_Icc.2 ⟨le_refl y, hyt.le⟩⟩, Or.inr (Or.inr (Or.inl rfl))⟩
    have hS := hK.2 _ hT
    rw [sum_image (fun x _ x' _ e => congrArg Prod.fst e), zapas_bez_nizhnih] at hS
    simpa only [poterya_stroka hy'] using hS

/-- Три непересекающихся условия вместе выбирают не больше всего множества. -/
lemma tri_chasti (S : Finset ℤ) (p q r : ℤ → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] (h1 : ∀ x, p x → ¬q x) (h2 : ∀ x, p x → ¬r x) (h3 : ∀ x, q x → ¬r x) :
    (S.filter p).card + (S.filter q).card + (S.filter r).card ≤ S.card := by
  rw [← card_union_of_disjoint (disjoint_filter.2 fun x _ => h1 x), ← filter_or,
    ← card_union_of_disjoint (disjoint_filter.2 fun x _ hx => hx.elim (h2 x) (h3 x)), ← filter_or]
  exact card_filter_le _ _

/-- Клетки одной строки `y` накрыты частями `A` (суммы) и `B` (разности): их не меньше |E|. -/
lemma stroka_nakryta {E A B : Finset ℤ} (y : ℤ) (h : ∀ x ∈ E, x + y ∈ A ∨ y - x ∈ B) :
    E.card ≤ A.card + B.card := by
  have hs : E ⊆ A.image (· - y) ∪ B.image (y - ·) := by
    intro x hx
    rcases h x hx with h | h
    · exact mem_union_left _ (mem_image.2 ⟨_, h, by ring⟩)
    · exact mem_union_right _ (mem_image.2 ⟨_, h, by ring⟩)
  calc E.card ≤ _ := card_le_card hs
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add card_image_le card_image_le

theorem lemma_zazor : LemmaZazor := by
  intro E F U V a b c t hN hE hF hH
  have hniz : E.card ≤ (U.filter (· ≤ b + c)).card + (V.filter (· ≤ c - a)).card := by
    refine stroka_nakryta c fun x hx => ?_
    have := hE.mezhdu x hx
    exact (hN x hx c hF.levyj).imp (fun h => mem_filter.2 ⟨h, by omega⟩)
      (fun h => mem_filter.2 ⟨h, by omega⟩)
  have hverh : E.card ≤ (U.filter (a + t ≤ ·)).card + (V.filter (t - b ≤ ·)).card := by
    refine stroka_nakryta t fun x hx => ?_
    have := hE.mezhdu x hx
    exact (hN x hx t hF.pravyj).imp (fun h => mem_filter.2 ⟨h, by omega⟩)
      (fun h => mem_filter.2 ⟨h, by omega⟩)
  have hU := tri_chasti U (fun s => b + c < s ∧ s < a + t) (· ≤ b + c) (a + t ≤ ·)
    (fun x h => by omega) (fun x h => by omega) (fun x h => by omega)
  have hV := tri_chasti V (fun d => c - a < d ∧ d < t - b) (· ≤ c - a) (t - b ≤ ·)
    (fun x h => by omega) (fun x h => by omega) (fun x h => by omega)
  omega

#print axioms kray_chast
#print axioms lemma_stroka
#print axioms lemma_zazor

end Granica.Porog
