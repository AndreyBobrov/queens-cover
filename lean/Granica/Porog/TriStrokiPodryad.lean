import Granica.Porog.Osnova8

/-!
# Три строки подряд (porog320.md, теорема T3, шаги 1 и 3)

`w x = 1[x+f+2 ∈ U] - 1[x+f ∈ U]`. Потери строк f, f+1, f+2 оценивают полное изменение `w`,
а трёх одинаковых ненулевых значений `w` подряд не бывает, поэтому мест с `w ≠ 0` не больше X+2.
Если на пути от строки `s` до строки `q` все `w` равны нулю, то столбец без потерь на `s` даёт G ≠ 0.
-/

namespace Granica.Porog

open Finset

private theorem ind_tri (S : Finset ℤ) (x : ℤ) : ind S x = 0 ∨ ind S x = 1 := by
  unfold ind; split <;> simp

/-- На занятой строке отклонение неотрицательно. -/
private theorem otkl_tri {E F U V : Finset ℤ} (hN : Nakryto E F U V) {y : ℤ} (hy : y ∈ F) (x : ℤ) :
    0 ≤ otkl E U V y x := by
  have hP := hN x
  unfold otkl ind
  by_cases hx : x ∈ E
  · rcases hP hx y hy with h | h <;> simp only [h, hx, ite_true] <;> split_ifs <;> norm_num
  · simp only [hx, ite_false]; split_ifs <;> norm_num

/-- Перемена суммы между строками f и f+2 на столбце `x`. -/
private def skach (U : Finset ℤ) (f x : ℤ) : ℤ := ind U (x + (f + 2)) - ind U (x + f)

private theorem skach_shag (E U V : Finset ℤ) (f x : ℤ) :
    skach U f x - skach U f (x - 1) = (otkl E U V (f + 2) x - otkl E U V (f + 1) x)
      - (otkl E U V (f + 1) (x - 1) - otkl E U V f (x - 1)) := by
  have e1 : x - 1 + (f + 2) = x + (f + 1) := by ring
  have e2 : x - 1 + (f + 1) = x + f := by ring
  have e3 : f + 1 - (x - 1) = f + 2 - x := by ring
  have e4 : f - (x - 1) = f + 1 - x := by ring
  simp only [skach, otkl, e1, e2, e3, e4]
  ring

private theorem skach_znach (U : Finset ℤ) (f x : ℤ) :
    skach U f x = -1 ∨ skach U f x = 0 ∨ skach U f x = 1 := by
  unfold skach
  rcases ind_tri U (x + (f + 2)) with h | h <;> rcases ind_tri U (x + f) with h' | h' <;> omega

/-- Трёх одинаковых ненулевых перемен подряд нет. -/
private theorem skach_tri (U : Finset ℤ) (f x : ℤ) (h : skach U f x ≠ 0)
    (h1 : skach U f (x - 1) = skach U f x) : skach U f (x + 1) ≠ skach U f x := by
  have e1 : x + 1 + f = x - 1 + (f + 2) := by ring
  have h2 := h
  unfold skach at *
  rw [e1]
  rcases ind_tri U (x + (f + 2)) with a | a <;> rcases ind_tri U (x + f) with b | b <;>
    rcases ind_tri U (x - 1 + (f + 2)) with c | c <;> rcases ind_tri U (x - 1 + f) with d | d <;>
    rcases ind_tri U (x + 1 + (f + 2)) with e | e <;> omega

private theorem skach_nol (U : Finset ℤ) (f x : ℤ) :
    ¬(x + f ∈ U ↔ x + (f + 2) ∈ U) ↔ skach U f x ≠ 0 := by
  unfold skach ind
  by_cases h : x + f ∈ U <;> by_cases h' : x + (f + 2) ∈ U <;> simp [h, h']

/-- Счёт мест: ненулевых значений не больше полного изменения (оно не больше A+B), плюс 1,
и ещё плюс 1, если последние два значения равны и не ноль. -/
private theorem schet_mest (w A B : ℤ → ℤ) (a : ℤ) (hw : ∀ x, w x = -1 ∨ w x = 0 ∨ w x = 1)
    (h3 : ∀ x, w x ≠ 0 → w (x - 1) = w x → w (x + 1) ≠ w x) (hA : ∀ x, 0 ≤ A x)
    (hAB : ∀ x, |w x - w (x - 1)| ≤ A x + B (x - 1)) : ∀ n : ℕ,
    (((Icc a (a + n)).filter fun x => w x ≠ 0).card : ℤ) ≤ ∑ x ∈ Icc a (a + n), A x + ∑ x ∈ Ico a (a + n), B x + 1
      + (if w (a + n) ≠ 0 ∧ w (a + n - 1) = w (a + n) then 1 else 0) := by
  intro n
  induction n with
  | zero =>
    have h1 : (((Icc a (a + ((0 : ℕ) : ℤ))).filter fun x => w x ≠ 0).card : ℤ) ≤ 1 := by
      have := card_filter_le (Icc a (a + ((0 : ℕ) : ℤ))) (fun x => w x ≠ 0)
      simp only [Int.card_Icc] at this
      omega
    have h2 : 0 ≤ ∑ x ∈ Icc a (a + ((0 : ℕ) : ℤ)), A x := sum_nonneg fun x _ => hA x
    have h4 : ∑ x ∈ Ico a (a + ((0 : ℕ) : ℤ)), B x = 0 := by simp
    rw [h4]
    split_ifs <;> omega
  | succ n ih =>
    set y : ℤ := a + n with hy
    have hy' : a + ((n + 1 : ℕ) : ℤ) = y + 1 := by push_cast; ring
    have hay : a ≤ y := by omega
    rw [hy']
    have i1 : Icc a (y + 1) = insert (y + 1) (Icc a y) := by ext z; simp only [mem_insert, mem_Icc]; omega
    have i2 : Ico a (y + 1) = insert y (Ico a y) := by ext z; simp only [mem_insert, mem_Ico]; omega
    have n1 : y + 1 ∉ Icc a y := by simp
    have n2 : y ∉ Ico a y := by simp
    have hs := hAB (y + 1)
    have e : y + 1 - 1 = y := by ring
    rw [e] at hs ⊢
    rw [i1, i2, sum_insert n1, sum_insert n2, filter_insert]
    have hc : (((if w (y + 1) ≠ 0 then insert (y + 1) ((Icc a y).filter fun x => w x ≠ 0)
        else (Icc a y).filter fun x => w x ≠ 0)).card : ℤ)
        = ((Icc a y).filter fun x => w x ≠ 0).card + (if w (y + 1) ≠ 0 then 1 else 0) := by
      split_ifs
      · rw [card_insert_of_notMem fun h => n1 (mem_filter.1 h).1]; push_cast; ring
      · simp
    rw [hc]
    have h3y := h3 y
    have hz := abs_le.1 hs
    rcases hw y with p | p | p <;> rcases hw (y + 1) with r | r | r <;> rcases hw (y - 1) with t | t | t <;>
      simp only [p, r, t] at ih h3y hz ⊢ <;> norm_num at h3y <;> norm_num at ih ⊢ <;> linarith [hz.1, hz.2]

/-- Шаг 1. Условие `Kraya` не нужно. -/
theorem tri_podryad_obsh {E F U V : Finset ℤ} (a b : ℤ) {f : ℤ} (hN : Nakryto E F U V)
    (h0 : f ∈ F) (h1 : f + 1 ∈ F) (h2 : f + 2 ∈ F) :
    (((Icc a b).filter fun x => ¬(x + f ∈ U ↔ x + (f + 2) ∈ U)).card : ℤ) ≤ triPoteri E U V a b f + 2 := by
  have o0 := otkl_tri hN h0
  have o1 := otkl_tri hN h1
  have o2 := otkl_tri hN h2
  have hX : triPoteri E U V a b f = ∑ x ∈ Icc a b, (otkl E U V (f + 2) x + otkl E U V (f + 1) x)
      + ∑ x ∈ Icc a b, (otkl E U V (f + 1) x + otkl E U V f x) := by
    simp only [triPoteri, sum_add_distrib]; ring
  by_cases hab : a ≤ b
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
    have hS := schet_mest (skach U f) (fun x => otkl E U V (f + 2) x + otkl E U V (f + 1) x)
      (fun x => otkl E U V (f + 1) x + otkl E U V f x) a (skach_znach U f) (skach_tri U f)
      (fun x => add_nonneg (o2 x) (o1 x)) (fun x => by
        rw [skach_shag E U V f x, abs_le]
        have := o2 x; have := o1 x; have := o1 (x - 1); have := o0 (x - 1)
        constructor <;> linarith) n
    rw [← hn] at hS
    have hB : ∑ x ∈ Ico a b, (otkl E U V (f + 1) x + otkl E U V f x)
        ≤ ∑ x ∈ Icc a b, (otkl E U V (f + 1) x + otkl E U V f x) :=
      sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self fun x _ _ => add_nonneg (o1 x) (o0 x)
    have hF : ((Icc a b).filter fun x => ¬(x + f ∈ U ↔ x + (f + 2) ∈ U))
        = (Icc a b).filter fun x => skach U f x ≠ 0 := filter_congr fun x _ => skach_nol U f x
    rw [hF, hX]
    have hc : (if skach U f b ≠ 0 ∧ skach U f (b - 1) = skach U f b then (1 : ℤ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    linarith
  · have hE : Icc a b = ∅ := Icc_eq_empty hab
    simp [hX, hE]

theorem lemma_tri_podryad : LemmaTriPodryad :=
  fun _ _ _ _ a b _ hN _ h0 h1 h2 => tri_podryad_obsh a b hN h0 h1 h2

/-- Если сумма не меняется ни на одном шаге через строку, она одна и та же в начале и в конце. -/
private theorem put (U : Finset ℤ) (z : ℤ) : ∀ n : ℕ,
    (∀ i : ℕ, i < n → (z + 2 * i ∈ U ↔ z + 2 * i + 2 ∈ U)) → (z ∈ U ↔ z + 2 * n ∈ U) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have e : z + 2 * ((n + 1 : ℕ) : ℤ) = z + 2 * n + 2 := by push_cast; ring
    rw [e, ← h n (Nat.lt_succ_self n)]
    exact ih fun i hi => h i (Nat.lt_succ_of_lt hi)

/-- Шаг 3. `Kraya` не нужно, расстояние разрешено до k+2. -/
theorem teorema_tri_obsh (k : ℕ) {E F U V : Finset ℤ} (a b : ℤ) {f s q : ℤ} (hN : Nakryto E F U V)
    (h0 : f ∈ F) (h1 : f + 1 ∈ F) (h2 : f + 2 ∈ F) (hs : s = f ∨ s = f + 1) (hsq : s < q)
    (hch : (q - s) % 2 = 0) (hk : q - s ≤ k + 2) :
    2 * ((seredina k E a b).card : ℤ) ≤ 2 * ∑ x ∈ Icc a b, otkl E U V s x
      + (q - s) * (triPoteri E U V a b f + 2)
      + 2 * ((Ioo (a + k) (b - k)).filter fun x => razn U V s q x ≠ 0).card := by
  have hsF : s ∈ F := by rcases hs with h | h <;> rw [h] <;> assumption
  have os := otkl_tri hN hsF
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q = s + 2 * m := ⟨((q - s) / 2).toNat, by omega⟩
  have hZ := tri_podryad_obsh a b hN h0 h1 h2
  set Z := (Icc a b).filter fun x => ¬(x + f ∈ U ↔ x + (f + 2) ∈ U) with hZd
  set P₁ := (Icc a b).filter fun x => 1 ≤ otkl E U V s x with hP₁
  set P₂ := (range m ×ˢ Z).image fun p : ℕ × ℤ => p.2 - (s - f) - 2 * p.1 with hP₂
  set P₃ := (Ioo (a + k) (b - k)).filter fun x => razn U V s q x ≠ 0 with hP₃
  have c1 : (P₁.card : ℤ) ≤ ∑ x ∈ Icc a b, otkl E U V s x := by
    calc (P₁.card : ℤ) = ∑ _x ∈ P₁, (1 : ℤ) := by simp
      _ ≤ ∑ x ∈ P₁, otkl E U V s x := sum_le_sum fun x hx => (mem_filter.1 hx).2
      _ ≤ ∑ x ∈ Icc a b, otkl E U V s x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => os x
  have c2 : (P₂.card : ℤ) ≤ m * (triPoteri E U V a b f + 2) := by
    have h := card_image_le (s := range m ×ˢ Z) (f := fun p : ℕ × ℤ => p.2 - (s - f) - 2 * p.1)
    rw [card_product, card_range] at h
    calc (P₂.card : ℤ) ≤ ((m * Z.card : ℕ) : ℤ) := by exact_mod_cast h
      _ = m * (Z.card : ℤ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (Int.natCast_nonneg m)
  have hsub : seredina k E a b ⊆ (P₁ ∪ P₂) ∪ P₃ := by
    intro x hx
    obtain ⟨hxE, hx1, hx2⟩ := mem_filter.1 hx
    by_contra hn
    simp only [mem_union, not_or] at hn
    obtain ⟨⟨n1, n2⟩, n3⟩ := hn
    have hxI : x ∈ Icc a b := mem_Icc.2 ⟨by omega, by omega⟩
    -- столбец без потерь на строке s
    have hp : otkl E U V s x = 0 := by
      have := os x
      have h' : ¬1 ≤ otkl E U V s x := fun h => n1 (mem_filter.2 ⟨hxI, h⟩)
      omega
    -- все перемены на пути нулевые
    have hput : x + s ∈ U ↔ x + s + 2 * m ∈ U := by
      refine put U (x + s) m fun i hi => ?_
      by_contra hb
      refine n2 (mem_image.2 ⟨(i, x + (s - f) + 2 * i), mem_product.2 ⟨mem_range.2 hi, ?_⟩, by ring⟩)
      have e1 : x + (s - f) + 2 * (i : ℤ) + f = x + s + 2 * i := by ring
      have e2 : x + (s - f) + 2 * (i : ℤ) + (f + 2) = x + s + 2 * i + 2 := by ring
      refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      rw [e1, e2]; exact hb
    -- значит, G(x) = ±1
    refine n3 (mem_filter.2 ⟨mem_Ioo.2 ⟨hx1, hx2⟩, ?_⟩)
    have e : x + q = x + s + 2 * m := by rw [hm]; ring
    have hU : ind U (x + q) = ind U (x + s) := by
      rw [e]; unfold ind; simp only [hput]
    have hEx : ind E x = 1 := by simp [ind, hxE]
    unfold otkl at hp
    unfold razn
    rw [hU]
    rcases ind_tri U (x + s) with h | h <;> rcases ind_tri V (s - x) with h' | h' <;> omega
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hc' : ((seredina k E a b).card : ℤ) ≤ P₁.card + P₂.card + P₃.card := by exact_mod_cast hc
  have hq : q - s = 2 * m := by rw [hm]; ring
  rw [hq]
  linarith

theorem teorema_tri : TeoremaTri :=
  fun k _ _ _ _ a b _ _ _ hN _ h0 h1 h2 hs hsq hch hk =>
    teorema_tri_obsh k a b hN h0 h1 h2 hs hsq hch (by omega)

#print axioms lemma_tri_podryad
#print axioms teorema_tri

end Granica.Porog
