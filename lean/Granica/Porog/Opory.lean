import Granica.Porog.Osnova9

/-!
# Порог: выбор опор (`LemmaOpory`)

Чистое усреднение, доски здесь нет. При одной опоре ρ классы `(c - i + ρ) % m` для разных `i` разные,
поэтому остатки сверх κ складываются не больше одного раза. Дальше индукция по уровням опор.
-/

namespace Granica.Porog

open Finset

/-- Сумма по разным классам `(d - i) % m`: каждому по κ и остатки сверх κ по одному разу. -/
private lemma opory_sdvig (m d : ℤ) (R : Finset ℤ) (y : ℤ → ℚ) (κ : ℚ) (hm : 1 ≤ m) (hR : R ⊆ Ico 0 m) :
    ∑ i ∈ R, y ((d - i) % m) ≤ κ * R.card + ∑ r ∈ Ico 0 m, max 0 (y r - κ) := by
  have hinj : Set.InjOn (fun i : ℤ => (d - i) % m) (R : Set ℤ) := by
    intro i hi j hj h
    have hi' := mem_Ico.1 (hR hi)
    have hj' := mem_Ico.1 (hR hj)
    have h1 : (d - i) % m = (d - j) % m := h
    have h2 : m ∣ (d - j) - (d - i) := Int.ModEq.dvd h1
    have h3 : (d - j) - (d - i) = i - j := by ring
    rw [h3] at h2
    have h4 : i - j = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> linarith [hi'.1, hi'.2, hj'.1, hj'.2])
    linarith
  have h1 : ∑ i ∈ R, y ((d - i) % m) ≤ ∑ i ∈ R, (κ + max 0 (y ((d - i) % m) - κ)) :=
    sum_le_sum fun i _ => by linarith [le_max_right 0 (y ((d - i) % m) - κ)]
  have h2 : ∑ i ∈ R, max 0 (y ((d - i) % m) - κ) = ∑ r ∈ R.image (fun i : ℤ => (d - i) % m), max 0 (y r - κ) :=
    (sum_image (f := fun r => max 0 (y r - κ)) hinj).symm
  have h3 : ∑ r ∈ R.image (fun i : ℤ => (d - i) % m), max 0 (y r - κ) ≤ ∑ r ∈ Ico 0 m, max 0 (y r - κ) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => le_max_left _ _
    intro r hr
    obtain ⟨i, _, rfl⟩ := mem_image.1 hr
    exact mem_Ico.2 ⟨Int.emod_nonneg _ (by linarith), Int.emod_lt_of_pos _ (by linarith)⟩
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h1
  linarith

/-- Набор классов `R` при одной опоре ρ. -/
private lemma opory_odna (m c ρ : ℤ) (R : Finset ℤ) (U x y s : ℤ → ℚ) (κ : ℚ) (hm : 1 ≤ m) (hR : R ⊆ Ico 0 m)
    (hU : ∀ i ∈ R, U i ≤ x ρ + 3 * y ((c - i + ρ) % m) + 2 * s ((c - i + 2 * ρ) % m)) :
    ∑ i ∈ R, U i ≤ 6 * κ * R.card + R.card * max 0 (x ρ - κ)
      + 3 * ∑ r ∈ Ico 0 m, max 0 (y r - κ) + 2 * ∑ r ∈ Ico 0 m, max 0 (s r - κ) := by
  have h1 := sum_le_sum hU
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum] at h1
  have h2 := opory_sdvig m (c + ρ) R y κ hm hR
  have h3 := opory_sdvig m (c + 2 * ρ) R s κ hm hR
  have e2 : ∀ i : ℤ, c + ρ - i = c - i + ρ := fun i => by ring
  have e3 : ∀ i : ℤ, c + 2 * ρ - i = c - i + 2 * ρ := fun i => by ring
  simp only [e2] at h2
  simp only [e3] at h3
  have h4 : (R.card : ℚ) * x ρ ≤ R.card * (κ + max 0 (x ρ - κ)) :=
    mul_le_mul_of_nonneg_left (by linarith [le_max_right 0 (x ρ - κ)]) (Nat.cast_nonneg _)
  linarith

/-- Можно отобрать `t` элементов с наименьшими `f`. -/
private lemma opory_otbor (f : ℤ → ℤ) (T : Finset ℤ) (t : ℕ) (ht : t ≤ T.card) :
    ∃ T' ⊆ T, T'.card = t ∧ ∀ ρ ∈ T', ∀ i ∈ T \ T', f ρ ≤ f i := by
  induction t with
  | zero => exact ⟨∅, empty_subset _, rfl, fun ρ h => absurd h (notMem_empty ρ)⟩
  | succ t ih =>
    obtain ⟨T', hs, hc, hf⟩ := ih (by omega)
    have hne : (T \ T').Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hs]; omega
    obtain ⟨a, ha, hmin⟩ := exists_min_image (T \ T') f hne
    have ha' := mem_sdiff.1 ha
    refine ⟨insert a T', insert_subset ha'.1 hs, by rw [card_insert_of_notMem ha'.2, hc], ?_⟩
    intro ρ hρ i hi
    have hi' : i ∈ T \ T' := by
      rw [mem_sdiff, mem_insert, not_or] at hi
      exact mem_sdiff.2 ⟨hi.1, hi.2.2⟩
    rcases mem_insert.1 hρ with rfl | h
    · exact hmin i hi'
    · exact hf ρ h i hi'

theorem lemma_opory : LemmaOpory := by
  intro m c ρ₀ T f U x y s κ w J hm hT hρ₀ hκ hU hV
  have hX : ∀ r ∈ Ico 0 m, (0 : ℚ) ≤ max 0 (x r - κ) := fun _ _ => le_max_left _ _
  generalize hn : T.card = n at hV
  induction hV generalizing T with
  | nol =>
    rw [card_eq_zero.1 hn]; simp
  | odin n =>
    have h := opory_odna m c ρ₀ T U x y s κ hm hT fun i hi => hU i hi ρ₀ hρ₀ (Or.inl rfl)
    rw [hn] at h
    have h1 : (n : ℚ) * max 0 (x ρ₀ - κ) ≤ n * ∑ r ∈ Ico 0 m, max 0 (x r - κ) :=
      mul_le_mul_of_nonneg_left (single_le_sum hX hρ₀) (Nat.cast_nonneg _)
    push_cast
    linarith
  | @shag j t a n _ ht htn ih =>
    obtain ⟨T', hs, hc, hf⟩ := opory_otbor f T t (hn ▸ htn)
    have h1 := ih T' (hs.trans hT)
      (fun i hi ρ hρ h => hU i (hs hi) ρ hρ (h.imp_right fun h => ⟨hs h.1, h.2⟩)) hc
    have hcard : ((T \ T').card : ℚ) = n - t := by
      rw [card_sdiff_of_subset hs, hn, hc, Nat.cast_sub htn]
    -- остальные классы при каждой опоре из `T'`, затем среднее по опорам
    have h2 : ∀ ρ ∈ T', ∑ i ∈ T \ T', U i ≤ (6 * κ * (n - t) + 3 * ∑ r ∈ Ico 0 m, max 0 (y r - κ)
        + 2 * ∑ r ∈ Ico 0 m, max 0 (s r - κ)) + (n - t) * max 0 (x ρ - κ) := by
      intro ρ hρ
      have h := opory_odna m c ρ (T \ T') U x y s κ hm (sdiff_subset.trans hT) fun i hi =>
        hU i (mem_sdiff.1 hi).1 ρ (hT (hs hρ)) (Or.inr ⟨hs hρ, hf ρ hρ i hi⟩)
      rw [hcard] at h
      linarith
    have h3 := sum_le_sum h2
    rw [sum_const, sum_add_distrib, sum_const, hc, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum] at h3
    have hnt : (0 : ℚ) ≤ n - t := by rw [← hcard]; exact Nat.cast_nonneg _
    have h4 : ((n : ℚ) - t) * ∑ ρ ∈ T', max 0 (x ρ - κ) ≤ (n - t) * ∑ r ∈ Ico 0 m, max 0 (x r - κ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (hs.trans hT) fun r hr _ => hX r hr) hnt
    have ht0 : (0 : ℚ) < t := by exact_mod_cast ht
    have h5 : ∑ i ∈ T \ T', U i ≤ (6 * κ * (n - t) + 3 * ∑ r ∈ Ico 0 m, max 0 (y r - κ)
        + 2 * ∑ r ∈ Ico 0 m, max 0 (s r - κ)) + (n - t) / t * ∑ r ∈ Ico 0 m, max 0 (x r - κ) := by
      refine le_of_mul_le_mul_left ?_ ht0
      have e : (t : ℚ) * (((n : ℚ) - t) / t * ∑ r ∈ Ico 0 m, max 0 (x r - κ))
          = (n - t) * ∑ r ∈ Ico 0 m, max 0 (x r - κ) := by
        field_simp
      rw [mul_add, e]
      linarith
    rw [← sum_sdiff hs]
    push_cast
    linarith

end Granica.Porog

#print axioms Granica.Porog.lemma_opory
