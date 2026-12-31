import Granica.Porog.Osnova11

/-!
# Финиш: ограниченный потенциал (`dokazatelstva/splosh.md`, раздел 5)

Доказаны `LemmaZh1`, `LemmaOsi`, `LemmaKuski`, `LemmaFerzi`.
-/

namespace Granica.Porog

open Finset

/-! ## Простые свойства ψ -/

private lemma psi_neotr (R z : ℚ) : 0 ≤ psi R z := le_min (sq_nonneg z) (sq_nonneg R)

private lemma psi_le_kv (R z : ℚ) : psi R z ≤ z ^ 2 := min_le_left _ _

private lemma psi_le_R (R z : ℚ) : psi R z ≤ R ^ 2 := min_le_right _ _

private lemma psi_mono (R : ℚ) {z w : ℚ} (h : z ^ 2 ≤ w ^ 2) : psi R z ≤ psi R w := min_le_min_right _ h

/-! ## Один ферзь -/

/-- Теорема Ж1 для одного ферзя. -/
theorem lemma_zh1 : LemmaZh1 := by
  intro R p q
  have h1 := psi_le_kv (R / 2) p
  have h2 := psi_le_R (R / 2) p
  have h3 := psi_le_kv (R / 2) q
  have h4 := psi_le_R (R / 2) q
  have h5 := psi_neotr R (p + q)
  have h6 := psi_neotr R (q - p)
  rcases le_total (R ^ 2) ((p + q) ^ 2) with h | h
  · have : psi R (p + q) = R ^ 2 := min_eq_right h
    nlinarith
  · rcases le_total (R ^ 2) ((q - p) ^ 2) with h' | h'
    · have : psi R (q - p) = R ^ 2 := min_eq_right h'
      nlinarith
    · have e1 : psi R (p + q) = (p + q) ^ 2 := min_eq_left h
      have e2 : psi R (q - p) = (q - p) ^ 2 := min_eq_left h'
      nlinarith

/-! ## Разные целые числа -/

/-- Среди N + 1 разных целых чисел есть число на расстоянии не меньше N/2 от данной точки. -/
private lemma dalnee (X : Finset ℤ) (x₀ : ℚ) (N : ℕ) (h : X.card = N + 1) :
    ∃ x ∈ X, ((N : ℚ) / 2) ^ 2 ≤ ((x : ℚ) - x₀) ^ 2 := by
  have hne : X.Nonempty := card_pos.mp (by omega)
  have hsub : X ⊆ Icc (X.min' hne) (X.max' hne) := fun x hx =>
    mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩
  have hc := card_le_card hsub
  rw [Int.card_Icc, h] at hc
  have hd : (N : ℤ) ≤ X.max' hne - X.min' hne := by omega
  have hd' : (N : ℚ) ≤ (X.max' hne : ℚ) - (X.min' hne : ℚ) := by exact_mod_cast hd
  have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  rcases le_total ((N : ℚ) / 2) ((X.max' hne : ℚ) - x₀) with h1 | h1
  · exact ⟨X.max' hne, max'_mem X hne, by nlinarith⟩
  · refine ⟨X.min' hne, min'_mem X hne, ?_⟩
    have : (N : ℚ) / 2 ≤ x₀ - (X.min' hne : ℚ) := by linarith
    nlinarith

/-- Сумма ψ по N разным целым не меньше суммы по точкам 0, 1/2, 1, ... -/
private lemma osi_ind (r x₀ : ℚ) (N : ℕ) : ∀ X : Finset ℤ, X.card = N →
    ∑ i ∈ range N, psi r ((i : ℚ) / 2) ≤ ∑ x ∈ X, psi r ((x : ℚ) - x₀) := by
  induction N with
  | zero => intro X _; rw [range_zero, sum_empty]; exact sum_nonneg fun x _ => psi_neotr r _
  | succ n ih =>
    intro X hX
    obtain ⟨x, hx, hd⟩ := dalnee X x₀ n hX
    have h1 := ih (X.erase x) (by rw [card_erase_of_mem hx, hX]; rfl)
    have h2 := psi_mono r hd
    rw [sum_range_succ, ← sum_erase_add _ _ hx]
    exact add_le_add h1 h2

/-- Сумма до R включительно. -/
private lemma yavno_do (R n : ℕ) (hn : n ≤ R + 1) :
    ∑ i ∈ range n, psi ((R : ℚ) / 2) ((i : ℚ) / 2) = (n : ℚ) * (n - 1) * (2 * n - 1) / 24 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n : ℚ) ≤ R := by exact_mod_cast (by omega : n ≤ R)
    have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have e : psi ((R : ℚ) / 2) ((n : ℚ) / 2) = ((n : ℚ) / 2) ^ 2 := min_eq_left (by nlinarith)
    rw [sum_range_succ, ih (by omega), e]
    push_cast
    ring

/-- Сумма дальше R. -/
private lemma yavno (R j : ℕ) :
    ∑ i ∈ range (R + 1 + j), psi ((R : ℚ) / 2) ((i : ℚ) / 2)
      = (R : ℚ) * (R + 1) * (2 * R + 1) / 24 + j * R ^ 2 / 4 := by
  induction j with
  | zero =>
    rw [Nat.add_zero, yavno_do R (R + 1) le_rfl]
    push_cast
    ring
  | succ j ih =>
    have h0 : (0 : ℚ) ≤ R := Nat.cast_nonneg R
    have h1 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    have e : psi ((R : ℚ) / 2) (((R + 1 + j : ℕ) : ℚ) / 2) = ((R : ℚ) / 2) ^ 2 :=
      min_eq_right (by push_cast; nlinarith)
    rw [← Nat.add_assoc, sum_range_succ, ih, e]
    push_cast
    ring

/-- Нижняя оценка по разным целым числам. -/
theorem lemma_osi : LemmaOsi := by
  intro X x₀ R hR
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hR
  have h := osi_ind ((R : ℚ) / 2) x₀ X.card X rfl
  have hj' : (X.card : ℚ) = R + 1 + j := by rw [hj]; push_cast; ring
  have e : ∑ i ∈ range X.card, psi ((R : ℚ) / 2) ((i : ℚ) / 2)
      = (R : ℚ) * (R + 1) * (2 * R + 1) / 24 + j * R ^ 2 / 4 := by rw [hj]; exact yavno R j
  rw [e] at h
  refine le_trans (le_of_eq ?_) h
  rw [hj']
  ring

/-! ## Почти отрезки -/

/-- Сумма квадратов k чисел через 2. -/
private lemma kvadraty (a : ℚ) (k : ℕ) :
    ∑ i ∈ range k, (a + 2 * (i : ℚ)) ^ 2 = (k : ℚ) * (k ^ 2 - 1) / 3 + k * (a + k - 1) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- Один кусок: числа через 2 от `s` до `t`, середина не дальше `δ` от `c`. -/
private lemma kusok_summa (A : Finset ℤ) (s t : ℤ) (M : ℕ) (c δ : ℚ) (hst : s ≤ t) (hch : (t - s) % 2 = 0)
    (hM : t - s ≤ 2 * (M - 1)) (hA : ∀ u ∈ A, s ≤ u ∧ u ≤ t ∧ (u - s) % 2 = 0)
    (hδ : (((s : ℚ) + t) / 2 - c) ^ 2 ≤ δ ^ 2) :
    ∑ u ∈ A, ((u : ℚ) - c) ^ 2 ≤ (M : ℚ) * (M ^ 2 - 1) / 3 + M * δ ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, t = s + 2 * n := ⟨((t - s) / 2).toNat, by omega⟩
  have hnM : n + 1 ≤ M := by omega
  have hsub : A ⊆ (range (n + 1)).image fun i : ℕ => s + 2 * (i : ℤ) := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hA u hu
    exact mem_image.mpr ⟨((u - s) / 2).toNat, mem_range.mpr (by omega), by omega⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := fun u : ℤ => ((u : ℚ) - c) ^ 2) hsub
    fun u _ _ => sq_nonneg _
  rw [sum_image (by intro i _ j _ h; simp only at h; omega)] at h1
  have h2 : ∑ i ∈ range (n + 1), (((s + 2 * (i : ℤ) : ℤ) : ℚ) - c) ^ 2
      = ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) ^ 2 - 1) / 3
        + ((n + 1 : ℕ) : ℚ) * (((s : ℚ) + t) / 2 - c) ^ 2 := by
    have e : ∀ i ∈ range (n + 1), (((s + 2 * (i : ℤ) : ℤ) : ℚ) - c) ^ 2 = (((s : ℚ) - c) + 2 * (i : ℚ)) ^ 2 := by
      intro i _
      push_cast
      ring
    rw [sum_congr rfl e, kvadraty, hn]
    push_cast
    ring
  have h3 : ((n + 1 : ℕ) : ℚ) ≤ M := by exact_mod_cast hnM
  have h4 : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  rw [h2] at h1
  refine h1.trans ?_
  generalize ((n + 1 : ℕ) : ℚ) = k at h3 h4
  have h5 : k * (((s : ℚ) + t) / 2 - c) ^ 2 ≤ M * δ ^ 2 :=
    mul_le_mul h3 hδ (sq_nonneg _) (by linarith)
  have h6 : k * (k ^ 2 - 1) ≤ M * ((M : ℚ) ^ 2 - 1) :=
    mul_le_mul h3 (by nlinarith) (by nlinarith) (by linarith)
  linarith

/-- Верхняя оценка по суммам или разностям. -/
theorem lemma_kuski : LemmaKuski := by
  rintro U N M Δ R ⟨s, t, hst, hΔ, hN⟩
  obtain ⟨a1, a2, a3, a4⟩ := hst 0 (Or.inl rfl)
  obtain ⟨b1, b2, b3, b4⟩ := hst 1 (Or.inr rfl)
  have hΔ' : |((s 0 : ℚ) + t 0) - (s 1 + t 1)| ≤ 2 * Δ := by exact_mod_cast hΔ
  obtain ⟨hl, hr⟩ := abs_le.mp hΔ'
  refine ⟨((s 0 : ℚ) + t 0 + s 1 + t 1) / 4, ?_⟩
  set c : ℚ := ((s 0 : ℚ) + t 0 + s 1 + t 1) / 4 with hc
  -- лишние
  have hL : ∑ u ∈ lishnie U s t, psi R ((u : ℚ) - c) ≤ N * R ^ 2 := by
    refine (sum_le_card_nsmul _ _ (R ^ 2) fun u _ => psi_le_R R _).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (sq_nonneg R)
  -- числа в кусках
  set W := U.filter fun u => ¬(u < s (u % 2) ∨ t (u % 2) < u) with hW
  have h0 := kusok_summa (W.filter fun u => u % 2 = 0) (s 0) (t 0) M c ((Δ : ℚ) / 2) a3 (by omega) a4
    (by
      intro u hu
      simp only [hW, mem_filter] at hu
      obtain ⟨⟨_, h⟩, h'⟩ := hu
      rw [h'] at h
      omega)
    (sq_le_sq' (by rw [hc]; linarith) (by rw [hc]; linarith))
  have h1 := kusok_summa (W.filter fun u => ¬u % 2 = 0) (s 1) (t 1) M c ((Δ : ℚ) / 2) b3 (by omega) b4
    (by
      intro u hu
      simp only [hW, mem_filter] at hu
      obtain ⟨⟨_, h⟩, h'⟩ := hu
      have h'' : u % 2 = 1 := by omega
      rw [h''] at h
      omega)
    (sq_le_sq' (by rw [hc]; linarith) (by rw [hc]; linarith))
  have hWs : ∑ u ∈ W, psi R ((u : ℚ) - c) ≤ ∑ u ∈ W, ((u : ℚ) - c) ^ 2 :=
    sum_le_sum fun u _ => psi_le_kv R _
  rw [← sum_filter_add_sum_filter_not W (fun u => u % 2 = 0) fun u : ℤ => ((u : ℚ) - c) ^ 2] at hWs
  have hU := sum_filter_add_sum_filter_not U (fun u => u < s (u % 2) ∨ t (u % 2) < u)
    fun u : ℤ => psi R ((u : ℚ) - c)
  rw [← hU]
  change ∑ u ∈ lishnie U s t, psi R ((u : ℚ) - c) + ∑ u ∈ W, psi R ((u : ℚ) - c) ≤ _
  linarith

/-! ## Сложение по ферзям -/

/-- Сумма неотрицательной функции по образу не больше суммы по набору. -/
private lemma obraz_le (C : Finset (ℤ × ℤ)) (g : ℤ × ℤ → ℤ) (w : ℤ → ℚ) (hw : ∀ z, 0 ≤ w z) :
    ∑ u ∈ C.image g, w u ≤ ∑ c ∈ C, w (g c) :=
  sum_image_le_of_nonneg fun u _ => hw u

/-- Повторы стоят не больше `K` каждый. -/
private lemma obraz_ge (C : Finset (ℤ × ℤ)) (g : ℤ × ℤ → ℤ) (w : ℤ → ℚ) (K : ℚ) (hw : ∀ z, w z ≤ K) :
    ∑ c ∈ C, w (g c) ≤ ∑ u ∈ C.image g, w u + ((C.card : ℚ) - (C.image g).card) * K := by
  have h := obraz_le C g (fun z => K - w z) fun z => sub_nonneg.mpr (hw z)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  linarith

/-- Сложение теоремы Ж1 по ферзям. -/
theorem lemma_ferzi : LemmaFerzi := by
  intro C h R s₀ d₀
  have hx := obraz_le C (fun c => c.1 - h) (fun x => psi (R / 2) ((x : ℚ) - (s₀ - d₀) / 2)) fun _ => psi_neotr _ _
  have hy := obraz_le C (fun c => c.2 - h) (fun y => psi (R / 2) ((y : ℚ) - (s₀ + d₀) / 2)) fun _ => psi_neotr _ _
  have hu := obraz_ge C (fun c => c.1 + c.2 - 2 * h) (fun u => psi R ((u : ℚ) - s₀)) (R ^ 2) fun _ => psi_le_R _ _
  have hv := obraz_ge C (fun c => c.2 - c.1) (fun v => psi R ((v : ℚ) - d₀)) (R ^ 2) fun _ => psi_le_R _ _
  have hs : 2 * ∑ c ∈ C, psi (R / 2) (((c.1 - h : ℤ) : ℚ) - (s₀ - d₀) / 2)
      + 2 * ∑ c ∈ C, psi (R / 2) (((c.2 - h : ℤ) : ℚ) - (s₀ + d₀) / 2)
      ≤ ∑ c ∈ C, psi R (((c.1 + c.2 - 2 * h : ℤ) : ℚ) - s₀) + ∑ c ∈ C, psi R (((c.2 - c.1 : ℤ) : ℚ) - d₀) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have e := lemma_zh1 R (((c.1 - h : ℤ) : ℚ) - (s₀ - d₀) / 2) (((c.2 - h : ℤ) : ℚ) - (s₀ + d₀) / 2)
    have e1 : (((c.1 - h : ℤ) : ℚ) - (s₀ - d₀) / 2) + (((c.2 - h : ℤ) : ℚ) - (s₀ + d₀) / 2)
        = ((c.1 + c.2 - 2 * h : ℤ) : ℚ) - s₀ := by push_cast; ring
    have e2 : (((c.2 - h : ℤ) : ℚ) - (s₀ + d₀) / 2) - (((c.1 - h : ℤ) : ℚ) - (s₀ - d₀) / 2)
        = ((c.2 - c.1 : ℤ) : ℚ) - d₀ := by push_cast; ring
    rwa [e1, e2] at e
  linarith

end Granica.Porog

#print axioms Granica.Porog.lemma_zh1
#print axioms Granica.Porog.lemma_osi
#print axioms Granica.Porog.lemma_kuski
#print axioms Granica.Porog.lemma_ferzi
