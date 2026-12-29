import Granica.Storona11

/-!
# Вид 11: разность классов при вынутых линиях

Оценка в два прохода: сначала грубо, потом с тем, что вынутые линии лежат у края своего класса.
-/

namespace Granica

open Finset

section
variable {k : ℕ}

/-- Вклад вынутых линий короткого класса в квадраты. -/
theorem vklad_kor {kq c : ℚ} {S : Finset ℤ} (hk : 587 ≤ kq) (cS : S.card ≤ 2) (hc : c ≤ kq)
    (h : ∀ z ∈ S, mo z ≤ c) :
    -8 * kq ^ 2 ≤ 4 * ((∑ z ∈ S, z ^ 2 : ℤ) : ℚ) - 4 * S.card * kq ^ 2 ∧
      4 * ((∑ z ∈ S, z ^ 2 : ℤ) : ℚ) - 4 * S.card * kq ^ 2 ≤ 0 := by
  have h1 := kvadraty_mezhdu (X := S) (lo := 0) (hi := kq) le_rfl fun z hz => ⟨mo_nonneg z, (h z hz).trans hc⟩
  have h2 : (S.card : ℚ) ≤ 2 := by exact_mod_cast cS
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg kq)
  constructor <;> linarith [h1.1, h1.2]

/-- Вклад вынутых линий длинного класса. -/
theorem vklad_dl {kq lo hi : ℚ} {S : Finset ℤ} (hk : 587 ≤ kq) (cS : S.card ≤ 2) (h1 : kq ≤ lo)
    (h2 : hi ≤ 161/100 * kq) (h : ∀ z ∈ S, lo ≤ mo z ∧ mo z ≤ hi) :
    0 ≤ 4 * ((∑ z ∈ S, z ^ 2 : ℤ) : ℚ) - 4 * S.card * kq ^ 2 ∧
      4 * ((∑ z ∈ S, z ^ 2 : ℤ) : ℚ) - 4 * S.card * kq ^ 2 ≤ 13 * kq ^ 2 := by
  have h3 := kvadraty_mezhdu (X := S) (lo := kq) (hi := 161/100 * kq) (by linarith)
    fun z hz => ⟨h1.trans (h z hz).1, (h z hz).2.trans h2⟩
  have h4 : (S.card : ℚ) ≤ 2 := by exact_mod_cast cS
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg kq)
  constructor
  · linarith [h3.1]
  · linarith [h3.2, show (S.card : ℚ) * (161/100 * kq) ^ 2 = (161/100) ^ 2 * (S.card * kq ^ 2) by ring]

/-- Грубый вклад любых двух линий доски. -/
theorem vklad_grubo {kq : ℚ} {S : Finset ℤ} (hk : 587 ≤ kq) (cS : S.card ≤ 2)
    (h : ∀ z ∈ S, mo z ≤ 2 * kq) :
    -8 * kq ^ 2 ≤ 4 * ((∑ z ∈ S, z ^ 2 : ℤ) : ℚ) - 4 * S.card * kq ^ 2 ∧
      4 * ((∑ z ∈ S, z ^ 2 : ℤ) : ℚ) - 4 * S.card * kq ^ 2 ≤ 24 * kq ^ 2 := by
  have h1 := kvadraty_mezhdu (X := S) (lo := 0) (hi := 2 * kq) le_rfl fun z hz => ⟨mo_nonneg z, h z hz⟩
  have h2 : (S.card : ℚ) ≤ 2 := by exact_mod_cast cS
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg kq)
  constructor
  · linarith [h1.1]
  · linarith [h1.2, show (S.card : ℚ) * (2 * kq) ^ 2 = 4 * (S.card * kq ^ 2) by ring]

/-- S1, L1: вынутые из короткого (s линий) и длинного (l) класса разностей, S2, L2: то же для сумм. -/
theorem otklon11 {kq s l s' l' r r' v v' w U ρ : ℚ} {S1 L1 S2 L2 : Finset ℤ} (hk : 587 ≤ kq)
    (h1 : s + l = 2 * kq + r) (h2 : l - s = v) (h1' : s' + l' = 2 * kq + r') (h2' : l' - s' = v')
    (hv : 0 ≤ v) (hw : |v' - v| ≤ w) (hw2 : w ≤ 6) (hr : |r| ≤ 5) (hr' : |r'| ≤ 5)
    (hρ : r + r' = ρ + (S1.card + L1.card + S2.card + L2.card))
    (cS1 : S1.card ≤ 2) (cL1 : L1.card ≤ 2) (cS2 : S2.card ≤ 2) (cL2 : L2.card ≤ 2)
    (nS1 : ∀ z ∈ S1, mo z ≤ s ∧ mo z ≤ 2 * kq) (nL1 : ∀ z ∈ L1, l - 7 ≤ mo z ∧ mo z ≤ l ∧ mo z ≤ 2 * kq)
    (nS2 : ∀ z ∈ S2, mo z ≤ s' ∧ mo z ≤ 2 * kq) (nL2 : ∀ z ∈ L2, l' - 7 ≤ mo z ∧ mo z ≤ l' ∧ mo z ≤ 2 * kq)
    (hU : -56 * kq ^ 2 ≤ U - 4 * ρ * kq ^ 2) (hU2 : U - 4 * ρ * kq ^ 2 ≤ 24 * kq ^ 2)
    (h : (2 * kq + r) * v ^ 2 + (2 * kq + r') * v' ^ 2 = 16/3 * kq ^ 3
      + (U + 4 * (((∑ z ∈ S1, z ^ 2 : ℤ) : ℚ) + ((∑ z ∈ L1, z ^ 2 : ℤ) : ℚ) + ((∑ z ∈ S2, z ^ 2 : ℤ) : ℚ)
          + ((∑ z ∈ L2, z ^ 2 : ℤ) : ℚ)) - 4 * (r + r') * kq ^ 2
        - 2 * kq * (r ^ 2 + r' ^ 2) - (r ^ 3 + r' ^ 3) / 3 + (8 * kq + 4 * (r + r')) / 3)) :
    |v - tau * kq| ≤ 99/10 + w + 1/1000000 * kq ∧ |v' - tau * kq| ≤ 99/10 + w + 1/1000000 * kq := by
  obtain ⟨r1, r2⟩ := abs_le.mp hr
  obtain ⟨r3, r4⟩ := abs_le.mp hr'
  obtain ⟨w1, w2⟩ := abs_le.mp hw
  have w0 : 0 ≤ w := (abs_nonneg _).trans hw
  have hw' : |v - v'| ≤ w := by rw [abs_sub_comm]; exact hw
  have hv' : v - v' ≤ w := by linarith
  have k2 : 0 < kq ^ 2 := by positivity
  generalize hq1 : ((∑ z ∈ S1, z ^ 2 : ℤ) : ℚ) = q1 at h
  generalize hq2 : ((∑ z ∈ L1, z ^ 2 : ℤ) : ℚ) = q2 at h
  generalize hq3 : ((∑ z ∈ S2, z ^ 2 : ℤ) : ℚ) = q3 at h
  generalize hq4 : ((∑ z ∈ L2, z ^ 2 : ℤ) : ℚ) = q4 at h
  -- общий шаг: из границ на вклад следует отклонение
  have shag : ∀ A β : ℚ, 0 ≤ A → β ≤ 25 → A + 1/2 + 17 ≤ 91/10 * β →
      |U + 4 * (q1 + q2 + q3 + q4) - 4 * (r + r') * kq ^ 2| ≤ A * kq ^ 2 →
      |v - tau * kq| ≤ β + w + 1/1000000 * kq ∧ (0 ≤ v' → |v' - tau * kq| ≤ β + w + 1/1000000 * kq) := by
    intro A β hA hβ hβ2 hZ
    have t := T11 (r := r) (r' := r') hk hr hr' hZ rfl
    have m1 : 2 * kq - 6 ≤ 2 * kq + r ∧ 2 * kq + r ≤ 2 * kq + 6 := ⟨by linarith, by linarith⟩
    have m2 : 2 * kq - 6 ≤ 2 * kq + r' ∧ 2 * kq + r' ≤ 2 * kq + 6 := ⟨by linarith, by linarith⟩
    constructor
    · exact otklon2 hk hv w0 hw (by linarith) m1 m2 h t hβ2 (by linarith) hβ
    · intro hv0
      exact otklon2 hk hv0 w0 hw' (by linarith) m2 m1 (by rw [add_comm]; exact h) t hβ2 (by linarith) hβ
  -- первый проход
  have a1 := vklad_grubo hk cS1 fun z hz => (nS1 z hz).2
  have a2 := vklad_grubo hk cL1 fun z hz => (nL1 z hz).2.2
  have a3 := vklad_grubo hk cS2 fun z hz => (nS2 z hz).2
  have a4 := vklad_grubo hk cL2 fun z hz => (nL2 z hz).2.2
  rw [hq1] at a1; rw [hq2] at a2; rw [hq3] at a3; rw [hq4] at a4
  have eR : 4 * (r + r') * kq ^ 2 = 4 * ρ * kq ^ 2 + (4 * S1.card * kq ^ 2 + 4 * L1.card * kq ^ 2
      + 4 * S2.card * kq ^ 2 + 4 * L2.card * kq ^ 2) := by rw [hρ]; ring
  obtain ⟨b1, b2⟩ := shag 120 (152/10) (by norm_num) (by norm_num) (by norm_num) (by
    rw [abs_le, eR]; constructor <;> linarith)
  have v0 : 0 ≤ v' := by
    have := (abs_le.mp b1).1; unfold tau at this; linarith
  have b2 := b2 v0
  obtain ⟨b3, b4⟩ := abs_le.mp b1
  obtain ⟨b5, b6⟩ := abs_le.mp b2
  unfold tau at b3 b4 b5 b6
  -- второй проход
  have c1 := vklad_kor hk cS1 (c := s) (by linarith) fun z hz => (nS1 z hz).1
  have c2 := vklad_dl hk cL1 (lo := l - 7) (hi := l) (by linarith) (by linarith)
    fun z hz => ⟨(nL1 z hz).1, (nL1 z hz).2.1⟩
  have c3 := vklad_kor hk cS2 (c := s') (by linarith) fun z hz => (nS2 z hz).1
  have c4 := vklad_dl hk cL2 (lo := l' - 7) (hi := l') (by linarith) (by linarith)
    fun z hz => ⟨(nL2 z hz).1, (nL2 z hz).2.1⟩
  rw [hq1] at c1; rw [hq2] at c2; rw [hq3] at c3; rw [hq4] at c4
  obtain ⟨d1, d2⟩ := shag 72 (99/10) (by norm_num) (by norm_num) (by norm_num) (by
    rw [abs_le, eR]; constructor <;> linarith)
  exact ⟨d1, d2 v0⟩

/-- Если нет ни одной чётной диагонали одного семейства, квадратов слишком много. -/
theorem massa11 {k b b' : ℤ} (hk : 587 ≤ k) (h1 : k - 1 ≤ b) (h2 : b ≤ k + 4) (h3 : 0 ≤ b')
    (h : 4 * k * (k + 1) * (2 * k + 1) + 2 * b * (4 * b ^ 2 - 1) + 2 * b' * (4 * b' ^ 2 - 1)
      ≤ 2 * k * (4 * k ^ 2 - 1) + 60 * k ^ 2) : False := by
  have a1 : (k - 1) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
  have a2 : 0 ≤ 2 * b' * (4 * b' ^ 2 - 1) := by
    rcases eq_or_lt_of_le h3 with e | e
    · rw [← e]; norm_num
    · have : 1 ≤ b' := e
      have h5 : 1 ≤ b' ^ 2 := by nlinarith
      exact mul_nonneg (by linarith) (by linarith)
  have a3 : 587 * k ^ 2 ≤ k ^ 3 := by
    rw [show k ^ 3 = k * k ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hk (sq_nonneg k)
  have a4 : 587 * k ≤ k ^ 2 := by
    rw [show k ^ 2 = k * k by ring]; exact mul_le_mul_of_nonneg_right hk (by linarith)
  have e1 : (k - 1) ^ 3 = k ^ 3 - 3 * k ^ 2 + 3 * k - 1 := by ring
  linarith [show 4 * k * (k + 1) * (2 * k + 1) = 8 * k ^ 3 + 12 * k ^ 2 + 4 * k by ring,
    show 2 * b * (4 * b ^ 2 - 1) = 8 * b ^ 3 - 2 * b by ring,
    show 2 * k * (4 * k ^ 2 - 1) = 8 * k ^ 3 - 2 * k by ring]

end

end Granica
