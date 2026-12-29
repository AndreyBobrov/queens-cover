import Granica.Ploshchad
import Granica.Vid10
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Суммы весов по классам линий

Веса сдвинуты по закону параллелограмма: у столбца x прибавлено λ(x/2k)², у диагонали с половинным
номером z отнято (λ/2)(z/k)². У каждой клетки сумма от этого не меняется.
Здесь суммы сдвинутых весов по всем столбцам и по классам диагоналей оценены снизу.
-/

namespace Granica

open Finset

def lam : ℚ := 2104/10000

/-- Модуль целого числа как дробь. -/
def mo (z : ℤ) : ℚ := ((|z| : ℤ) : ℚ)

theorem mo_nonneg (z : ℤ) : 0 ≤ mo z := by unfold mo; exact_mod_cast abs_nonneg z
theorem mo_neg (z : ℤ) : mo (-z) = mo z := by unfold mo; rw [abs_neg]
theorem mo_nat (n : ℕ) : mo (n : ℤ) = n := by unfold mo; rw [abs_of_nonneg (by omega)]; simp
theorem mo_sq (z : ℤ) : mo z ^ 2 = (z : ℚ) ^ 2 := by
  unfold mo; rw [← Int.cast_pow, sq_abs, Int.cast_pow]

/-- Сдвинутый вес столбца или строки x. -/
def vO (k : ℕ) (x : ℤ) : ℚ := vesOsi (mo x / (2 * k)) + lam * (mo x / (2 * k)) ^ 2
/-- Сдвинутый вес длинной диагонали с половинным номером z. -/
def vD (k : ℕ) (z : ℤ) : ℚ := vesDl (mo z / k) - lam / 2 * (mo z / k) ^ 2
/-- Сдвинутый вес короткой диагонали. -/
def vK (k : ℕ) (z : ℤ) : ℚ := vesKor (mo z / k) - lam / 2 * (mo z / k) ^ 2

/-! ## Сумма не меньше площади -/

section
variable {f F : ℚ → ℚ} {K ε R : ℚ}

theorem summa_nech (hF : F 0 = 0)
    (hc : ∀ j : ℕ, 1 ≤ j → ((j : ℚ) + 1) / K ≤ R →
      K * (F (((j : ℚ) + 1) / K) - F (((j : ℚ) - 1) / K)) ≤ 2 * f (j / K) + 2 * ε)
    (hK : 0 < K) (b : ℕ) (hb : 2 * (b : ℚ) / K ≤ R) :
    K * F (2 * b / K) - 2 * b * ε ≤ ∑ z ∈ nech b, f (mo z / K) := by
  induction b with
  | zero => rw [nech_zero, sum_empty]; simp [hF]
  | succ b ih =>
    have e1 : mo (2 * (b : ℤ) + 1) = ((2 * b + 1 : ℕ) : ℚ) := by rw [← mo_nat]; push_cast; rfl
    rw [sum_nech_succ, mo_neg, e1]
    have h1 := hc (2 * b + 1) (by omega) (by push_cast at hb ⊢; convert hb using 2; ring)
    have h2 := ih (le_trans (div_le_div_of_nonneg_right (by push_cast; linarith) hK.le) hb)
    have e2 : (((2 * b + 1 : ℕ) : ℚ) + 1) / K = 2 * ((b + 1 : ℕ) : ℚ) / K := by push_cast; ring
    have e3 : (((2 * b + 1 : ℕ) : ℚ) - 1) / K = 2 * (b : ℚ) / K := by push_cast; ring
    rw [e2, e3] at h1
    push_cast at h1 h2 ⊢; linarith

theorem summa_chet (h0 : K * F (1 / K) ≤ f 0 + ε)
    (hc : ∀ j : ℕ, 1 ≤ j → ((j : ℚ) + 1) / K ≤ R →
      K * (F (((j : ℚ) + 1) / K) - F (((j : ℚ) - 1) / K)) ≤ 2 * f (j / K) + 2 * ε)
    (hK : 0 < K) (a : ℕ) (hb : (2 * (a : ℚ) + 1) / K ≤ R) :
    K * F ((2 * a + 1) / K) - (2 * a + 1) * ε ≤ ∑ z ∈ chet (a + 1), f (mo z / K) := by
  induction a with
  | zero =>
    rw [chet_one, sum_singleton]
    have : mo 0 = 0 := by simp [mo]
    rw [this, zero_div]; simpa using h0
  | succ a ih =>
    have e1 : mo (2 * ((a : ℤ) + 1)) = ((2 * a + 2 : ℕ) : ℚ) := by
      rw [← mo_nat]; push_cast; congr 1
    rw [sum_chet_succ, mo_neg, e1]
    have h1 := hc (2 * a + 2) (by omega) (by push_cast at hb ⊢; convert hb using 2; ring)
    have h2 := ih (le_trans (div_le_div_of_nonneg_right (by push_cast; linarith) hK.le) hb)
    have e2 : (((2 * a + 2 : ℕ) : ℚ) + 1) / K = (2 * ((a + 1 : ℕ) : ℚ) + 1) / K := by push_cast; ring
    have e3 : (((2 * a + 2 : ℕ) : ℚ) - 1) / K = (2 * (a : ℚ) + 1) / K := by push_cast; ring
    rw [e2, e3] at h1
    push_cast at h1 h2 ⊢; linarith

theorem summa_ost (hF : F 0 = 0) {c : ℤ} (hc' : c = 1 ∨ c = 3)
    (hc : ∀ j : ℕ, 1 ≤ j → ((j : ℚ) + 1) / K ≤ R →
      K * (F (((j : ℚ) + 1) / K) - F (((j : ℚ) - 1) / K)) ≤ 2 * f (j / K) + 2 * ε)
    (hK : 0 < K) (b : ℕ) (hb : 2 * (b : ℚ) / K ≤ R) :
    K / 2 * F (2 * b / K) - b * ε ≤ ∑ z ∈ ost c b, f (mo z / K) := by
  induction b with
  | zero => rw [ost_zero, sum_empty]; simp [hF]
  | succ b ih =>
    have e0 : mo (2 * (b : ℤ) + 1) = ((2 * b + 1 : ℕ) : ℚ) := by rw [← mo_nat]; push_cast; rfl
    have e1 : mo (nomer c b) = ((2 * b + 1 : ℕ) : ℚ) := by
      unfold nomer; split_ifs
      · exact e0
      · rw [mo_neg]; exact e0
    rw [sum_ost_succ hc', e1]
    have h1 := hc (2 * b + 1) (by omega) (by push_cast at hb ⊢; convert hb using 2; ring)
    have h2 := ih (le_trans (div_le_div_of_nonneg_right (by push_cast; linarith) hK.le) hb)
    have e2 : (((2 * b + 1 : ℕ) : ℚ) + 1) / K = 2 * ((b + 1 : ℕ) : ℚ) / K := by push_cast; ring
    have e3 : (((2 * b + 1 : ℕ) : ℚ) - 1) / K = 2 * (b : ℚ) / K := by push_cast; ring
    rw [e2, e3] at h1
    push_cast at h1 h2 ⊢; linarith

end

/-! ## Клетки для наших весов -/

theorem FC_nol : FC 0 = 0 := by rw [FC1 0 le_rfl (by norm_num [u1])]; ring
theorem FL_nol : FL 0 = 0 := by rw [FL1 0 le_rfl (by norm_num [t1])]; ring

theorem shagC {K : ℚ} (hK : 500 ≤ K) (j : ℕ) (hj : 1 ≤ j) (hR : ((j : ℚ) + 1) / K ≤ 1) :
    K * (FC (((j : ℚ) + 1) / K) - FC (((j : ℚ) - 1) / K))
      ≤ 2 * vesOsi (j / K) + 2 * (21419/30000 / K ^ 2 + eta) := by
  have h0 : 0 < K := by linarith
  have hj' : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have h1 : 0 ≤ (j : ℚ) / K - 1 / K := by rw [← sub_div]; exact div_nonneg (by linarith) h0.le
  have h2 := kletkaC (u := j / K) (h := 1 / K) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) hK) h1 (by rw [← add_div]; exact hR)
  rw [← add_div, ← sub_div] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 h0.le
  refine h3.trans (le_of_eq ?_)
  field_simp; ring

theorem shagL {K : ℚ} (hK : 500 ≤ K) (j : ℕ) (hj : 1 ≤ j) (hR : ((j : ℚ) + 1) / K ≤ 3) :
    K * (FL (((j : ℚ) + 1) / K) - FL (((j : ℚ) - 1) / K))
      ≤ 2 * vesDl (j / K) + 2 * (12249/60000 / K ^ 2 + eta) := by
  have h0 : 0 < K := by linarith
  have hj' : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have h1 : 0 ≤ (j : ℚ) / K - 1 / K := by rw [← sub_div]; exact div_nonneg (by linarith) h0.le
  have h2 := kletkaL (t := j / K) (h := 1 / K) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) hK) h1 (by rw [← add_div]; exact hR)
  rw [← add_div, ← sub_div] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 h0.le
  refine h3.trans (le_of_eq ?_)
  field_simp; ring

theorem nachaloC {K : ℚ} (hK : 500 ≤ K) :
    K * FC (1 / K) ≤ vesOsi 0 + (21419/30000 / K ^ 2 + eta) := by
  have h0 : 0 < K := by linarith
  have h1 : 1 / K ≤ u1 := (one_div_le_one_div_of_le (by norm_num) hK).trans (by norm_num [u1])
  rw [FC1 _ (by positivity) h1]
  have : vesOsi 0 = 0 := by norm_num [vesOsi, p0]
  rw [this]; unfold P0 eta
  have : K * (21419 / 30000 * (1 / K) ^ 3 + -(21419 / 30000 * 0 ^ 3)) = 21419/30000 / K ^ 2 := by
    field_simp; ring
  rw [this]; linarith

theorem nachaloL {K : ℚ} (hK : 500 ≤ K) :
    K * FL (1 / K) ≤ vesDl 0 + (12249/60000 / K ^ 2 + eta) := by
  have h0 : 0 < K := by linarith
  have h1 : 1 / K ≤ t1 := (one_div_le_one_div_of_le (by norm_num) hK).trans (by norm_num [t1])
  rw [FL1 _ (by positivity) h1]
  have : vesDl 0 = 898/10000 := by norm_num [vesDl, qi]
  rw [this]; unfold QI eta
  have : K * (898 / 10000 * (1 / K) + 12249 / 60000 * (1 / K) ^ 3
      + -(898 / 10000 * 0 + 12249 / 60000 * 0 ^ 3)) = 898/10000 + 12249/60000 / K ^ 2 := by
    field_simp; ring
  rw [this]; linarith

end Granica
