import Granica.Ferzi

/-!
# Доска 2397 (k = 599): точная сумма весов

Единственный набор вида 00 с почти нулевым запасом: a = 127, {t, u} = {734, 966}.
Веса умножены на 2·10¹²·599² и становятся целыми, сумму считает ядро Lean.
Точный запас около 0,0027.
-/

namespace Granica

open Finset

def M599 : ℤ := 2000000000000 * 599 ^ 2

/-- Сумма целых g 0 + ... + g (n-1). -/
def nab (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => nab g n + g n

theorem nab_le {g : ℕ → ℤ} {f : ℕ → ℚ} (n : ℕ) (h : ∀ i < n, (g i : ℚ) ≤ M599 * f i) :
    (nab g n : ℚ) ≤ M599 * ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [nab]
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h n (by omega)
    unfold nab; push_cast; linarith

/-- Столбец с номером 2i. -/
def gO (i : ℕ) : ℤ :=
  let i : ℤ := i
  let a := 4283800000000 * i ^ 2
  420800000000 * i ^ 2 + if 5 * i < 599 then a else
    min a (min (179400500000000000 - 24498 * (10000 * i - 3284916) ^ 2)
      (98742035200000000 + 42838 * (10000 * i - 5528770) ^ 2))

/-- Длинная диагональ с половинным номером z. -/
def gD (z : ℕ) : ℤ :=
  let z : ℤ := z
  let a := 64440659600000000 + 1224900000000 * z ^ 2
  let c := 294360340400000000 + 12249 * (10000 * z - 6569832) ^ 2
  (if 5 * z < 3 * 599 then a else if z < 599 then
    min a (min (309429982400000000 - 21419 * (10000 * z - 5528770) ^ 2) c) else c)
    - 210400000000 * z ^ 2

/-- Короткая диагональ у центра. -/
def gK (z : ℕ) : ℤ := 358801000000000000 - 2352300000000 * (z : ℤ) ^ 2

theorem gO_le (i : ℕ) : (gO i : ℚ) ≤ M599 * vO 599 (2 * i) := by
  have e : mo (2 * (i : ℤ)) / (2 * ((599 : ℕ) : ℚ)) = i / 599 := by
    rw [mo_dva, mo_nat, mul_div_mul_left _ _ (by norm_num)]; norm_num
  unfold vO; rw [e]
  have h1 : (420800000000 * (i : ℚ) ^ 2) = M599 * (lam * ((i : ℚ) / 599) ^ 2) := by
    unfold M599 lam; push_cast; ring
  have a0 : (4283800000000 * (i : ℚ) ^ 2) = M599 * p0 ((i : ℚ) / 599) := by
    unfold M599 p0; push_cast; ring
  have a1 : (179400500000000000 - 24498 * (10000 * (i : ℚ) - 3284916) ^ 2) = M599 * pH ((i : ℚ) / 599) := by
    unfold M599 pH; push_cast; ring
  have a2 : (98742035200000000 + 42838 * (10000 * (i : ℚ) - 5528770) ^ 2) = M599 * ps ((i : ℚ) / 599) := by
    unfold M599 ps; push_cast; ring
  have hM : (0 : ℚ) < M599 := by norm_num [M599]
  have key : ((if 5 * (i : ℤ) < 599 then 4283800000000 * (i : ℤ) ^ 2 else
    min (4283800000000 * (i : ℤ) ^ 2) (min (179400500000000000 - 24498 * (10000 * (i : ℤ) - 3284916) ^ 2)
      (98742035200000000 + 42838 * (10000 * (i : ℤ) - 5528770) ^ 2)) : ℤ) : ℚ)
      ≤ M599 * vesOsi ((i : ℚ) / 599) := by
    unfold vesOsi
    have hc : (5 * (i : ℤ) < 599) ↔ (i : ℚ) / 599 < 1/5 := by
      rw [div_lt_iff₀ (by norm_num)]
      constructor
      · intro h; have : (5 * (i : ℚ) < 599) := by exact_mod_cast h
        linarith
      · intro h; have : (5 * (i : ℚ) < 599) := by linarith
        exact_mod_cast this
    split_ifs with c1 c2 c2
    · push_cast; rw [a0]
    · exact absurd (hc.mp c1) c2
    · exact absurd (hc.mpr c2) c1
    · push_cast
      rw [mul_min_of_nonneg _ _ hM.le, mul_min_of_nonneg _ _ hM.le, ← a0, ← a1, ← a2]
  unfold gO
  rw [Int.cast_add]
  push_cast at key ⊢
  rw [h1]; linarith

theorem gD_le (z : ℕ) : (gD z : ℚ) ≤ M599 * vD 599 z := by
  have e : mo (z : ℤ) / ((599 : ℕ) : ℚ) = z / 599 := by rw [mo_nat]; norm_num
  unfold vD; rw [e]
  have h1 : (210400000000 * (z : ℚ) ^ 2) = M599 * (lam / 2 * ((z : ℚ) / 599) ^ 2) := by
    unfold M599 lam; push_cast; ring
  have a0 : (64440659600000000 + 1224900000000 * (z : ℚ) ^ 2) = M599 * qi ((z : ℚ) / 599) := by
    unfold M599 qi; push_cast; ring
  have a1 : (309429982400000000 - 21419 * (10000 * (z : ℚ) - 5528770) ^ 2) = M599 * qm ((z : ℚ) / 599) := by
    unfold M599 qm; push_cast; ring
  have a2 : (294360340400000000 + 12249 * (10000 * (z : ℚ) - 6569832) ^ 2) = M599 * qo ((z : ℚ) / 599) := by
    unfold M599 qo; push_cast; ring
  have hM : (0 : ℚ) < M599 := by norm_num [M599]
  have key : ((if 5 * (z : ℤ) < 3 * 599 then 64440659600000000 + 1224900000000 * (z : ℤ) ^ 2
      else if (z : ℤ) < 599 then min (64440659600000000 + 1224900000000 * (z : ℤ) ^ 2)
        (min (309429982400000000 - 21419 * (10000 * (z : ℤ) - 5528770) ^ 2)
          (294360340400000000 + 12249 * (10000 * (z : ℤ) - 6569832) ^ 2))
      else 294360340400000000 + 12249 * (10000 * (z : ℤ) - 6569832) ^ 2 : ℤ) : ℚ)
      ≤ M599 * vesDl ((z : ℚ) / 599) := by
    unfold vesDl
    have hc : (5 * (z : ℤ) < 3 * 599) ↔ (z : ℚ) / 599 < 3/5 := by
      rw [div_lt_iff₀ (by norm_num)]
      constructor
      · intro h; have : (5 * (z : ℚ) < 3 * 599) := by exact_mod_cast h
        linarith
      · intro h; have : (5 * (z : ℚ) < 3 * 599) := by linarith
        exact_mod_cast this
    have hd : ((z : ℤ) < 599) ↔ (z : ℚ) / 599 < 1 := by
      rw [div_lt_iff₀ (by norm_num)]
      constructor
      · intro h; have : ((z : ℚ) < 599) := by exact_mod_cast h
        linarith
      · intro h; have : ((z : ℚ) < 599) := by linarith
        exact_mod_cast this
    by_cases c1 : 5 * (z : ℤ) < 3 * 599
    · rw [ite_eq_left c1, ite_eq_left (hc.mp c1)]; push_cast; rw [a0]
    · rw [ite_eq_right c1, ite_eq_right (fun h => c1 (hc.mpr h))]
      by_cases c2 : (z : ℤ) < 599
      · rw [ite_eq_left c2, ite_eq_left (hd.mp c2)]
        push_cast
        rw [mul_min_of_nonneg _ _ hM.le, mul_min_of_nonneg _ _ hM.le, ← a0, ← a1, ← a2]
      · rw [ite_eq_right c2, ite_eq_right (fun h => c2 (hd.mpr h))]; push_cast; rw [a2]
  unfold gD
  rw [Int.cast_sub]
  push_cast at key ⊢
  rw [h1]; linarith

theorem gK_le (z : ℕ) : (gK z : ℚ) ≤ M599 * vK 599 z := by
  have e : mo (z : ℤ) / ((599 : ℕ) : ℚ) = z / 599 := by rw [mo_nat]; norm_num
  unfold vK; rw [e]
  have h := kor_ge_g1 (t := (z : ℚ) / 599) (by positivity)
  have hM : (0 : ℚ) < M599 := by norm_num [M599]
  have h2 := mul_le_mul_of_nonneg_left h hM.le
  have h1 : (gK z : ℚ) = M599 * (g1 ((z : ℚ) / 599) - lam / 2 * ((z : ℚ) / 599) ^ 2) := by
    unfold gK M599 g1 lam; push_cast; ring
  rw [h1, mul_sub, mul_sub]; linarith

set_option maxRecDepth 100000 in
/-- Сам счёт. Коэффициенты: столбцы и строки 2·2, диагонали 2·2, по центру отдельно. -/
theorem schet599 : 1199 * M599 < 4 * nab (fun i => gO (i + 1)) 599
    + 2 * (gK 0 + 2 * nab (fun i => gK (2 * i + 2)) 126 + 2 * nab (fun i => gD (2 * i + 1)) 472)
    + 2 * (-(1052 * 200000000 * 734 ^ 2) + 12249 * (10000 * 734 - 6569832) ^ 2)
    + 2 * (-(1052 * 200000000 * 966 ^ 2) + 12249 * (10000 * 966 - 6569832) ^ 2) := by
  decide +kernel

end Granica
