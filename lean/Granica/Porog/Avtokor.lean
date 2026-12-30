import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Конечная лемма об автокорреляции (для `Ravnomernost.lean`)

`G` любая конечная коммутативная группа, на деле остатки по модулю `m`.
Если множество с индикатором `R` почти симметрично относительно `i` в среднем с весом `v`,
вес почти равномерен по чётности, то `R` занимает меньше 1/8 группы.
Анализа Фурье нет: только неравенство Коши-Буняковского и один неотрицательный квадрат.
-/

namespace Granica.Porog

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Сдвиг не меняет сумму по группе. -/
private lemma sdvig (g : G → ℝ) (a : G) : ∑ x, g (x + a) = ∑ x, g x :=
  Equiv.sum_comp (Equiv.addRight a) g

/-- Отражение не меняет сумму по группе. -/
private lemma otrazh (g : G → ℝ) (a : G) : ∑ x, g (a - x) = ∑ x, g x :=
  Equiv.sum_comp (Equiv.subLeft a) g

/-- Автокорреляция. -/
private def ak (f : G → ℝ) (d : G) : ℝ := ∑ u, f (u + d) * f u

/-- Свёртка с собой. -/
private def sv (f : G → ℝ) (d : G) : ℝ := ∑ u, f u * f (d - u)

/-- Суммы квадратов автокорреляции и свёртки равны. -/
private lemma ak_sv (f : G → ℝ) : ∑ d, sv f d ^ 2 = ∑ d, ak f d ^ 2 := by
  have h1 : ∑ d, sv f d ^ 2 = ∑ x, ∑ y, ∑ d, f x * f (d - x) * (f y * f (d - y)) := by
    simp only [sv, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  have h2 : ∑ d, ak f d ^ 2 = ∑ x, ∑ y, ∑ d, f (x + d) * f x * (f (y + d) * f y) := by
    simp only [ak, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  rw [h1, h2]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← sdvig (fun d => f x * f (d - x) * (f y * f (d - y))) (x + y)]
  refine sum_congr rfl fun d _ => ?_
  rw [show d + (x + y) - x = y + d by abel, show d + (x + y) - y = x + d by abel]
  ring

/-- Двойная сумма по разности. -/
private lemma dv_razn (g h : G → ℝ) :
    ∑ x, ∑ y, g (x - y) * h (x + y) = ∑ z, g z * ∑ y, h (z + (y + y)) := by
  rw [sum_comm]
  have : ∀ y, ∑ x, g (x - y) * h (x + y) = ∑ z, g z * h (z + (y + y)) := by
    intro y
    rw [← sdvig (fun x => g (x - y) * h (x + y)) y]
    refine sum_congr rfl fun z _ => ?_
    rw [add_sub_cancel_right, add_assoc]
  simp only [this, mul_sum]
  exact sum_comm

private lemma kv_ak (f : G → ℝ) : ∑ x, ∑ y, f x * f y * ak f (x - y) = ∑ d, ak f d ^ 2 := by
  rw [sum_comm]
  have : ∀ y, ∑ x, f x * f y * ak f (x - y) = ∑ d, f (y + d) * f y * ak f d := by
    intro y
    rw [← sdvig (fun x => f x * f y * ak f (x - y)) y]
    refine sum_congr rfl fun z _ => ?_
    rw [add_sub_cancel_right, add_comm z y]
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_mul, sq]
  rfl

private lemma kv_sv (f : G → ℝ) : ∑ x, ∑ y, f x * f y * sv f (x + y) = ∑ d, sv f d ^ 2 := by
  have : ∀ x, ∑ y, f x * f y * sv f (x + y) = ∑ d, f x * f (d - x) * sv f d := by
    intro x
    rw [← sdvig (fun d => f x * f (d - x) * sv f d) x]
    refine sum_congr rfl fun z _ => ?_
    rw [add_sub_cancel_right, add_comm z x]
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_mul, sq]
  rfl

private lemma dv_post (g : G → ℝ) :
    ∑ x : G, ∑ y, g (x - y) = Fintype.card G * ∑ z, g z ∧
    ∑ x : G, ∑ y, g (x + y) = Fintype.card G * ∑ z, g z := by
  constructor
  · simp only [otrazh, sum_const, card_univ, nsmul_eq_mul]
  · have : ∀ x, ∑ y, g (x + y) = ∑ z, g z := fun x => by
      rw [← sdvig g x]; exact sum_congr rfl fun y _ => by rw [add_comm]
    simp only [this, sum_const, card_univ, nsmul_eq_mul]

/-- Раскрытый неотрицательный квадрат. -/
private lemma kvadrat (f : G → ℝ) :
    2 * Fintype.card G * ∑ d, ak f d ^ 2 ≤ (Fintype.card G) ^ 2 * (∑ x, f x ^ 2) ^ 2
      + 2 * ∑ x, ∑ y, ak f (x - y) * sv f (x + y) := by
  set N : ℝ := (Fintype.card G : ℝ)
  have h0 : 0 ≤ ∑ x, ∑ y, (N * (f x * f y) - ak f (x - y) - sv f (x + y)) ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _
  have h1 : ∑ x, ∑ y, (N * (f x * f y) - ak f (x - y) - sv f (x + y)) ^ 2
      = N ^ 2 * ∑ x, ∑ y, f x ^ 2 * f y ^ 2 + ∑ x, ∑ y, ak f (x - y) ^ 2
        + ∑ x, ∑ y, sv f (x + y) ^ 2 - 2 * N * ∑ x, ∑ y, f x * f y * ak f (x - y)
        - 2 * N * ∑ x, ∑ y, f x * f y * sv f (x + y)
        + 2 * ∑ x, ∑ y, ak f (x - y) * sv f (x + y) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [h1, kv_ak, kv_sv, (dv_post fun d => ak f d ^ 2).1, (dv_post fun d => sv f d ^ 2).2, ak_sv,
    ← sum_mul_sum] at h0
  nlinarith [h0]

/-- Оценка смешанного слагаемого: суммы `f` по классам чётности малы. -/
private lemma smesh (f : G → ℝ) (M t : ℝ) (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M)
    (ht : ∀ w, |∑ y, f (w + (y + y))| ≤ t) :
    ∑ x, ∑ y, ak f (x - y) * sv f (x + y) ≤ (Fintype.card G) ^ 3 * M ^ 3 * t := by
  set N : ℝ := (Fintype.card G : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hpost : ∀ c : ℝ, ∑ _x : G, c = N * c := fun c => by
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h1 : ∀ z, |ak f z| ≤ N * (M * M) := by
    intro z
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← hpost]
    refine sum_le_sum fun u _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hf _) (hf _) (abs_nonneg _) hM
  have h2 : ∀ z, |∑ y, sv f (z + (y + y))| ≤ N * (M * t) := by
    intro z
    have : ∑ y, sv f (z + (y + y)) = ∑ u, f u * ∑ y, f (z - u + (y + y)) := by
      simp only [sv, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
      rw [show z + (y + y) - u = z - u + (y + y) by abel]
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← hpost]
    refine sum_le_sum fun u _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hf _) (ht _) (abs_nonneg _) hM
  rw [dv_razn]
  have h3 : ∑ z, ak f z * ∑ y, sv f (z + (y + y)) ≤ ∑ _z : G, N * (M * M) * (N * (M * t)) := by
    refine sum_le_sum fun z _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (h1 z) (h2 z) (abs_nonneg _) (by positivity)
  rw [hpost] at h3
  calc _ ≤ _ := h3
    _ = _ := by ring

/-- Число пар `a`, `a + d` в `R`. -/
private def par (R : G → ℝ) (d : G) : ℝ := ∑ a, R (a + d) * R a

/-- Сумма квадратов взвешенных отражений через автокорреляции. -/
private lemma summa_kv (v R : G → ℝ) :
    ∑ a, (∑ i, v i * R (i + i - a)) ^ 2 = ∑ d, ak v d * par R (d + d) := by
  have h1 : ∑ a, (∑ i, v i * R (i + i - a)) ^ 2
      = ∑ j, ∑ i, v i * v j * ∑ a, R (i + i - a) * R (j + j - a) := by
    have h : ∀ a, (∑ i, v i * R (i + i - a)) ^ 2
        = ∑ j, ∑ i, v i * v j * (R (i + i - a) * R (j + j - a)) := by
      intro a
      rw [sq, sum_mul_sum, sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    simp only [h, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  have h2 : ∀ i j, ∑ a, R (i + i - a) * R (j + j - a) = par R (i - j + (i - j)) := by
    intro i j
    rw [par, ← otrazh _ (j + j)]
    refine sum_congr rfl fun a _ => ?_
    rw [show i + i - (j + j - a) = a + (i - j + (i - j)) by abel, sub_sub_cancel]
  have h3 : ∀ j, ∑ i, v i * v j * par R (i - j + (i - j))
      = ∑ d, v (j + d) * v j * par R (d + d) := by
    intro j
    rw [← sdvig (fun i => v i * v j * par R (i - j + (i - j))) j]
    refine sum_congr rfl fun d _ => ?_
    rw [add_sub_cancel_right, add_comm d j]
  rw [h1]
  simp only [h2, h3]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => by rw [← sum_mul]; rfl

/-- Вычитание среднего из веса. -/
private lemma ak_sred (f : G → ℝ) (c : ℝ) (h0 : ∑ x, f x = 0) (d : G) :
    ak (fun x => f x + c) d = ak f d + Fintype.card G * c ^ 2 := by
  have h1 : ∑ u, f (u + d) = 0 := by rw [sdvig, h0]
  have h2 : ak (fun x => f x + c) d
      = ak f d + c * ∑ u, f (u + d) + c * ∑ u, f u + ∑ _u : G, c ^ 2 := by
    simp only [ak, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  rw [h2, h1, h0, sum_const, card_univ, nsmul_eq_mul]
  ring

private lemma ak_summa (f : G → ℝ) (h0 : ∑ x, f x = 0) : ∑ d, ak f d = 0 := by
  simp only [ak]
  rw [sum_comm]
  have : ∀ u, ∑ d, f (u + d) * f u = 0 := fun u => by
    rw [← sum_mul]
    simp only [add_comm u]
    rw [sdvig, h0, zero_mul]
  simp only [this, sum_const_zero]

/-- Сумма квадратов автокорреляции: почти половина от наибольшего мыслимого. -/
private lemma energiya (f : G → ℝ) (hN : (0 : ℝ) < Fintype.card G) (hf : ∀ x, |f x| ≤ 1.005)
    (hF : ∑ x, f x ^ 2 ≤ 1.00401 * Fintype.card G)
    (ht : ∀ w, |∑ y, f (w + (y + y))| ≤ 0.0005 * Fintype.card G) :
    ∑ d, ak f d ^ 2 ≤ 0.5046 * (Fintype.card G : ℝ) ^ 3 := by
  have h1 := kvadrat f
  have h2 := smesh f _ _ (by norm_num) hf ht
  set N : ℝ := (Fintype.card G : ℝ)
  have h3 : (∑ x, f x ^ 2) ^ 2 ≤ (1.00401 * N) ^ 2 :=
    pow_le_pow_left₀ (sum_nonneg fun x _ => sq_nonneg _) hF 2
  have h4 : N ^ 2 * (∑ x, f x ^ 2) ^ 2 ≤ N ^ 2 * (1.00401 * N) ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 0 < N ^ 4 := by positivity
  have h6 : N * ∑ d, ak f d ^ 2 ≤ N * (0.5046 * N ^ 3) := by
    linarith [h1, h2, h4, h5]
  exact le_of_mul_le_mul_left h6 hN

/-- Число пар в среднем по чётным сдвигам. -/
private lemma par_summa (R : G → ℝ) (c : ℝ) (hR : ∀ a, 0 ≤ R a)
    (h : ∀ w, ∑ y, R (w + (y + y)) ≤ c) : ∑ d, par R (d + d) ≤ c * ∑ a, R a := by
  simp only [par]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h a) (hR a)

private lemma par_gran (R : G → ℝ) (h0 : ∀ a, 0 ≤ R a)
    (h1 : ∀ a, R a ≤ 1) (d : G) :
    0 ≤ par R d ∧ par R d ≤ ∑ a, R a :=
  ⟨sum_nonneg fun _ _ => mul_nonneg (h0 _) (h0 _),
    sum_le_sum fun _ _ => mul_le_of_le_one_left (h0 _) (h1 _)⟩

/-- Коши-Буняковский для автокорреляции и числа пар без среднего. -/
private lemma koshi (f R : G → ℝ) (h0 : ∀ a, 0 ≤ R a) (h1 : ∀ a, R a ≤ 1) (hf : ∑ x, f x = 0)
    (hE : ∑ d, ak f d ^ 2 ≤ 0.5046 * (Fintype.card G : ℝ) ^ 3) :
    ∑ d, ak f d * par R (d + d) ≤ 0.3552 * (Fintype.card G : ℝ) ^ 2 * ∑ a, R a := by
  set N : ℝ := (Fintype.card G : ℝ)
  set r := ∑ a, R a
  have hr : 0 ≤ r := sum_nonneg fun a _ => h0 a
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have h2 : ∑ d, ak f d * par R (d + d) = ∑ d, ak f d * (par R (d + d) - r / 2) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [ak_summa f hf, zero_mul, sub_zero]
  have h3 := sum_mul_sq_le_sq_mul_sq univ (ak f) fun d => par R (d + d) - r / 2
  have h4 : ∑ d : G, (par R (d + d) - r / 2) ^ 2 ≤ N * (r / 2) ^ 2 := by
    have : ∑ _d : G, (r / 2) ^ 2 = N * (r / 2) ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
    rw [← this]
    refine sum_le_sum fun d _ => ?_
    obtain ⟨p0, p1⟩ := par_gran R h0 h1 (d + d)
    exact sq_le_sq' (by linarith) (by linarith)
  rw [h2]
  refine le_of_sq_le_sq ?_ (by positivity)
  refine h3.trans ((mul_le_mul hE h4 (sum_nonneg fun d _ => sq_nonneg _) (by positivity)).trans ?_)
  have h5 : 0 ≤ N ^ 4 * r ^ 2 := by positivity
  linarith [h5]

/-- Сумма квадратов взвешенных отражений. -/
private lemma otrazheniya (v R : G → ℝ) (hN : (0 : ℝ) < Fintype.card G) (hv0 : ∀ i, 0 ≤ v i)
    (hv2 : ∀ i, v i ≤ 2.004) (h0 : ∀ a, 0 ≤ R a) (h1 : ∀ a, R a ≤ 1)
    (hV1 : 0.9996 * (Fintype.card G : ℝ) ≤ ∑ i, v i)
    (hV2 : ∑ i, v i ≤ 1.0001 * Fintype.card G)
    (hpv : ∀ w, |∑ y, v (w + (y + y)) - ∑ i, v i| ≤ 0.0005 * Fintype.card G)
    (hpR : ∀ w, ∑ y, R (w + (y + y)) ≤ 0.5015 * Fintype.card G) :
    ∑ a, (∑ i, v i * R (i + i - a)) ^ 2 ≤ 0.85681 * (Fintype.card G : ℝ) ^ 2 * ∑ a, R a := by
  have hs : ∀ c : ℝ, ∑ _x : G, c = Fintype.card G * c := fun c => by
    rw [sum_const, card_univ, nsmul_eq_mul]
  have hpar := par_summa R _ h0 hpR
  have hen := energiya fun x => v x - (∑ i, v i) / Fintype.card G
  have hko := koshi fun x => v x - (∑ i, v i) / Fintype.card G
  have hsr := ak_sred fun x => v x - (∑ i, v i) / Fintype.card G
  set N : ℝ := (Fintype.card G : ℝ)
  set V := ∑ i, v i
  set r := ∑ a, R a
  have hr : 0 ≤ r := sum_nonneg fun a _ => h0 a
  obtain ⟨c, hc⟩ : ∃ c, c = V / N := ⟨_, rfl⟩
  have hcN : N * c = V := by rw [hc]; field_simp
  have hc1 : 0.9996 ≤ c := by rw [hc, le_div_iff₀ hN]; exact hV1
  have hc2 : c ≤ 1.0001 := by rw [hc, div_le_iff₀ hN]; exact hV2
  rw [← hc] at hen hko hsr
  have hf0 : ∑ x, (v x - c) = 0 := by rw [sum_sub_distrib, hs, hcN, sub_self]
  have hF : ∑ x, (v x - c) ^ 2 ≤ 1.00401 * N := by
    have : ∑ x, (v x - c) ^ 2 ≤ ∑ x, ((2.004 - 2 * c) * v x + c ^ 2) := by
      refine sum_le_sum fun x _ => ?_
      nlinarith [mul_nonneg (hv0 x) (sub_nonneg.2 (hv2 x))]
    refine this.trans ?_
    rw [sum_add_distrib, ← mul_sum, hs]
    change (2.004 - 2 * c) * V + N * c ^ 2 ≤ _
    rw [← hcN]
    have h2 : (2.004 - 2 * c) * c + c ^ 2 ≤ 1.00401 := by nlinarith
    calc _ = N * ((2.004 - 2 * c) * c + c ^ 2) := by ring
      _ ≤ N * 1.00401 := mul_le_mul_of_nonneg_left h2 hN.le
      _ = _ := mul_comm _ _
  have hE := hen hN (fun x => abs_le.2 ⟨by linarith [hv0 x], by linarith [hv2 x]⟩) hF (fun w => by
    rw [sum_sub_distrib, hs, hcN]; exact hpv w)
  have hY := hko R h0 h1 hf0 hE
  have hd : ∀ d, ak v d = ak (fun x => v x - c) d + N * c ^ 2 := by
    intro d
    rw [← hsr c hf0 d]
    simp only [sub_add_cancel]
  rw [summa_kv]
  simp only [hd, add_mul, sum_add_distrib, ← mul_sum]
  have h3 : N * c ^ 2 * ∑ d, par R (d + d) ≤ N * 1.00021 * (0.5015 * N * r) := by
    refine mul_le_mul ?_ hpar (sum_nonneg fun d _ => (par_gran R h0 h1 _).1) (by positivity)
    exact mul_le_mul_of_nonneg_left (by nlinarith) hN.le
  have h4 : 0 ≤ N ^ 2 * r := by positivity
  linarith [hY, h3, h4]

/-- Конечная лемма: почти симметричное множество `R` занимает меньше 1/8 группы. -/
theorem avtokor_vosmaya (v R : G → ℝ) (hN : (0 : ℝ) < Fintype.card G) (hv0 : ∀ i, 0 ≤ v i)
    (hv2 : ∀ i, v i ≤ 2.004) (h0 : ∀ a, 0 ≤ R a) (h1 : ∀ a, R a ≤ 1)
    (hV1 : 0.9996 * (Fintype.card G : ℝ) ≤ ∑ i, v i)
    (hV2 : ∑ i, v i ≤ 1.0001 * Fintype.card G)
    (hpv : ∀ w, |∑ y, v (w + (y + y)) - ∑ i, v i| ≤ 0.0005 * Fintype.card G)
    (hpR : ∀ w, ∑ y, R (w + (y + y)) ≤ 0.5015 * Fintype.card G)
    (hsim : ∑ i, v i * (∑ a, R a - ∑ a, R a * R (i + i - a)) ≤ 0.0081 * (Fintype.card G : ℝ) ^ 2) :
    8 * ∑ a, R a ≤ Fintype.card G := by
  have hT := otrazheniya v R hN hv0 hv2 h0 h1 hV1 hV2 hpv hpR
  have h2 : ∑ i, v i * (∑ a, R a - ∑ a, R a * R (i + i - a))
      = (∑ i, v i) * ∑ a, R a - ∑ a, R a * ∑ i, v i * R (i + i - a) := by
    have h : ∑ i, v i * ∑ a, R a * R (i + i - a) = ∑ a, R a * ∑ i, v i * R (i + i - a) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
    rw [← h, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => mul_sub _ _ _
  have h3 := sum_mul_sq_le_sq_mul_sq univ R fun a => ∑ i, v i * R (i + i - a)
  have h4 : ∑ a, R a ^ 2 ≤ ∑ a, R a :=
    sum_le_sum fun a _ => by nlinarith [h0 a, h1 a]
  have hr : 0 ≤ ∑ a, R a := sum_nonneg fun a _ => h0 a
  rw [h2] at hsim
  set N : ℝ := (Fintype.card G : ℝ)
  set r := ∑ a, R a
  set V := ∑ i, v i
  set Y := ∑ a, R a * ∑ i, v i * R (i + i - a)
  have h5 : Y ≤ 0.92565 * (N * r) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine h3.trans ((mul_le_mul h4 hT (sum_nonneg fun d _ => sq_nonneg _) hr).trans ?_)
    have : 0 ≤ N ^ 2 * r ^ 2 := by positivity
    linarith [this]
  have h6 : 0.9996 * N * r ≤ V * r := mul_le_mul_of_nonneg_right hV1 hr
  have h7 : N * (0.07395 * r) ≤ N * (0.0081 * N) := by linear_combination h5 + h6 + hsim
  have h8 := le_of_mul_le_mul_left h7 hN
  linarith

end Granica.Porog
