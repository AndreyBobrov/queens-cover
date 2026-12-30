import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Конечная лемма для теоремы F (для `TeoremaF.lean`)

Нужна оценка суммы `∑ v i * F x * F (i - x)`, где `v` вес с равными суммами по чётностям, `F` индикатор.
В тексте это преобразование Фурье и оценка коэффициентов порядка не меньше 3.
Здесь его нет: то же самое (даже чуть лучше) даёт один неотрицательный квадрат
`(N φ(x) φ(y) - A(x-y) - λ f(x+y))²`, где `A` автокорреляция `φ`.
-/

namespace Granica.Porog.FurieKlassy

open Finset

section Gruppa

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Сдвиг не меняет сумму по группе. -/
private lemma sdvig_f (g : G → ℝ) (a : G) : ∑ x, g (x + a) = ∑ x, g x :=
  Equiv.sum_comp (Equiv.addRight a) g

private lemma otrazh_f (g : G → ℝ) (a : G) : ∑ x, g (a - x) = ∑ x, g x :=
  Equiv.sum_comp (Equiv.subLeft a) g

/-- Автокорреляция. -/
private def ak_f (f : G → ℝ) (d : G) : ℝ := ∑ u, f (u + d) * f u

/-- Свёртка с собой. -/
def sv_f (f : G → ℝ) (d : G) : ℝ := ∑ u, f u * f (d - u)

/-- Суммы квадратов автокорреляции и свёртки равны. -/
private lemma ak_sv_f (f : G → ℝ) : ∑ d, sv_f f d ^ 2 = ∑ d, ak_f f d ^ 2 := by
  have h1 : ∑ d, sv_f f d ^ 2 = ∑ x, ∑ y, ∑ d, f x * f (d - x) * (f y * f (d - y)) := by
    simp only [sv_f, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  have h2 : ∑ d, ak_f f d ^ 2 = ∑ x, ∑ y, ∑ d, f (x + d) * f x * (f (y + d) * f y) := by
    simp only [ak_f, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  rw [h1, h2]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← sdvig_f (fun d => f x * f (d - x) * (f y * f (d - y))) (x + y)]
  refine sum_congr rfl fun d _ => ?_
  rw [show d + (x + y) - x = y + d by abel, show d + (x + y) - y = x + d by abel]
  ring

/-- Двойная сумма по разности. -/
private lemma dv_razn_f (g h : G → ℝ) :
    ∑ x, ∑ y, g (x - y) * h (x + y) = ∑ z, g z * ∑ y, h (z + (y + y)) := by
  rw [sum_comm]
  have : ∀ y, ∑ x, g (x - y) * h (x + y) = ∑ z, g z * h (z + (y + y)) := by
    intro y
    rw [← sdvig_f (fun x => g (x - y) * h (x + y)) y]
    refine sum_congr rfl fun z _ => ?_
    rw [add_sub_cancel_right, add_assoc]
  simp only [this, mul_sum]
  exact sum_comm

private lemma kv_ak_f (f : G → ℝ) :
    ∑ x, ∑ y, f x * f y * ak_f f (x - y) = ∑ d, ak_f f d ^ 2 := by
  rw [sum_comm]
  have : ∀ y, ∑ x, f x * f y * ak_f f (x - y) = ∑ d, f (y + d) * f y * ak_f f d := by
    intro y
    rw [← sdvig_f (fun x => f x * f y * ak_f f (x - y)) y]
    refine sum_congr rfl fun z _ => ?_
    rw [add_sub_cancel_right, add_comm z y]
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_mul, sq]
  rfl

private lemma kv_sv_f (f g : G → ℝ) :
    ∑ x, ∑ y, f x * f y * g (x + y) = ∑ d, g d * sv_f f d := by
  have : ∀ x, ∑ y, f x * f y * g (x + y) = ∑ d, f x * f (d - x) * g d := by
    intro x
    rw [← sdvig_f (fun d => f x * f (d - x) * g d) x]
    refine sum_congr rfl fun z _ => ?_
    rw [add_sub_cancel_right, add_comm z x]
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_mul, mul_comm]
  rfl

private lemma dv_post_f (g : G → ℝ) :
    ∑ x : G, ∑ y, g (x - y) = Fintype.card G * ∑ z, g z ∧
    ∑ x : G, ∑ y, g (x + y) = Fintype.card G * ∑ z, g z := by
  constructor
  · simp only [otrazh_f, sum_const, card_univ, nsmul_eq_mul]
  · have : ∀ x, ∑ y, g (x + y) = ∑ z, g z := fun x => by
      rw [← sdvig_f g x]; exact sum_congr rfl fun y _ => by rw [add_comm]
    simp only [this, sum_const, card_univ, nsmul_eq_mul]

/-- Главное неравенство: раскрытый квадрат с множителем `l`. -/
private lemma glavnoe_f (φ f : G → ℝ) (l : ℝ) :
    4 * Fintype.card G * l * ∑ d, f d * sv_f φ d
      ≤ (Fintype.card G : ℝ) ^ 2 * (∑ x, φ x ^ 2) ^ 2 + 2 * l ^ 2 * Fintype.card G * ∑ x, f x ^ 2
        + 2 * l * ∑ z, ak_f φ z * ∑ y, f (z + (y + y)) := by
  set N : ℝ := (Fintype.card G : ℝ)
  have h0 : 0 ≤ ∑ x, ∑ y, (N * (φ x * φ y) - ak_f φ (x - y) - l * f (x + y)) ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _
  have h1 : ∑ x, ∑ y, (N * (φ x * φ y) - ak_f φ (x - y) - l * f (x + y)) ^ 2
      = N ^ 2 * ∑ x, ∑ y, φ x ^ 2 * φ y ^ 2 + ∑ x, ∑ y, ak_f φ (x - y) ^ 2
        + l ^ 2 * ∑ x, ∑ y, f (x + y) ^ 2 - 2 * N * ∑ x, ∑ y, φ x * φ y * ak_f φ (x - y)
        - 2 * N * l * ∑ x, ∑ y, φ x * φ y * f (x + y)
        + 2 * l * ∑ x, ∑ y, ak_f φ (x - y) * f (x + y) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [h1, kv_ak_f, kv_sv_f, (dv_post_f fun d => ak_f φ d ^ 2).1, (dv_post_f fun d => f d ^ 2).2,
    dv_razn_f, ← sum_mul_sum] at h0
  have h2 : 0 ≤ ∑ d, (sv_f φ d - l * f d) ^ 2 := sum_nonneg fun d _ => sq_nonneg _
  have h3 : ∑ d, (sv_f φ d - l * f d) ^ 2
      = ∑ d, ak_f φ d ^ 2 - 2 * l * ∑ d, f d * sv_f φ d + l ^ 2 * ∑ d, f d ^ 2 := by
    rw [← ak_sv_f]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h3] at h2
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card G)) h2
  change 0 ≤ N * _ at h4
  linear_combination h0 + h4

/-- Смешанное слагаемое мало, если суммы `f` по классам чётности малы. -/
private lemma smesh_f (φ f : G → ℝ) (t : ℝ) (ht : ∀ w, |∑ y, f (w + (y + y))| ≤ t) :
    ∑ z, ak_f φ z * ∑ y, f (z + (y + y)) ≤ t * (Fintype.card G * ∑ x, φ x ^ 2) := by
  have h1 : ∑ z, |ak_f φ z| ≤ Fintype.card G * ∑ x, φ x ^ 2 := by
    have h2 : ∀ z, |ak_f φ z| ≤ ∑ x, φ x ^ 2 := by
      intro z
      have h3 : ∑ u, (φ (u + z) ^ 2 + φ u ^ 2) / 2 = ∑ x, φ x ^ 2 := by
        rw [← sum_div, sum_add_distrib, sdvig_f fun x => φ x ^ 2]; ring
      rw [← h3]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => abs_le.2 ⟨?_, ?_⟩)
      · nlinarith [sq_nonneg (φ (u + z) + φ u)]
      · nlinarith [sq_nonneg (φ (u + z) - φ u)]
    refine (sum_le_sum fun z _ => h2 z).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  by_cases hG : Nonempty G
  · have ht0 : 0 ≤ t := (abs_nonneg _).trans (ht hG.some)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 ht0)
    rw [mul_sum]
    refine sum_le_sum fun z _ => (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (ht z) (abs_nonneg _)
  · have : IsEmpty G := not_nonempty_iff.1 hG
    simp

/-- Свёртка множества с собой в среднем с весом `v`: грубая и точная оценки.
`p` доля множества, `c` среднее веса. -/
lemma komponenta (v F : G → ℝ) (u c p : ℝ) (hN : (0 : ℝ) < Fintype.card G)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 0.0214) (hv0 : ∀ i, 0 ≤ v i)
    (hv2 : ∀ i, v i ≤ 2 + u) (h0 : ∀ a, 0 ≤ F a) (h1 : ∀ a, F a ≤ 1)
    (hc : ∑ i, v i = Fintype.card G * c) (hc2 : c ≤ 1.0001)
    (hp : ∑ i, F i = Fintype.card G * p)
    (hpv : ∀ w, |∑ y, v (w + (y + y)) - ∑ i, v i| ≤ 0.00044 * Fintype.card G) :
    ∑ i, v i * sv_f F i ≤ (Fintype.card G : ℝ) ^ 2 * ((2 + u) * p ^ 2) ∧
    (0 < p → p < 1 → ∑ i, v i * sv_f F i
      ≤ (Fintype.card G : ℝ) ^ 2 * (c * p ^ 2 + 0.71492 * (p * (1 - p)))) := by
  have hs : ∀ c : ℝ, ∑ _x : G, c = Fintype.card G * c := fun c => by
    rw [sum_const, card_univ, nsmul_eq_mul]
  have hsv : ∀ g : G → ℝ, ∑ d, sv_f g d = (∑ x, g x) ^ 2 := by
    intro g
    simp only [sv_f]
    rw [sum_comm, sq, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.subRight x) g
  constructor
  · have h2 : ∑ i, v i * sv_f F i ≤ ∑ i, (2 + u) * sv_f F i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hv2 i)
        (sum_nonneg fun _ _ => mul_nonneg (h0 _) (h0 _))
    rw [← mul_sum, hsv, hp] at h2
    linarith
  intro p0 p1
  have hq : 0 < p * (1 - p) := mul_pos p0 (sub_pos.2 p1)
  obtain ⟨φ, hφ⟩ : ∃ φ : G → ℝ, φ = fun x => F x - p := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : G → ℝ, f = fun x => v x - c := ⟨_, rfl⟩
  have hφ0 : ∑ x, φ x = 0 := by rw [hφ, sum_sub_distrib, hs, hp, sub_self]
  have hf0 : ∑ x, f x = 0 := by rw [hf, sum_sub_distrib, hs, hc, sub_self]
  have hgl := glavnoe_f φ f (Fintype.card G * (0.7 * (p * (1 - p))))
  have hsm := smesh_f φ f (0.00044 * Fintype.card G) fun w => by
    have := hpv w
    rw [hc] at this
    rwa [hf, sum_sub_distrib, hs]
  -- переход к среднему
  have hF : ∀ d, sv_f F d = sv_f φ d + Fintype.card G * p ^ 2 := by
    intro d
    have h2 : ∑ x, φ (d - x) = 0 := by rw [otrazh_f, hφ0]
    have h3 : sv_f F d = sv_f φ d + p * ∑ x, φ (d - x) + p * ∑ x, φ x + ∑ _x : G, p ^ 2 := by
      simp only [sv_f, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rw [hφ]; ring
    rw [h3, h2, hφ0, hs]; ring
  have hsum : ∑ i, v i * sv_f F i
      = ∑ i, f i * sv_f φ i + (Fintype.card G : ℝ) ^ 2 * (c * p ^ 2) := by
    have h2 : ∑ i, v i * sv_f F i = ∑ i, f i * sv_f φ i + c * ∑ i, sv_f φ i
        + Fintype.card G * p ^ 2 * ∑ i, v i := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rw [hF, hf]; ring
    rw [h2, hsv, hφ0, hc]; ring
  set N : ℝ := (Fintype.card G : ℝ)
  -- суммы квадратов
  have hS : ∑ x, φ x ^ 2 ≤ N * (p * (1 - p)) := by
    have h2 : ∑ x, φ x ^ 2 ≤ ∑ x, ((1 - 2 * p) * F x + p ^ 2) := by
      refine sum_le_sum fun x _ => ?_
      rw [hφ]
      nlinarith [mul_nonneg (h0 x) (sub_nonneg.2 (h1 x))]
    rw [sum_add_distrib, ← mul_sum, hp, hs] at h2
    linarith
  have hS0 : 0 ≤ ∑ x, φ x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have hE : ∑ x, f x ^ 2 ≤ N * (1.0001 * (1 + u)) := by
    have h2 : ∑ x, f x ^ 2 ≤ ∑ x, ((2 + u - 2 * c) * v x + c ^ 2) := by
      refine sum_le_sum fun x _ => ?_
      rw [hf]
      nlinarith [mul_nonneg (hv0 x) (sub_nonneg.2 (hv2 x))]
    rw [sum_add_distrib, ← mul_sum, hc, hs] at h2
    have h3 : (2 + u - 2 * c) * c + c ^ 2 ≤ 1.0001 * (1 + u) := by
      nlinarith [mul_nonneg hu0 (sub_nonneg.2 hc2), sq_nonneg (c - 1)]
    calc _ ≤ _ := h2
      _ = N * ((2 + u - 2 * c) * c + c ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hN.le
  rw [hsum]
  obtain ⟨q, hq'⟩ : ∃ q, q = p * (1 - p) := ⟨_, rfl⟩
  rw [← hq'] at hq hgl hS ⊢
  set s := ∑ i, f i * sv_f φ i
  set S := ∑ x, φ x ^ 2
  set W := ∑ x, f x ^ 2
  have k1 : N ^ 2 * S ^ 2 ≤ N ^ 2 * (N * q) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hS 2) (by positivity)
  have k2 : 2 * (N * (0.7 * q)) ^ 2 * N * W ≤ 2 * (N * (0.7 * q)) ^ 2 * N * (N * 1.02151) := by
    refine mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left ?_ hN.le)) (by positivity)
    linarith
  have k3 := mul_le_mul_of_nonneg_left (hsm.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hS hN.le) (by positivity)))
    (show 0 ≤ 2 * (N * (0.7 * q)) by positivity)
  have k4 : (2.8 * N ^ 2 * q) * s ≤ (2.8 * N ^ 2 * q) * (N ^ 2 * (0.71492 * q)) := by
    have k5 : 0 ≤ N ^ 4 * q ^ 2 := by positivity
    linarith
  have k6 := le_of_mul_le_mul_left k4 (by positivity)
  linarith

end Gruppa

/-! ## Остатки по модулю `m` -/

section Ostatki

variable {m : ℕ} [NeZero m]

/-- Сумма по остаткам: чётные сдвиги нуля и единицы вместе проходят всё дважды. -/
lemma po_chetnosti (g : ZMod m → ℝ) :
    ∑ y, g (0 + (y + y)) + ∑ y, g (1 + (y + y)) = 2 * ∑ x, g x := by
  have h1 : ∀ f : ZMod m → ℝ, ∑ x, f x = ∑ j ∈ range m, f (j : ZMod m) := by
    intro f
    refine sum_nbij' (fun x => x.val) (fun j => (j : ZMod m)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact mem_range.2 (ZMod.val_lt x)
    · intro j _; exact mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro j hj; exact ZMod.val_cast_of_lt (mem_range.1 hj)
    · intro x _; rw [ZMod.natCast_zmod_val]
  have h2 : ∀ l : ℕ, ∑ j ∈ range l, g (0 + ((j : ZMod m) + j)) + ∑ j ∈ range l, g (1 + ((j : ZMod m) + j))
      = ∑ j ∈ range (2 * l), g (j : ZMod m) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ, sum_range_succ, show 2 * (l + 1) = 2 * l + 1 + 1 by ring, sum_range_succ,
        sum_range_succ, ← ih]
      rw [show (((2 * l : ℕ) : ZMod m)) = 0 + ((l : ZMod m) + l) by push_cast; ring,
        show (((2 * l + 1 : ℕ) : ZMod m)) = 1 + ((l : ZMod m) + l) by push_cast; ring]
      ring
  rw [h1, h1, h2, two_mul, sum_range_add, h1]
  have h3 : ∀ j, g (((m + j : ℕ)) : ZMod m) = g (j : ZMod m) := fun j => by simp
  simp only [h3]
  ring

/-- Числовой конец: доля в одном классе чётности не больше 1/8. -/
private lemma konets (u c p r X Y : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 0.0214)
    (hc1 : 0.9996 ≤ c) (hp : p ≤ 0.5058)
    (hr0 : 0 ≤ r) (hr : r ≤ 0.5058) (hX1 : X ≤ (2 + u) * p ^ 2)
    (hX2 : 0 < p → p < 1 → X ≤ c * p ^ 2 + 0.71492 * (p * (1 - p)))
    (hY : Y ≤ (2 + u) * r ^ 2)
    (hsim : c * (p + r) - (X + Y) ≤ 0.0001334 + 4 * u - 2 * u * (p + r)) : p ≤ 1 / 8 := by
  by_contra hcon
  have hp8 : 1 / 8 < p := not_le.1 hcon
  have hX2 := hX2 (by linarith) (by linarith)
  -- вторая доля почти не помогает
  have hR : -0.0061 + 0.285 * u ≤ (c + 2 * u) * r - (2 + u) * r ^ 2 := by
    have h1 : (2 + u) * r ^ 2 ≤ (2 + u) * (0.5058 * r) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h2 : 0.9996 * r ≤ c * r := mul_le_mul_of_nonneg_right hc1 hr0
    have h3 := mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hu1)
    have h4 := mul_nonneg hr0 hu0
    linarith
  have h5 : 0.9996 * p ≤ c * p := mul_le_mul_of_nonneg_right hc1 (by linarith)
  have h6 := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ p * (1 - p) by nlinarith)
  rcases le_total p 0.412 with h | h
  · have h7 := mul_nonneg (sub_nonneg.2 hp8.le) (sub_nonneg.2 h)
    have h8 : 0 ≤ (0.0214 - u) * (4 - 0.285 - 2 * p + p ^ 2) :=
      mul_nonneg (sub_nonneg.2 hu1) (by nlinarith)
    linarith
  · have h7 := mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 h)
    have h8 : 0 ≤ (0.0214 - u) * (4 - 0.285 - 2 * p) :=
      mul_nonneg (sub_nonneg.2 hu1) (by linarith)
    have h9 : 0 ≤ (c - 0.9996) * (p * (1 - p)) :=
      mul_nonneg (sub_nonneg.2 hc1) (by nlinarith)
    linarith

/-- Конечная лемма: почти симметричное множество `R` занимает не больше 1/8 остатков.
`u` это 2m/n; проходит до `u = 0,0214`, то есть до m = 0,0107·n. -/
theorem svyortka_vosmaya (v R : ZMod m → ℝ) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 0.0214)
    (hv0 : ∀ i, 0 ≤ v i) (hv2 : ∀ i, v i ≤ 2 + u) (h0 : ∀ a, 0 ≤ R a) (h1 : ∀ a, R a ≤ 1)
    (hV1 : 0.9996 * (m : ℝ) ≤ ∑ i, v i) (hV2 : ∑ i, v i ≤ 1.0001 * m)
    (hpv : ∀ w, |∑ y, v (w + (y + y)) - ∑ i, v i| ≤ 0.00044 * m)
    (hpR : ∀ w, ∑ y, R (w + (y + y)) ≤ 0.5058 * m)
    (hsim : ∑ i, v i * (∑ a, R a - ∑ a, R a * R (i + i - a))
      ≤ (0.0000667 + 2 * u) * (m : ℝ) ^ 2 - 2 * u * m * ∑ a, R a) :
    8 * ∑ a, R a ≤ m := by
  have hN : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hcard : (Fintype.card (ZMod m) : ℝ) = m := by rw [ZMod.card]
  obtain ⟨F, hF⟩ : ∃ F : ZMod m → ZMod m → ℝ, F = fun w y => R (w + (y + y)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (∑ i, v i) / m := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ZMod m → ℝ, p = fun w => (∑ y, F w y) / m := ⟨_, rfl⟩
  have hcN : ∑ i, v i = m * c := by rw [hc]; field_simp
  have hpN : ∀ w, ∑ y, F w y = m * p w := fun w => by rw [hp]; field_simp
  have hc1 : 0.9996 ≤ c := by rw [hc, le_div_iff₀ hN]; exact hV1
  have hc2 : c ≤ 1.0001 := by rw [hc, div_le_iff₀ hN]; exact hV2
  have hp0 : ∀ w, 0 ≤ p w := fun w => by
    rw [hp]; exact div_nonneg (sum_nonneg fun y _ => by rw [hF]; exact h0 _) hN.le
  have hp1 : ∀ w, p w ≤ 0.5058 := fun w => by
    rw [hp, div_le_iff₀ hN]; have := hpR w; rwa [hF]
  -- оценки для каждого класса чётности, вес сдвинут на `t`
  have hko : ∀ w t : ZMod m, ∑ i, v (i + t) * sv_f (F w) i ≤ (m : ℝ) ^ 2 * ((2 + u) * p w ^ 2) ∧
      (0 < p w → p w < 1 → ∑ i, v (i + t) * sv_f (F w) i
        ≤ (m : ℝ) ^ 2 * (c * p w ^ 2 + 0.71492 * (p w * (1 - p w)))) := by
    intro w t
    have h2 : ∑ i, v (i + t) = ∑ i, v i := Equiv.sum_comp (Equiv.addRight t) v
    have := komponenta (fun i => v (i + t)) (F w) u c (p w) (by rw [hcard]; exact hN) hu0 hu1
      (fun i => hv0 _) (fun i => hv2 _) (fun a => by rw [hF]; exact h0 _)
      (fun a => by rw [hF]; exact h1 _) (by rw [hcard, h2, hcN]) hc2 (by rw [hcard, hpN])
      (fun z => by
        rw [hcard, h2]
        have h3 := hpv (z + t)
        simpa only [add_right_comm] using h3)
    rwa [hcard] at this
  -- разбиение по чётности
  have hr : m * (p 0 + p 1) = 2 * ∑ a, R a := by
    rw [mul_add, ← hpN, ← hpN, hF]; exact po_chetnosti R
  have hg : ∀ i, 2 * ∑ a, R a * R (i + i - a) = sv_f (F 0) i + sv_f (F 1) (i - 1) := by
    intro i
    rw [← po_chetnosti, sv_f, sv_f, hF]
    congr 1
    · refine sum_congr rfl fun y _ => ?_
      rw [show i + i - (0 + (y + y)) = 0 + (i - y + (i - y)) by abel]
    · refine sum_congr rfl fun y _ => ?_
      rw [show i + i - (1 + (y + y)) = 1 + (i - 1 - y + (i - 1 - y)) by ring]
  have hsum : 2 * ∑ i, v i * (∑ a, R a - ∑ a, R a * R (i + i - a))
      = m * c * (m * (p 0 + p 1)) - (∑ i, v (i + 0) * sv_f (F 0) i
        + ∑ i, v (i + 1) * sv_f (F 1) i) := by
    have h2 : ∑ i, v (i + 1) * sv_f (F 1) i = ∑ i, v i * sv_f (F 1) (i - 1) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun i => v i * sv_f (F 1) (i - 1)]
      exact sum_congr rfl fun i _ => by simp
    rw [h2, hr, ← hcN, ← sum_add_distrib, sum_mul, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [add_zero, ← mul_add, ← hg]
    ring
  obtain ⟨hX1, hX2⟩ := hko 0 0
  obtain ⟨hY1, hY2⟩ := hko 1 1
  set X := ∑ i, v (i + 0) * sv_f (F 0) i
  set Y := ∑ i, v (i + 1) * sv_f (F 1) i
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  obtain ⟨X', hX'⟩ : ∃ X', X = (m : ℝ) ^ 2 * X' := ⟨X / (m : ℝ) ^ 2, by field_simp⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y = (m : ℝ) ^ 2 * Y' := ⟨Y / (m : ℝ) ^ 2, by field_simp⟩
  rw [hX'] at hX1 hX2
  rw [hY'] at hY1 hY2
  have hs : c * (p 0 + p 1) - (X' + Y') ≤ 0.0001334 + 4 * u - 2 * u * (p 0 + p 1) := by
    refine le_of_mul_le_mul_left ?_ hm2
    rw [hX', hY'] at hsum
    have h2 : 2 * u * m * (2 * ∑ a, R a) = 2 * u * m * (m * (p 0 + p 1)) := by rw [hr]
    linarith
  have hX1 := le_of_mul_le_mul_left hX1 hm2
  have hY1 := le_of_mul_le_mul_left hY1 hm2
  have k0 := konets u c (p 0) (p 1) X' Y' hu0 hu1 hc1 (hp1 0) (hp0 1) (hp1 1) hX1
    (fun a b => le_of_mul_le_mul_left (hX2 a b) hm2) hY1 hs
  have k1 := konets u c (p 1) (p 0) Y' X' hu0 hu1 hc1 (hp1 1) (hp0 0) (hp1 0) hY1
    (fun a b => le_of_mul_le_mul_left (hY2 a b) hm2) hX1 (by linarith)
  have := mul_le_mul_of_nonneg_left (add_le_add k0 k1) hN.le
  rw [hr] at this
  linarith

end Ostatki

end Granica.Porog.FurieKlassy
