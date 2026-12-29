import Granica.Vid11Chet
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Вид 11, случай 3: α и β чётны, на столбце α и строке β разные ферзи

Тогда |α| = |β| = 2k, а k удовлетворяет уравнению 6A² + k(k+2) = 3(2k+1)A,
то есть n = 5, 13, 41, 145, 533, 1981, 7385, ...
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α β : ℤ}


/-- Сколько чётных среди обязательных линий. -/
theorem chislo_chet {a b : ℕ} {X Y : Finset ℤ} (hX : X ⊆ chet a) (hY : Y ⊆ nech b) :
    ∑ z ∈ obyazBez a X b Y, (if z % 2 = 0 then (1 : ℤ) else 0) + X.card = (2 * a - 1 : ℕ) := by
  have h1 : ∀ s ⊆ chet a, ∑ z ∈ s, (if z % 2 = 0 then (1 : ℤ) else 0) = s.card := fun s hs => by
    rw [sum_congr rfl (fun z hz => ite_eq_left (mem_chet.mp (hs hz)).1)]; simp
  have h2 : ∀ s ⊆ nech b, ∑ z ∈ s, (if z % 2 = 0 then (1 : ℤ) else 0) = 0 := fun s hs =>
    sum_eq_zero fun z hz => ite_eq_right (by have := (mem_nech.mp (hs hz)).1; omega)
  rw [sum_obyazBez hX hY, obyaz, sum_disjUnion, h1 _ (Subset.refl _), h1 X hX, h2 _ (Subset.refl _),
    h2 Y hY, card_chet]
  ring

/-- Закон параллелограмма для разных ферзей даёт квадратное уравнение. -/
theorem uravnenie {k A N PD PS O1 O2 : ℤ}
    (hN : 3 * N = 2 * k * (4 * k ^ 2 - 1))
    (hT : 2 * (PD + PS) = 2 * N - 2 * (2 * k - 1) ^ 2)
    (h1 : PD = O1 - 2 * (2 * A) ^ 2 - 2 * (2 * k + 1 - 2 * A) ^ 2)
    (h2 : PS = O2 - (2 * k - 2 * A) ^ 2 - (2 * A - 1) ^ 2)
    (q1 : 3 * O1 = 4 * (A + 1 - 1) * (A + 1) * (2 * (A + 1) - 1)
      + 2 * (k + 1 - A) * (4 * (k + 1 - A) ^ 2 - 1))
    (q2 : 3 * O2 = 4 * (k + 1 - A - 1) * (k + 1 - A) * (2 * (k + 1 - A) - 1)
      + 2 * A * (4 * A ^ 2 - 1)) :
    6 * A ^ 2 + k * (k + 2) = 3 * (2 * k + 1) * A := by
  have h : 4 * (2 * k - 1) * (6 * A ^ 2 + k * (k + 2) - 3 * (2 * k + 1) * A) = 0 := by
    have hT' : PD + PS = N - (2 * k - 1) ^ 2 := by linarith
    linear_combination 3 * hT' - 3 * h1 - 3 * h2 - q1 - q2 + hN
  rcases mul_eq_zero.mp h with h3 | h3 <;> omega

/-- Счёт для двух особых классов при разных ферзях. -/
theorem chisla_vroz {a a' b b' h0 h1 x x' y y' e g o o' M : ℕ}
    (cD : o + x + y = 2 * a - 1 + 2 * b) (cS : o' + x' + y' = 2 * a' - 1 + 2 * b')
    (nE : o + e = M) (nG : o' + g = M) (hM : M + 1 = 2 * k) (ha : 1 ≤ a) (ha' : 1 ≤ a')
    (e2 : a + a' = k + 1 + h0 + 1) (f2 : b + b' = k + h1 + 1)
    (c1 : x ≤ 2) (c2 : x' ≤ 2) (d1 : y ≤ 2) (d2 : y' ≤ 2)
    (hp : (h0 = 0 ∧ x = 2 ∧ x' = 2) ∨ (h1 = 0 ∧ y = 2 ∧ y' = 2) → (h0 + h1) % 2 = 1) :
    (x = 2 ∧ x' = 2 ∧ y = 2 ∧ y' = 2 ∧ e = 0 ∧ g = 0 ∧ (h0 = 0 ∨ h1 = 0)) ∨
    (e = 0 ∧ g = 0 ∧ h0 = 0 ∧ h1 = 0 ∧ x + x' = 3 ∧ y + y' = 3) := by
  by_cases h : (h0 = 0 ∧ x = 2 ∧ x' = 2) ∨ (h1 = 0 ∧ y = 2 ∧ y' = 2)
  · have := hp h
    clear hp; left; omega
  · clear hp; right; omega

/-- Главный случай: у обоих классов по две пропущенные разности ±D и по одной сумме.
Здесь α = β; D0, S0 чётные, D1, S1 нечётные, x это нечётная координата обоих ферзей. -/
theorem glavnyj {a a' b b' : ℕ} {D0 S0 D1 S1 x N PD PS O1 O2 : ℤ}
    (p0 : S0 % 2 = 0) (p1 : S1 % 2 = 1) (hA : |α| ≤ 2 * (k : ℤ)) (ha : α % 2 = 0)
    (e1 : |D0| + |S0| = 2 * (k : ℤ)) (e3 : 2 * (a : ℤ) + |S0| = 2 * k + 2)
    (e4 : 2 * (a' : ℤ) + |D0| = 2 * k + 2) (e5 : S0 - D0 = α ∨ S0 + D0 = α)
    (f1 : |D1| + |S1| = 2 * (k : ℤ)) (f3 : 2 * (b : ℤ) + |S1| = 2 * k + 1)
    (f4 : 2 * (b' : ℤ) + |D1| = 2 * k + 1) (f5 : S1 - D1 = α ∨ S1 + D1 = α)
    (hab : a = b' + 1) (hx : x = S0 + S1)
    (hN : 3 * N = 2 * (k : ℤ) * (4 * (k : ℤ) ^ 2 - 1)) (hT : 2 * (PD + PS) = 2 * N - 2 * x ^ 2)
    (h1 : PD = O1 - 2 * D0 ^ 2 - 2 * D1 ^ 2) (h2 : PS = O2 - S0 ^ 2 - S1 ^ 2)
    (q1 : 3 * O1 = 4 * ((a : ℤ) - 1) * a * (2 * a - 1) + 2 * (b : ℤ) * (4 * (b : ℤ) ^ 2 - 1))
    (q2 : 3 * O2 = 4 * ((a' : ℤ) - 1) * a' * (2 * a' - 1) + 2 * (b' : ℤ) * (4 * (b' : ℤ) ^ 2 - 1)) :
    |α| = 2 * (k : ℤ) ∧
      ∃ A : ℕ, 1 ≤ A ∧ A ≤ k ∧ 6 * (A : ℤ) ^ 2 + k * (k + 2) = 3 * (2 * k + 1) * A := by
  have hα : |α| = 2 * (k : ℤ) := by
    clear hN hT h1 h2 q1 q2
    simp only [Int.abs_eq_natAbs] at *; omega
  have g1 : |D0| = 2 * b' := by omega
  have g2 : |S0| = 2 * k - 2 * b' := by omega
  have g3 : |D1| = 2 * k + 1 - 2 * b' := by omega
  have g4 : |S1| = 2 * b' - 1 := by omega
  have g5 : |x| = 2 * k - 1 := by
    clear hN hT h1 h2 q1 q2
    rw [hx]; simp only [Int.abs_eq_natAbs] at *; omega
  have w1 := abs_nonneg S1
  have w2 := abs_nonneg S0
  refine ⟨hα, b', by omega, by omega, ?_⟩
  have r1 : (a : ℤ) = b' + 1 := by omega
  have r2 : (a' : ℤ) = k + 1 - b' := by omega
  have r3 : (b : ℤ) = k + 1 - b' := by omega
  rw [← sq_abs D0, ← sq_abs D1, g1, g3] at h1
  rw [← sq_abs S0, ← sq_abs S1, g2, g4] at h2
  rw [← sq_abs x, g5] at hT
  rw [r1, r3] at q1
  rw [r2] at q2
  exact uravnenie hN hT h1 h2 q1 q2

/-- То же, пропуски записаны парами. -/
theorem glavnyj_para {a a' b b' : ℕ} {D0 S0 D1 S1 x y N PD PS O1 O2 : ℤ}
    (p0 : S0 % 2 = 0) (p1 : S1 % 2 = 1) (hA : |α| ≤ 2 * (k : ℤ)) (ha : α % 2 = 0)
    (e1 : |D0| + |S0| + 2 * (0 : ℕ) = 2 * (k : ℤ)) (e3 : 2 * (a : ℤ) + |S0| = 2 * k + 2 - 0)
    (e4 : 2 * (a' : ℤ) + |D0| = 2 * k + 2 - 0) (e5 : S0 - D0 = α ∨ S0 + D0 = α)
    (f1 : |D1| + |S1| + 2 * (0 : ℕ) = 2 * (k : ℤ)) (f3 : 2 * (b : ℤ) + |S1| = 2 * k + 2 - 1)
    (f4 : 2 * (b' : ℤ) + |D1| = 2 * k + 2 - 1) (f5 : S1 - D1 = α ∨ S1 + D1 = α)
    (hab : a = b' + 1) (hx : x = S0 + S1) (hy : y ^ 2 = x ^ 2)
    (hN : 3 * N = 2 * (k : ℤ) * (4 * (k : ℤ) ^ 2 - 1))
    (hT : 2 * (PD + PS) = 2 * N - x ^ 2 - y ^ 2)
    (h1 : PD = O1 - ((S0 - α) ^ 2 + (α - S0) ^ 2) - ((S1 - α) ^ 2 + (α - S1) ^ 2))
    (h2 : PS = O2 - S0 ^ 2 - S1 ^ 2)
    (q1 : 3 * O1 = 4 * ((a : ℤ) - 1) * a * (2 * a - 1) + 2 * (b : ℤ) * (4 * (b : ℤ) ^ 2 - 1))
    (q2 : 3 * O2 = 4 * ((a' : ℤ) - 1) * a' * (2 * a' - 1) + 2 * (b' : ℤ) * (4 * (b' : ℤ) ^ 2 - 1)) :
    |α| = 2 * (k : ℤ) ∧
      ∃ A : ℕ, 1 ≤ A ∧ A ≤ k ∧ 6 * (A : ℤ) ^ 2 + k * (k + 2) = 3 * (2 * k + 1) * A := by
  have k1 : (S0 - α) ^ 2 + (α - S0) ^ 2 = 2 * D0 ^ 2 := by
    rcases e5 with e | e <;> rw [← e] <;> ring
  have k2 : (S1 - α) ^ 2 + (α - S1) ^ 2 = 2 * D1 ^ 2 := by
    rcases f5 with e | e <;> rw [← e] <;> ring
  rw [k1, k2] at h1
  rw [hy] at hT
  exact glavnyj p0 p1 hA ha (by omega) (by omega) (by omega) e5 (by omega) (by omega) (by omega) f5
    hab hx hN (by rw [hT]; ring) h1 h2 q1 q2

/-- Чётных разностей столько же, сколько нечётных сумм. -/
theorem porovnu {a a' b' o' M : ℕ} {u v : ℤ} (cS : o' + 1 + 1 = 2 * a' - 1 + 2 * b')
    (nG : o' + 0 = M) (T4 : u + v = (M : ℤ)) (t5 : u + 2 = (2 * a - 1 : ℕ))
    (t6 : v + 1 = (2 * a' - 1 : ℕ)) (ha : 1 ≤ a) : a = b' + 1 := by
  omega

theorem sum_para {x y : ℤ} (hne : x ≠ y) (g : ℤ → ℤ) : ∑ z ∈ ({x, y} : Finset ℤ), g z = g x + g y :=
  sum_pair hne

set_option maxHeartbeats 1000000 in
/-- На столбце α и строке β разные ферзи: только угол доски и редкие n. -/
theorem Vid11.chetnye_vroz (hk : 1 ≤ k) (h : Vid11 k Q α β) (ha : α % 2 = 0) (hb : β % 2 = 0)
    (hq0 : (α, β) ∉ Q) :
    |α| = 2 * (k : ℤ) ∧ |β| = 2 * (k : ℤ) ∧
      ∃ A : ℕ, 1 ≤ A ∧ A ≤ k ∧ 6 * (A : ℤ) ^ 2 + k * (k + 2) = 3 * (2 * k + 1) * A := by
  obtain ⟨qa, hqa, eA, hunA⟩ := h.ferzA ha
  obtain ⟨qb, hqb, eB, hunB⟩ := h.ferzB hb
  have hne : qb ≠ qa := by
    rintro rfl; exact hq0 (by rw [← eA, ← eB]; exact hqa)
  have hy1 : qa.2 % 2 = 1 := by
    rcases h.y hqa with e | e
    · exact e
    · exact absurd (hunB qa hqa (by omega)).symm hne
  have hx2 : qb.1 % 2 = 1 := by
    rcases h.x hqb with e | e
    · exact e
    · exact absurd (hunA qb hqb (by omega)) hne
  have hQ : chetDiag Q = (Q.erase qa).erase qb := by
    ext q
    rw [mem_chetDiag, mem_erase, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => by rw [e] at h2; omega, fun e => by rw [e] at h2; omega, h1⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h3, ?_⟩
      rcases h.x h3 with e | e
      · rcases h.y h3 with f | f
        · omega
        · exact absurd (hunB q h3 (by omega)) h1
      · exact absurd (hunA q h3 (by omega)) h2
  have hqb' : qb ∈ Q.erase qa := mem_erase.mpr ⟨hne, hqb⟩
  have hsum : ∀ f : Kletka → ℤ, ∑ q ∈ chetDiag Q, f q = ∑ q ∈ Q, f q - f qa - f qb := fun f => by
    rw [hQ, ← add_sum_erase Q f hqa, ← add_sum_erase _ f hqb']; ring
  have hcard : (chetDiag Q).card + 1 = 2 * k := by
    rw [hQ, card_erase_of_mem hqb', card_erase_of_mem hqa, h.rasst.chislo]; omega
  -- суммы по ферзям на чётных диагоналях
  obtain ⟨T1, T2, T3⟩ : 2 * ∑ q ∈ chetDiag Q, polD q = qb.1 - qa.2 ∧
      2 * ∑ q ∈ chetDiag Q, polS q = -qb.1 - qa.2 ∧
      2 * (∑ q ∈ chetDiag Q, polD q ^ 2 + ∑ q ∈ chetDiag Q, polS q ^ 2)
        = 2 * ∑ z ∈ nech k, z ^ 2 - qb.1 ^ 2 - qa.2 ^ 2 := by
    obtain ⟨s1, s2, s3⟩ := summy_chetDiag Q
    have X1 := h.sumX (fun z => z)
    have Y1 := h.sumY (fun z => z)
    have X2 := h.sumX (fun z => z ^ 2)
    have Y2 := h.sumY (fun z => z ^ 2)
    have u1 := hsum (fun q => q.1)
    have u2 := hsum (fun q => q.2)
    have u3 := hsum (fun q => q.1 ^ 2)
    have u4 := hsum (fun q => q.2 ^ 2)
    rw [sum_nech] at X1 Y1
    simp only [eA] at u1 u3
    simp only [eB] at u2 u4
    exact ⟨by linarith, by linarith, by linarith⟩
  -- чётных D столько же, сколько нечётных S
  have T4 : ∑ q ∈ chetDiag Q, (if polD q % 2 = 0 then (1 : ℤ) else 0)
      + ∑ q ∈ chetDiag Q, (if polS q % 2 = 0 then (1 : ℤ) else 0) = (chetDiag Q).card := by
    rw [← sum_add_distrib, card_eq_sum_ones]; push_cast
    refine sum_congr rfl fun q hq => ?_
    have e1 := dva_polD hq
    have e2 := dva_polS hq
    have hq2 := hq
    rw [hQ, mem_erase, mem_erase] at hq2
    have e3 : q.1 % 2 = 1 := by
      rcases h.x hq2.2.2 with e | e
      · exact e
      · exact absurd (hunA q hq2.2.2 (by omega)) hq2.2.1
    split_ifs <;> omega
  clear hsum hunA hunB hQ
  obtain ⟨⟨a, a', X, X', K0⟩, b, b', Y, Y', K1⟩ := h.klassy
  obtain ⟨E, hE, nE⟩ := lishnieD (Q := Q) _ (zanyaty_obyazBez K0.zanD K1.zanD)
  obtain ⟨G, hG, nG⟩ := lishnieS (Q := Q) _ (zanyaty_obyazBez K0.zanS K1.zanS)
  have cD := card_obyazBez K0.subD K1.subD
  have cS := card_obyazBez K0.subS K1.subS
  have hk0 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  -- суммы пропусков через суммы ферзей, когда лишних нет
  have sumD : Multiset.card E = 0 → ∀ g : ℤ → ℤ, ∑ q ∈ chetDiag Q, g (polD q)
      = ∑ z ∈ obyaz a b, g z - ∑ z ∈ X, g z - ∑ z ∈ Y, g z := fun h0 g => by
    rw [Multiset.card_eq_zero.mp h0] at hE
    rw [sum_po_liniyam hE g, sum_obyazBez K0.subD K1.subD, Multiset.map_zero, Multiset.sum_zero,
      add_zero]
  have sumS : Multiset.card G = 0 → ∀ g : ℤ → ℤ, ∑ q ∈ chetDiag Q, g (polS q)
      = ∑ z ∈ obyaz a' b', g z - ∑ z ∈ X', g z - ∑ z ∈ Y', g z := fun h0 g => by
    rw [Multiset.card_eq_zero.mp h0] at hG
    rw [sum_po_liniyam hG g, sum_obyazBez K0.subS K1.subS, Multiset.map_zero, Multiset.sum_zero,
      add_zero]
  have chD : Multiset.card E = 0 → ∑ q ∈ chetDiag Q, (if polD q % 2 = 0 then (1 : ℤ) else 0)
      + X.card = (2 * a - 1 : ℕ) := fun h0 => by
    rw [← chislo_chet K0.subD K1.subD]
    rw [Multiset.card_eq_zero.mp h0] at hE
    rw [sum_po_liniyam hE (fun z => if z % 2 = 0 then (1 : ℤ) else 0), Multiset.map_zero,
      Multiset.sum_zero, add_zero]
  have chS : Multiset.card G = 0 → ∑ q ∈ chetDiag Q, (if polS q % 2 = 0 then (1 : ℤ) else 0)
      + X'.card = (2 * a' - 1 : ℕ) := fun h0 => by
    rw [← chislo_chet K0.subS K1.subS]
    rw [Multiset.card_eq_zero.mp h0] at hG
    rw [sum_po_liniyam hG (fun z => if z % 2 = 0 then (1 : ℤ) else 0), Multiset.map_zero,
      Multiset.sum_zero, add_zero]
  -- если суммы всех пропусков нулевые, координаты ферзей нулевые, а они нечётны
  have nolik : Multiset.card E = 0 → Multiset.card G = 0 → ∑ z ∈ X, z = 0 → ∑ z ∈ X', z = 0 →
      ∑ z ∈ Y, z = 0 → ∑ z ∈ Y', z = 0 → False := fun h1 h2 h3 h4 h5 h6 => by
    have g1 := sumD h1 (fun z => z)
    have g2 := sumS h2 (fun z => z)
    rw [sum_obyaz, h3, h5] at g1
    rw [sum_obyaz, h4, h6] at g2
    clear sumD sumS chD chS T3 T4
    omega
  have q1 := sq_obyaz a b
  have q2 := sq_obyaz a' b'
  have q3 := sq_nech k
  clear hE hG
  have para : ∀ {Z : Finset ℤ} {u v : ℤ}, Z = {u, v} → u ≠ v → u + v = 0 → ∑ z ∈ Z, z = 0 :=
    fun h1 h2 h3 => by rw [h1, sum_para h2]; exact h3
  rcases propuski_chislo K0 with ⟨rfl, rfl, e0⟩ |
      ⟨D0, hD0, S0, hS0, h0, e1, e2, e3, e4, e5, c5, c6, c1, c2, c7, c8, c3, c4⟩ <;>
    rcases propuski_chislo K1 with ⟨rfl, rfl, f0⟩ |
      ⟨D1, hD1, S1, hS1, h1, f1, f2, f3, f4, f5, d5, d6, d1, d2, d7, d8, d3, d4⟩
  · simp only [card_empty] at cD cS
    exfalso; clear sumD sumS chD chS nolik T1 T2 T3 T4 q1 q2 q3; omega
  · -- особый только нечётный класс
    simp only [card_empty] at cD cS
    obtain ⟨g0, g1, g2, g3, g4⟩ : h1 = 0 ∧ Y.card = 2 ∧ Y'.card = 2 ∧ Multiset.card E = 0 ∧
        Multiset.card G = 0 := by
      clear sumD sumS chD chS nolik T1 T2 T3 T4 q1 q2 q3 d3 d4 d7 d8; omega
    obtain ⟨u1, u2, u3⟩ := d3 g1
    obtain ⟨v1, v2, v3⟩ := d4 g2
    have w1 := u3 g0
    have w2 := v3 g0
    exact (nolik g3 g4 sum_empty sum_empty (para u1 u2 (by omega)) (para v1 v2 (by omega))).elim
  · -- особый только чётный класс
    simp only [card_empty] at cD cS
    have hS := abs_nonneg S0
    have hD := abs_nonneg D0
    obtain ⟨g0, g1, g2, g3, g4⟩ : h0 = 0 ∧ X.card = 2 ∧ X'.card = 2 ∧ Multiset.card E = 0 ∧
        Multiset.card G = 0 := by
      clear sumD sumS chD chS nolik T1 T2 T3 T4 q1 q2 q3 c3 c4 c7 c8; omega
    obtain ⟨u1, u2, u3⟩ := c3 g1
    obtain ⟨v1, v2, v3⟩ := c4 g2
    have w1 := u3 g0
    have w2 := v3 g0
    exact (nolik g3 g4 (para u1 u2 (by omega)) (para v1 v2 (by omega)) sum_empty sum_empty).elim
  · -- особые оба класса
    have pD0 := (mem_chet.mp (K0.subD hD0)).1
    have pS0 := (mem_chet.mp (K0.subS hS0)).1
    have pD1 := (mem_nech.mp (K1.subD hD1)).1
    have pS1 := (mem_nech.mp (K1.subS hS1)).1
    have hp : (h0 = 0 ∧ X.card = 2 ∧ X'.card = 2) ∨ (h1 = 0 ∧ Y.card = 2 ∧ Y'.card = 2) →
        (h0 + h1) % 2 = 1 := by
      rintro (⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩)
      · exact nol_chetnost ((c3 g1).2.2 g0) ((c4 g2).2.2 g0) e1 e5 f1 f5 pD0 pD1
      · exact nol_chetnost ((d3 g1).2.2 g0) ((d4 g2).2.2 g0) e1 e5 f1 f5 pD0 pD1
    have hS := abs_nonneg S0
    have hD := abs_nonneg D0
    have pS0' : |S0| % 2 = 0 := by rw [Int.abs_eq_natAbs]; omega
    have pD0' : |D0| % 2 = 0 := by rw [Int.abs_eq_natAbs]; omega
    have pS1' : |S1| % 2 = 1 := by rw [Int.abs_eq_natAbs]; omega
    have pD1' : |D1| % 2 = 1 := by rw [Int.abs_eq_natAbs]; omega
    rw [pS0'] at e3
    rw [pD0'] at e4
    rw [pS1'] at f3
    rw [pD1'] at f4
    obtain ⟨ha1, ha2⟩ : 1 ≤ a ∧ 1 ≤ a' := by clear c3 c4 d3 d4 c7 c8 d7 d8 hp; omega
    rcases chisla_vroz cD cS nE nG hcard ha1 ha2 e2 f2 c1 c2 d1 d2 hp with
      ⟨g1, g2, g3, g4, g5, g6, g7⟩ | ⟨g5, g6, g7, g8, g9, g10⟩
    · -- все пропуски парами: α = β = 0
      obtain ⟨u1, u2, u3⟩ := c3 g1
      obtain ⟨v1, v2, v3⟩ := c4 g2
      obtain ⟨m1, m2, m3⟩ := d3 g3
      obtain ⟨n1, n2, n3⟩ := d4 g4
      obtain ⟨w1, w2⟩ : β = α ∧ β = -α := by
        rcases g7 with g | g
        · exact ⟨u3 g, v3 g⟩
        · exact ⟨m3 g, n3 g⟩
      exact (nolik g5 g6 (para u1 u2 (by omega)) (para v1 v2 (by omega)) (para m1 m2 (by omega))
        (para n1 n2 (by omega))).elim
    · subst g7 g8
      have t1 := sumD g5 (fun z => z)
      have t2 := sumS g6 (fun z => z)
      have t3 := sumD g5 (fun z => z ^ 2)
      have t4 := sumS g6 (fun z => z ^ 2)
      have t5 := chD g5
      have t6 := chS g6
      rw [sum_obyaz] at t1 t2
      clear sumD sumS chD chS nolik hp
      have dvaodin : ∀ {u v : ℕ}, u ≤ 2 → v ≤ 2 → u + v = 3 → (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
        intros; omega
      rcases dvaodin c1 c2 g9 with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;>
        rcases dvaodin d1 d2 g10 with ⟨y1, y2⟩ | ⟨y1, y2⟩
      · -- пары среди разностей: α = β
        obtain ⟨u1, u2, u3⟩ := c3 x1
        obtain ⟨m1, m2, m3⟩ := d3 y1
        obtain rfl : β = α := u3 rfl
        have v1 := c8 x2
        have n1 := d8 y2
        rw [x1] at t5
        rw [x2, y2] at cS
        rw [x2] at t6
        rw [g6] at nG
        rw [u1, m1, sum_para u2, sum_para m2] at t1 t3
        rw [v1, n1, sum_singleton, sum_singleton] at t2 t4
        have hxy : qa.2 = qb.1 := by linarith only [T1, t1]
        have hx : qb.1 = S0 + S1 := by linarith only [T2, t2, hxy]
        have := glavnyj_para (x := qb.1) (y := qa.2) pS0 pS1 h.modA ha e1 e3 e4 e5 f1 f3 f4 f5
          (porovnu cS nG T4 t5 t6 ha1) hx (by rw [hxy]) q3 T3 t3 t4 q1 q2
        exact ⟨this.1, this.1, this.2⟩
      · -- смешанно: α = β = 0, но тогда чётность h не сходится
        have := nol_chetnost ((c3 x1).2.2 rfl) ((d4 y2).2.2 rfl) e1 e5 f1 f5 pD0 pD1
        omega
      · have := nol_chetnost ((d3 y1).2.2 rfl) ((c4 x2).2.2 rfl) e1 e5 f1 f5 pD0 pD1
        omega
      · -- пары среди сумм: β = -α
        obtain ⟨u1, u2, u3⟩ := c4 x2
        obtain ⟨m1, m2, m3⟩ := d4 y2
        obtain rfl : α = -β := by linarith only [u3 rfl]
        have v1 := c7 x1
        have n1 := d7 y1
        rw [x2] at t6
        rw [x1, y1] at cD
        rw [x1] at t5
        rw [g5] at nE
        rw [v1, n1, sum_singleton, sum_singleton] at t1 t3
        rw [u1, m1, sum_para u2, sum_para m2, ← sub_eq_add_neg, ← sub_eq_add_neg] at t2 t4
        have hxy : qb.1 = -qa.2 := by linarith only [T2, t2]
        have hx : qa.2 = D0 + D1 := by linarith only [T1, t1, hxy]
        have := glavnyj_para (x := qa.2) (y := qb.1) (α := β) pD0 pD1 h.modB hb
          (by linarith only [e1]) e4 e3 (e5.imp (fun e => by linarith only [e]) (fun e => by linarith only [e]))
          (by linarith only [f1]) f4 f3 (f5.imp (fun e => by linarith only [e]) (fun e => by linarith only [e]))
          (porovnu cD nE (by linarith only [T4]) t6 t5 ha2) hx (by rw [hxy, neg_sq]) q3
          (by linarith only [T3]) t4 t3 q2 q1
        exact ⟨by rw [abs_neg]; exact this.1, this.1, this.2⟩

end

end Granica
