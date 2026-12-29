import Granica.Vid11

/-!
# Вид 11, случай 2: α и β разной чётности

При k >= 2 (n >= 9) такого не бывает: сумма квадратов обязательных линий слишком мала.
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α β : ℤ}

/-- На чётном столбце α стоит ровно один ферзь, остальные столбцы нечётны. -/
theorem Vid11.ferzA (h : Vid11 k Q α β) (ha : α % 2 = 0) :
    ∃ q0 ∈ Q, q0.1 = α ∧ ∀ q ∈ Q, q.1 % 2 = 0 → q = q0 := by
  have h1 := h.sumX (fun z => if z % 2 = 0 then 1 else 0)
  rw [sum_eq_zero (s := nech k) (fun z hz => by
    have := (mem_nech.mp hz).1; exact ite_eq_right (by omega)), ite_eq_left ha, zero_add] at h1
  have h2 : (Q.filter (fun q => q.1 % 2 = 0)).card = 1 := by
    have h3 := card_filter (fun q : Kletka => q.1 % 2 = 0) Q
    zify at h3 ⊢; rw [h3]; simpa using h1
  obtain ⟨q0, hq0⟩ := card_eq_one.mp h2
  have h4 : q0 ∈ Q.filter (fun q => q.1 % 2 = 0) := by rw [hq0]; exact mem_singleton_self _
  obtain ⟨h5, h6⟩ := mem_filter.mp h4
  refine ⟨q0, h5, ?_, fun q hq h7 => ?_⟩
  · rcases h.x h5 with h7 | h7
    · omega
    · exact h7
  · have : q ∈ Q.filter (fun q => q.1 % 2 = 0) := mem_filter.mpr ⟨hq, h7⟩
    rw [hq0] at this; exact mem_singleton.mp this

theorem Vid11.ferzB (h : Vid11 k Q α β) (hb : β % 2 = 0) :
    ∃ q0 ∈ Q, q0.2 = β ∧ ∀ q ∈ Q, q.2 % 2 = 0 → q = q0 := by
  obtain ⟨p, hp, h1, h2⟩ := h.otrazit.ferzA hb
  obtain ⟨q0, hq0, rfl⟩ := mem_image.mp hp
  refine ⟨q0, hq0, h1, fun q hq h3 => Prod.swap_injective (h2 _ (mem_image_of_mem _ hq) h3)⟩

/-- Если исключение одно (столбец α), в особом классе по одному пропуску с каждой стороны. -/
theorem odin_propusk {K : ℕ → Finset ℤ} {T : ℕ} {P R : ℤ → Prop} {mD mS : ℕ} {X X' : Finset ℤ}
    (hK : Klass K k T P R (Iskl α β) mD mS X X')
    (hp : ∀ D ∈ X, ∀ S ∈ X', S + D ≠ β) :
    (X = ∅ ∧ X' = ∅ ∧ mD + mS = T) ∨
    ∃ (D0 : ℤ) (h : ℕ), X = {D0} ∧ X' = {D0 + α} ∧ |D0| + |D0 + α| + 2 * h = 2 * (k : ℤ) ∧
      mD + mS = T + h + 1 ∧ 2 * (mD : ℤ) + |D0 + α| = 2 * k + 2 - |D0 + α| % 2 ∧
      2 * (mS : ℤ) + |D0| = 2 * k + 2 - |D0| % 2 := by
  refine hK.tip.imp_right ?_
  rintro ⟨D0, hD, S0, hS, h, e1, e2, e3, e4, h1, h2⟩
  have hD0 := ((h1 D0 hD).1).resolve_right (hp D0 hD S0 hS)
  obtain rfl : S0 = D0 + α := by omega
  refine ⟨D0, h, ?_, ?_, e1, e2, e3, e4⟩
  · refine eq_singleton_iff_unique_mem.mpr ⟨hD, fun D hD1 => ?_⟩
    have := ((h1 D hD1).1).resolve_right (hp D hD1 _ hS); omega
  · refine eq_singleton_iff_unique_mem.mpr ⟨hS, fun S hS1 => ?_⟩
    have := ((h2 S hS1).1).resolve_right (hp D0 hD S hS1); omega

/-- Арифметика: невозможное равенство квадратов. N3, M3 это утроенные суммы. -/
theorem raz_arifm {k y b : ℤ} (hk : 2 ≤ k) (hy : |y| ≤ 2 * k - 1)
    (h : 4 * (k * (k + 1) * (2 * k + 1)) - 12 * k ^ 2 = 4 * k * (4 * k ^ 2 - 1) + 3 * (b ^ 2 - y ^ 2)) :
    False := by
  have h1 := abs_le.mp hy
  have h2 : y ^ 2 ≤ (2 * k - 1) ^ 2 := by
    have := mul_nonneg (show 0 ≤ 2 * k - 1 - y by omega) (show 0 ≤ 2 * k - 1 + y by omega)
    linarith [show (2 * k - 1 - y) * (2 * k - 1 + y) = (2 * k - 1) ^ 2 - y ^ 2 by ring]
  have h3 := sq_nonneg b
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by ring⟩
  have hm : 0 ≤ m := by omega
  have hm2 : 0 ≤ m * m := by positivity
  have hm3 : 0 ≤ m * m * m := by positivity
  ring_nf at h h2
  nlinarith

theorem Vid11.raznye_A (hk : 2 ≤ k) (h : Vid11 k Q α β) (ha : α % 2 = 0) (hb : β % 2 = 1) :
    False := by
  obtain ⟨q0, hq0, hA, hun⟩ := h.ferzA ha
  have hy0 : q0.2 % 2 = 1 := by rcases h.y hq0 with e | e <;> omega
  have hyb := (h.rasst.doska q0 hq0).2
  have hyb' : |q0.2| ≤ 2 * (k : ℤ) - 1 := by rw [Int.abs_eq_natAbs] at hyb ⊢; omega
  have hQ : chetDiag Q = Q.erase q0 := by
    ext q
    rw [mem_chetDiag, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => by rw [e] at h2; omega, h1⟩
    · rintro ⟨h1, h2⟩
      have := h.y h2
      rcases h.x h2 with e | e
      · exact ⟨h2, by omega⟩
      · exact absurd (hun q h2 (by omega)) h1
  have hsum : ∀ f : Kletka → ℤ, ∑ q ∈ chetDiag Q, f q = ∑ q ∈ Q, f q - f q0 := fun f => by
    rw [hQ, ← add_sum_erase Q f hq0]; ring
  have hcard : (chetDiag Q).card = 2 * k := by
    rw [hQ, card_erase_of_mem hq0, h.rasst.chislo]; omega
  obtain ⟨⟨a, a', X, X', K0⟩, b, b', Y, Y', K1⟩ := h.klassy
  have t0 := odin_propusk K0 (fun D hD S hS => by
    have := (mem_chet.mp (K0.subD hD)).1; have := (mem_chet.mp (K0.subS hS)).1; omega)
  have t1 := odin_propusk K1 (fun D hD S hS => by
    have := (mem_nech.mp (K1.subD hD)).1; have := (mem_nech.mp (K1.subS hS)).1; omega)
  obtain ⟨E, hE, nE⟩ := lishnieD (Q := Q) _ (zanyaty_obyazBez K0.zanD K1.zanD)
  obtain ⟨G, hG, nG⟩ := lishnieS (Q := Q) _ (zanyaty_obyazBez K0.zanS K1.zanS)
  have cD := card_obyazBez K0.subD K1.subD
  have cS := card_obyazBez K0.subS K1.subS
  rw [hcard] at nE nG
  have T1 : ∑ q ∈ chetDiag Q, polD q = ∑ q ∈ chetDiag Q, polS q := by
    obtain ⟨s1, s2, -⟩ := summy_chetDiag Q
    have X1 := h.sumX (fun z => z)
    have hx := hsum (fun q => q.1)
    rw [sum_nech] at X1
    linarith
  have T2 : 2 * (∑ q ∈ chetDiag Q, polD q ^ 2 + ∑ q ∈ chetDiag Q, polS q ^ 2)
      = 2 * ∑ z ∈ nech k, z ^ 2 + β ^ 2 - q0.2 ^ 2 := by
    obtain ⟨-, -, s3⟩ := summy_chetDiag Q
    have X2 := h.sumX (fun z => z ^ 2)
    have Y2 := h.sumY (fun z => z ^ 2)
    have hx := hsum (fun q => q.1 ^ 2)
    have hy := hsum (fun q => q.2 ^ 2)
    simp only [hA] at hx
    linarith
  clear hsum hun hQ hcard
  have E1 := sum_po_liniyam hE (fun z => z)
  have G1 := sum_po_liniyam hG (fun z => z)
  have E2 := sum_po_liniyam hE (fun z => z ^ 2)
  have G2 := sum_po_liniyam hG (fun z => z ^ 2)
  rw [sum_obyazBez K0.subD K1.subD] at E1 E2
  rw [sum_obyazBez K0.subS K1.subS] at G1 G2
  simp only [sum_obyaz, Multiset.map_id'] at E1 G1
  have q1 := sq_obyaz a b
  have q2 := sq_obyaz a' b'
  have q3 := sq_nech k
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  rcases t0 with ⟨rfl, rfl, e0⟩ | ⟨D0, h0, rfl, rfl, e0, e1, e2, e3⟩ <;>
    rcases t1 with ⟨rfl, rfl, f0⟩ | ⟨D1, h1, rfl, rfl, f0, f1, f2, f3⟩ <;>
    simp only [card_empty, card_singleton, sum_empty, sum_singleton] at cD cS E1 G1 E2 G2
  · clear E1 G1 E2 G2 T1 T2 q1 q2 q3; omega
  · -- особый класс нечётный
    obtain ⟨hE0, hG0, hh, hab, hab'⟩ : Multiset.card E = 0 ∧ Multiset.card G = 0 ∧ h1 = 0 ∧
        a + b = k + 1 ∧ a' + b' = k + 1 := by
      clear E1 G1 E2 G2 T1 T2 q1 q2 q3; omega
    obtain rfl : E = 0 := Multiset.card_eq_zero.mp hE0
    obtain rfl : G = 0 := Multiset.card_eq_zero.mp hG0
    simp only [Multiset.sum_zero, Multiset.map_zero] at E1 G1 E2 G2
    have hp := (mem_nech.mp (K1.subD (mem_singleton_self D1))).1
    obtain rfl : α = 0 := by linarith
    clear E1 G1 T1
    rw [add_zero] at f0 f2 G2
    rw [Int.abs_eq_natAbs] at f0 f2 f3
    have hk2 : k = 2 * (k / 2) + 1 := by clear E2 G2 T2 q1 q2 q3; omega
    have hD1 : D1 ^ 2 = (k : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq D1, show (D1.natAbs : ℤ) = k by omega]
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, hk2⟩
    obtain rfl : a = m + 1 := by omega
    obtain rfl : b = m + 1 := by omega
    obtain rfl : a' = m + 1 := by omega
    obtain rfl : b' = m + 1 := by omega
    refine raz_arifm (b := β) hk' hyb' ?_
    push_cast at *
    linear_combination 3 * T2 - 6 * E2 - 6 * G2 - 2 * q1 - 2 * q2 + 2 * q3 + 12 * hD1
  · -- особый класс чётный
    obtain ⟨hE0, hG0, hh, hab, hab'⟩ : Multiset.card E = 0 ∧ Multiset.card G = 0 ∧ h0 = 0 ∧
        a + b = k + 1 ∧ a' + b' = k + 1 := by
      clear E1 G1 E2 G2 T1 T2 q1 q2 q3; omega
    obtain rfl : E = 0 := Multiset.card_eq_zero.mp hE0
    obtain rfl : G = 0 := Multiset.card_eq_zero.mp hG0
    simp only [Multiset.sum_zero, Multiset.map_zero] at E1 G1 E2 G2
    have hp := (mem_chet.mp (K0.subD (mem_singleton_self D0))).1
    obtain rfl : α = 0 := by linarith
    clear E1 G1 T1
    rw [add_zero] at e0 e2 G2
    rw [Int.abs_eq_natAbs] at e0 e2 e3
    have hD0 : D0 ^ 2 = (k : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq D0, show (D0.natAbs : ℤ) = k by omega]
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    obtain rfl : a = m + 1 := by omega
    obtain rfl : a' = m + 1 := by omega
    obtain rfl : b = m := by omega
    obtain rfl : b' = b := by omega
    refine raz_arifm (b := β) hk' hyb' ?_
    push_cast at *
    linear_combination 3 * T2 - 6 * E2 - 6 * G2 - 2 * q1 - 2 * q2 + 2 * q3 + 12 * hD0
  · clear E1 G1 E2 G2 T1 T2 q1 q2 q3; omega

/-- **Случай 2.** При k >= 2 числа α и β одной чётности. -/
theorem Vid11.odna_chetnost (hk : 2 ≤ k) (h : Vid11 k Q α β) : α % 2 = β % 2 := by
  by_contra hn
  rcases (show α % 2 = 0 ∧ β % 2 = 1 ∨ β % 2 = 0 ∧ α % 2 = 1 by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h.raznye_A hk h1 h2
  · exact h.otrazit.raznye_A hk h1 h2

end

end Granica
