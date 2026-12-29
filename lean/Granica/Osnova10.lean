import Granica.Bolshie10

/-!
# Вид 10: вспомогательное
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α : ℤ}

/-- Оценка правой части для `otklon2` в виде 10. -/
theorem T10 {k r r' y rem ext T : ℚ} (hk : 587 ≤ k) (h1 : |r| ≤ 2) (h2 : |r'| ≤ 2)
    (h3 : -2 ≤ r + r') (h4 : r + r' ≤ 4) (hy : 0 ≤ y) (hy2 : y ≤ 8 * k ^ 2)
    (hrem : 0 ≤ rem) (hrem2 : rem ≤ 64 * k ^ 2) (hext : 0 ≤ ext) (hext2 : ext ≤ 32 * k ^ 2)
    (hT : T = 8 * k ^ 2 + 8/3 * k + (r + r') / 3 - 4 * (r + r') * k ^ 2 - 2 * k * (r ^ 2 + r' ^ 2)
      - (r ^ 3 + r' ^ 3) / 3 - y + rem - ext) : |T| ≤ 81 * k ^ 2 := by
  have k2 : 0 < k ^ 2 := by positivity
  have k4 : 587 * k ≤ k ^ 2 := by
    rw [show k ^ 2 = k * k by ring]; exact mul_le_mul_of_nonneg_right hk (by linarith)
  have c : ∀ x : ℚ, |x| ≤ 2 → 0 ≤ k * x ^ 2 ∧ k * x ^ 2 ≤ 4 * k ∧ -8 ≤ x ^ 3 ∧ x ^ 3 ≤ 8 := fun x hx => by
    have a1 : x ^ 2 ≤ 2 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have a2 : |x ^ 3| ≤ 2 ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx 3
    have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ k by linarith)
    obtain ⟨a4, a5⟩ := abs_le.mp a2
    exact ⟨by positivity, by linarith, by linarith, by linarith⟩
  obtain ⟨b1, b2, b3, b4⟩ := c r h1
  obtain ⟨c1, c2, c3, c4⟩ := c r' h2
  have d1 := mul_le_mul_of_nonneg_right h3 k2.le
  have d2 := mul_le_mul_of_nonneg_right h4 k2.le
  rw [hT, abs_le]
  constructor <;> linarith

/-- Сумма квадратов по множеству из не более чем одной линии доски. -/
theorem kvadrat_odnoj {X : Finset ℤ} (hc : X.card ≤ 1) {m : ℤ} (h : ∀ z ∈ X, |z| ≤ m) :
    0 ≤ ∑ z ∈ X, z ^ 2 ∧ ∑ z ∈ X, z ^ 2 ≤ m ^ 2 := by
  refine ⟨sum_nonneg fun z _ => sq_nonneg z, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with e | e
  · rw [card_eq_zero.mp e, sum_empty]; exact sq_nonneg m
  · obtain ⟨z, rfl⟩ := card_eq_one.mp e
    rw [sum_singleton, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg z) (h z (mem_singleton_self z)) 2

/-- Строение класса: δ лишних мест, вынутая линия у края. -/
theorem kray10 {c : ℤ} (hc : c = 1 ∨ c = 3) {mD mS : ℕ} {X X' : Finset ℤ}
    (hK : Klass (ost c) (2 * k) (2 * k) (ZanDn Q) (ZanSn Q) (Iskl10 α) mD mS X X') :
    ∃ δ : ℕ, mD + mS = 2 * k + δ ∧
      ((δ = 0 ∧ X.card = 0 ∧ X'.card = 0) ∨ (1 ≤ δ ∧ X.card = 1 ∧ X'.card = 1)) ∧
      (∀ z ∈ X, 2 * (mD : ℤ) + 1 ≤ |z| + 2 * δ ∧ |z| ≤ 4 * (k : ℤ)) ∧
      (∀ z ∈ X', 2 * (mS : ℤ) + 1 ≤ |z| + 2 * δ ∧ |z| ≤ 4 * (k : ℤ)) := by
  rcases hK.tip with ⟨rfl, rfl, e⟩ | ⟨d0, hD, s0, hS, h, e1, e2, e3, e4, h1, h2⟩
  · exact ⟨0, by omega, Or.inl ⟨rfl, rfl, rfl⟩, by simp, by simp⟩
  · have o1 := (mem_ost.mp (hK.subD hD)).1
    have o2 := (mem_ost.mp (hK.subS hS)).1
    have p1 : |d0| % 2 = 1 := by rw [Int.abs_eq_natAbs]; omega
    have p2 : |s0| % 2 = 1 := by rw [Int.abs_eq_natAbs]; omega
    have n1 := abs_nonneg d0
    have n2 := abs_nonneg s0
    have eX : X = {d0} := eq_singleton_iff_unique_mem.mpr ⟨hD, fun d hd => by
      have a1 := (h1 d hd).1; have a2 := (h1 d0 hD).1; unfold Iskl10 at a1 a2; omega⟩
    have eX' : X' = {s0} := eq_singleton_iff_unique_mem.mpr ⟨hS, fun s hs => by
      have a1 := (h2 s hs).1; have a2 := (h2 s0 hS).1; unfold Iskl10 at a1 a2; omega⟩
    push_cast at e1 e3 e4
    refine ⟨h + 1, by omega, Or.inr ⟨by omega, by rw [eX, card_singleton], by rw [eX', card_singleton]⟩,
      ?_, ?_⟩
    · intro z hz; rw [eX, mem_singleton] at hz; subst hz; push_cast; omega
    · intro z hz; rw [eX', mem_singleton] at hz; subst hz; push_cast; omega

end

end Granica
