import Granica.Vid00
import Mathlib.Tactic.Linarith

/-!
# Вид 00, явный список

При k >= 5 (n >= 21) остаются ровно три случая из granica.md, раздел 1:
* лишние ±t среди разностей и ±u среди сумм;
* четыре лишние суммы с нулевой общей суммой;
* четыре лишние разности (отражение предыдущего).
-/

namespace Granica

open Finset

theorem sum_sq_nonneg (E : Multiset ℤ) : 0 ≤ (E.map (· ^ 2)).sum :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
    exact sq_nonneg y

/-- Две лишние с нулевой суммой это t и -t. -/
theorem dve_lishnie {E : Multiset ℤ} (h2 : Multiset.card E = 2) (h0 : E.sum = 0) :
    ∃ t : ℤ, 0 ≤ t ∧ E = {t, -t} := by
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp h2
  have h : x + y = 0 := by simpa using h0
  obtain rfl : y = -x := by omega
  rcases le_total 0 x with hx | hx
  · exact ⟨x, hx, rfl⟩
  · exact ⟨-x, by omega, by rw [neg_neg, Multiset.pair_comm]⟩

/-- Явный список вида 00. Сумма квадратов обязательных линий: `sq_obyaz`, всех столбцов: `sq_chet`. -/
theorem spisok00_yavno {k : ℕ} {Q : Finset Kletka} (hk : 5 ≤ k) (h : Rasstanovka k Q)
    (hc : StolbtsyChetnosti k Q 0) (hr : StrokiChetnosti k Q 0) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ k ∧
      ((∃ t u : ℤ, 0 ≤ t ∧ t ≤ 2 * k ∧ 0 ≤ u ∧ u ≤ 2 * k ∧
          Q.val.map polD = (obyaz a (k - a)).val + {t, -t} ∧
          Q.val.map polS = (obyaz a (k - a)).val + {u, -u} ∧
          2 * t ^ 2 + 2 * u ^ 2 + 2 * ∑ z ∈ obyaz a (k - a), z ^ 2 = ∑ z ∈ chet (k + 1), z ^ 2) ∨
       (a + 1 ≤ k ∧ ∃ G : Multiset ℤ, Multiset.card G = 4 ∧ G.sum = 0 ∧ (∀ z ∈ G, |z| ≤ 2 * (k : ℤ)) ∧
          (G.map (· ^ 2)).sum + ∑ z ∈ obyaz (a + 1) (k - a), z ^ 2 + ∑ z ∈ obyaz a (k - (a + 1)), z ^ 2
            = ∑ z ∈ chet (k + 1), z ^ 2 ∧
          ((Q.val.map polD = (obyaz (a + 1) (k - a)).val ∧
            Q.val.map polS = (obyaz a (k - (a + 1))).val + G) ∨
           (Q.val.map polS = (obyaz (a + 1) (k - a)).val ∧
            Q.val.map polD = (obyaz a (k - (a + 1))).val + G)))) := by
  obtain ⟨a, c, ha, hck, E, G, hE, hG, nE, nG, sE, sG, hq, bE, bG⟩ := spisok00 h hc hr
  have qE := sum_sq_nonneg E
  have qG := sum_sq_nonneg G
  have hT := sq_chet (k + 1)
  have q1 := sq_obyaz a (k - c)
  have q2 := sq_obyaz c (k - a)
  have hk' : (5 : ℤ) ≤ k := by exact_mod_cast hk
  -- a = 0 или c = 0: обязательных нечётных слишком много
  have malo : ∀ a c : ℕ, a ≤ k → c ≤ k → a = 0 → c ≤ 1 →
      3 * ∑ z ∈ obyaz a (k - c), z ^ 2 + 3 * ∑ z ∈ obyaz c (k - a), z ^ 2
        ≤ 3 * ∑ z ∈ chet (k + 1), z ^ 2 → False := by
    intro a c _ _ h0 h1 hle
    rw [sq_obyaz, sq_obyaz, hT, h0] at hle
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
    have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    have hm2 := mul_nonneg hm hm
    have hm3 := mul_nonneg hm2 hm
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · simp only [Nat.sub_zero] at hle; push_cast at hle; nlinarith
    · rw [show m + 5 - 1 = m + 4 by omega, Nat.sub_zero] at hle
      push_cast at hle; nlinarith
  have ha1 : 1 ≤ a := by
    by_contra h0
    exact malo a c ha hck (by omega) (by omega) (by linarith)
  have hc1 : 1 ≤ c := by
    by_contra h0
    exact malo c a hck ha (by omega) (by omega) (by linarith)
  rcases (show a = c ∨ a = c + 1 ∨ c = a + 1 by omega) with rfl | rfl | rfl
  · obtain ⟨t, ht, rfl⟩ := dve_lishnie (by omega) sE
    obtain ⟨u, hu, rfl⟩ := dve_lishnie (by omega) sG
    have bt := bE t (by simp)
    have bu := bG u (by simp)
    rw [abs_of_nonneg ht] at bt
    rw [abs_of_nonneg hu] at bu
    refine ⟨a, ha1, ha, Or.inl ⟨t, u, ht, bt, hu, bu, hE, hG, ?_⟩⟩
    simp at hq; linarith
  · obtain rfl : E = 0 := Multiset.card_eq_zero.mp (by omega)
    refine ⟨c, hc1, hck, Or.inr ⟨ha, G, by omega, sG, bG, ?_, Or.inl ⟨by rw [hE, add_zero], hG⟩⟩⟩
    simp at hq ⊢; linarith
  · obtain rfl : G = 0 := Multiset.card_eq_zero.mp (by omega)
    refine ⟨a, ha1, ha, Or.inr ⟨hck, E, by omega, sE, bE, ?_, Or.inr ⟨by rw [hG, add_zero], hE⟩⟩⟩
    simp at hq ⊢; linarith

end Granica
