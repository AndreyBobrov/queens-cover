import Granica.Naboru

/-!
# Вид 00: заняты все чётные столбцы и строки

Ферзь (x, y) стоит на чётных столбце и строке. Половинные номера диагоналей:
D = (y - x)/2, S = (x + y)/2. Клетки свободных строк и столбцов: D + S нечётно.
Результат `spisok00`: наборы разностей и сумм равны обязательным линиям плюс четыре
(при a = 0 или c = 0 меньше) лишние, а у лишних известны суммы и сумма квадратов.
-/

namespace Granica

open Finset

/-- Половина разности строки и столбца. -/
def polD (q : Kletka) : ℤ := (q.2 - q.1) / 2
/-- Половина суммы строки и столбца. -/
def polS (q : Kletka) : ℤ := (q.1 + q.2) / 2

section
variable {k : ℕ} {Q : Finset Kletka}

/-- В виде 00 столбцы ферзей это все чётные номера, каждый по разу. -/
theorem stolbtsy00 (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 0) :
    Q.val.map Prod.fst = (chet (k + 1)).val := by
  obtain ⟨E, hE, hn⟩ := lishnie Q Prod.fst (chet (k + 1)) (by
    intro z hz; rw [mem_chet] at hz
    have h2 := abs_lt.mp hz.2; push_cast at h2
    exact hc z (abs_le.mpr (by omega)) hz.1)
  rw [card_chet, h.chislo] at hn
  rw [hE, Multiset.card_eq_zero.mp (show Multiset.card E = 0 by omega), add_zero]

theorem stroki00 (h : Rasstanovka k Q) (hr : StrokiChetnosti k Q 0) :
    Q.val.map Prod.snd = (chet (k + 1)).val := by
  obtain ⟨E, hE, hn⟩ := lishnie Q Prod.snd (chet (k + 1)) (by
    intro z hz; rw [mem_chet] at hz
    have h2 := abs_lt.mp hz.2; push_cast at h2
    exact hr z (abs_le.mpr (by omega)) hz.1)
  rw [card_chet, h.chislo] at hn
  rw [hE, Multiset.card_eq_zero.mp (show Multiset.card E = 0 by omega), add_zero]

theorem chet_x (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 0) {q : Kletka} (hq : q ∈ Q) :
    q.1 % 2 = 0 := by
  have : q.1 ∈ Q.val.map Prod.fst := Multiset.mem_map_of_mem _ hq
  rw [stolbtsy00 h hc] at this
  exact (mem_chet.mp this).1

theorem chet_y (h : Rasstanovka k Q) (hr : StrokiChetnosti k Q 0) {q : Kletka} (hq : q ∈ Q) :
    q.2 % 2 = 0 := by
  have : q.2 ∈ Q.val.map Prod.snd := Multiset.mem_map_of_mem _ hq
  rw [stroki00 h hr] at this
  exact (mem_chet.mp this).1

/-- Клетка (D, S) с нечётной суммой на доске: занята разность D или сумма S. -/
theorem kletka00 (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 0) (hr : StrokiChetnosti k Q 0)
    (D S : ℤ) (hp : (D + S) % 2 = 1) (hb : |D| + |S| ≤ 2 * (k : ℤ)) :
    (∃ q ∈ Q, polD q = D) ∨ ∃ q ∈ Q, polS q = S := by
  have b1 := le_abs_self D
  have b2 := neg_abs_le D
  have b3 := le_abs_self S
  have b4 := neg_abs_le S
  obtain ⟨q, hq, hl⟩ := h.nakryto (S - D) (D + S) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
  have hx := chet_x h hc hq
  have hy := chet_y h hr hq
  rcases hl with hl | hl | hl | hl
  · omega
  · omega
  · exact Or.inl ⟨q, hq, by unfold polD; omega⟩
  · exact Or.inr ⟨q, hq, by unfold polS; omega⟩

/-- **Лемма о пропусках, один класс.** Есть деление a: заняты все чётные |D| < 2a
и все нечётные |S| < 2(k-a). -/
theorem delenie00 (P R : ℤ → Prop)
    (hPR : ∀ D S : ℤ, D % 2 = 0 → S % 2 = 1 → |D| + |S| ≤ 2 * (k : ℤ) → P D ∨ R S) :
    ∃ a ≤ k, (∀ D ∈ chet a, P D) ∧ ∀ S ∈ nech (k - a), R S := by
  classical
  have hex : ∃ j : ℕ, j = k ∨ ¬(P (2 * j) ∧ P (-(2 * j))) := ⟨k, Or.inl rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), ?_, ?_⟩
  · intro D hD
    rw [mem_chet] at hD
    rw [Int.abs_eq_natAbs] at hD
    have hlt : D.natAbs / 2 < Nat.find hex := by omega
    have hm := Nat.find_min hex hlt
    push Not at hm
    obtain ⟨-, h1, h2⟩ := hm
    rcases le_total 0 D with h0 | h0
    · convert h1 using 1; omega
    · convert h2 using 1; omega
  · intro S hS
    rw [mem_nech] at hS
    rcases Nat.find_spec hex with hj | hj
    · rw [hj] at hS; simp at hS; have := abs_nonneg S; omega
    · have hle : Nat.find hex ≤ k := Nat.find_min' hex (Or.inl rfl)
      generalize Nat.find hex = j at hj hS hle
      rw [not_and_or] at hj
      have hS2 : |S| ≤ 2 * (k : ℤ) - 2 * j := by omega
      rcases hj with hj | hj
      · exact (hPR (2 * j) S (by omega) hS.1 (by rw [abs_of_nonneg (by omega)]; omega)).resolve_left hj
      · exact (hPR (-(2 * j)) S (by omega) hS.1
          (by rw [abs_neg, abs_of_nonneg (by omega)]; omega)).resolve_left hj

/-- Обязательные линии одного семейства. -/
def obyaz (a b : ℕ) : Finset ℤ := (chet a).disjUnion (nech b) (disj_chet_nech a b)

theorem mem_obyaz {a b : ℕ} {z : ℤ} : z ∈ obyaz a b ↔ z ∈ chet a ∨ z ∈ nech b := mem_disjUnion

theorem card_obyaz (a b : ℕ) : (obyaz a b).card = (2 * a - 1) + 2 * b := by
  rw [obyaz, card_disjUnion, card_chet, card_nech]

theorem sum_obyaz (a b : ℕ) : ∑ z ∈ obyaz a b, z = 0 := by
  rw [obyaz, sum_disjUnion, sum_chet, sum_nech, add_zero]

theorem sq_obyaz (a b : ℕ) : 3 * ∑ z ∈ obyaz a b, z ^ 2
    = 4 * ((a : ℤ) - 1) * a * (2 * a - 1) + 2 * (b : ℤ) * (4 * b ^ 2 - 1) := by
  rw [obyaz, sum_disjUnion, mul_add, sq_chet, sq_nech]

/-- **Полный список наборов вида 00.** Для некоторых a, c <= k разности это обязательные линии
`obyaz a (k-c)` плюс лишние `E`, суммы это `obyaz c (k-a)` плюс лишние `G`.
Число лишних, их суммы и общая сумма квадратов известны. -/
theorem spisok00 (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 0)
    (hr : StrokiChetnosti k Q 0) :
    ∃ a c : ℕ, a ≤ k ∧ c ≤ k ∧ ∃ E G : Multiset ℤ,
      Q.val.map polD = (obyaz a (k - c)).val + E ∧
      Q.val.map polS = (obyaz c (k - a)).val + G ∧
      (2 * a - 1) + 2 * (k - c) + Multiset.card E = 2 * k + 1 ∧
      (2 * c - 1) + 2 * (k - a) + Multiset.card G = 2 * k + 1 ∧
      E.sum = 0 ∧ G.sum = 0 ∧
      (E.map (· ^ 2)).sum + (G.map (· ^ 2)).sum
        + ∑ z ∈ obyaz a (k - c), z ^ 2 + ∑ z ∈ obyaz c (k - a), z ^ 2
        = ∑ z ∈ chet (k + 1), z ^ 2 ∧
      (∀ z ∈ E, |z| ≤ 2 * (k : ℤ)) ∧ ∀ z ∈ G, |z| ≤ 2 * (k : ℤ) := by
  have hk := kletka00 h hc hr
  obtain ⟨a, ha, a1, a2⟩ := delenie00 (k := k) (fun D => ∃ q ∈ Q, polD q = D)
    (fun S => ∃ q ∈ Q, polS q = S) (fun D S h1 h2 h3 => hk D S (by omega) h3)
  obtain ⟨c, hck, c1, c2⟩ := delenie00 (k := k) (fun S => ∃ q ∈ Q, polS q = S)
    (fun D => ∃ q ∈ Q, polD q = D) (fun S D h1 h2 h3 => (hk D S (by omega) (by omega)).symm)
  obtain ⟨E, hE, nE⟩ := lishnie Q polD (obyaz a (k - c)) (fun z hz =>
    (mem_obyaz.mp hz).elim (a1 z) (c2 z))
  obtain ⟨G, hG, nG⟩ := lishnie Q polS (obyaz c (k - a)) (fun z hz =>
    (mem_obyaz.mp hz).elim (c1 z) (a2 z))
  rw [card_obyaz, h.chislo] at nE nG
  -- суммы по ферзям
  have hX : Q.val.map Prod.fst = (chet (k + 1)).val + 0 := by rw [stolbtsy00 h hc, add_zero]
  have hY : Q.val.map Prod.snd = (chet (k + 1)).val + 0 := by rw [stroki00 h hr, add_zero]
  have X1 : ∑ q ∈ Q, q.1 = 0 := by
    have := sum_po_liniyam hX (fun z => z)
    rwa [sum_chet, Multiset.map_zero, Multiset.sum_zero, add_zero] at this
  have Y1 : ∑ q ∈ Q, q.2 = 0 := by
    have := sum_po_liniyam hY (fun z => z)
    rwa [sum_chet, Multiset.map_zero, Multiset.sum_zero, add_zero] at this
  have X2 : ∑ q ∈ Q, q.1 ^ 2 = ∑ z ∈ chet (k + 1), z ^ 2 := by
    have := sum_po_liniyam hX (fun z => z ^ 2)
    rwa [Multiset.map_zero, Multiset.sum_zero, add_zero] at this
  have Y2 : ∑ q ∈ Q, q.2 ^ 2 = ∑ z ∈ chet (k + 1), z ^ 2 := by
    have := sum_po_liniyam hY (fun z => z ^ 2)
    rwa [Multiset.map_zero, Multiset.sum_zero, add_zero] at this
  have hD : ∀ q ∈ Q, 2 * polD q = q.2 - q.1 := fun q hq => by
    have := chet_x h hc hq; have := chet_y h hr hq; unfold polD; omega
  have hS : ∀ q ∈ Q, 2 * polS q = q.1 + q.2 := fun q hq => by
    have := chet_x h hc hq; have := chet_y h hr hq; unfold polS; omega
  have D1 : ∑ q ∈ Q, polD q = 0 := by
    have : 2 * ∑ q ∈ Q, polD q = 0 := by
      rw [mul_sum, sum_congr rfl hD, sum_sub_distrib, X1, Y1, sub_zero]
    omega
  have S1 : ∑ q ∈ Q, polS q = 0 := by
    have : 2 * ∑ q ∈ Q, polS q = 0 := by
      rw [mul_sum, sum_congr rfl hS, sum_add_distrib, X1, Y1, add_zero]
    omega
  have DS2 : ∑ q ∈ Q, polD q ^ 2 + ∑ q ∈ Q, polS q ^ 2 = ∑ z ∈ chet (k + 1), z ^ 2 := by
    have : 2 * (∑ q ∈ Q, polD q ^ 2 + ∑ q ∈ Q, polS q ^ 2)
        = ∑ q ∈ Q, q.1 ^ 2 + ∑ q ∈ Q, q.2 ^ 2 := by
      rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun q hq => ?_
      have e1 := hD q hq
      have e2 := hS q hq
      have hx : q.1 = polS q - polD q := by omega
      have hy : q.2 = polS q + polD q := by omega
      rw [hx, hy]; ring
    rw [X2, Y2] at this; omega
  -- то же через наборы линий
  have E1 : E.sum = 0 := by
    have := sum_po_liniyam hE (fun z => z)
    rwa [D1, sum_obyaz, Multiset.map_id', zero_add, eq_comm] at this
  have G1 : G.sum = 0 := by
    have := sum_po_liniyam hG (fun z => z)
    rwa [S1, sum_obyaz, Multiset.map_id', zero_add, eq_comm] at this
  have E2 := sum_po_liniyam hE (fun z => z ^ 2)
  have G2 := sum_po_liniyam hG (fun z => z ^ 2)
  refine ⟨a, c, ha, hck, E, G, hE, hG, nE, nG, E1, G1, by omega, ?_, ?_⟩
  · intro z hz
    have : z ∈ Q.val.map polD := by rw [hE]; exact Multiset.mem_add.mpr (Or.inr hz)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
    have hb := h.doska q hq
    have := hD q hq
    rw [abs_le] at hb ⊢; rw [abs_le] at hb; omega
  · intro z hz
    have : z ∈ Q.val.map polS := by rw [hG]; exact Multiset.mem_add.mpr (Or.inr hz)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
    have hb := h.doska q hq
    have := hS q hq
    rw [abs_le] at hb ⊢; rw [abs_le] at hb; omega

end

end Granica
