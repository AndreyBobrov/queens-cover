import Granica.Vid11Raz

/-!
# Вид 11, случай 3: α и β чётны, на их пересечении стоит ферзь

Все диагонали чётные, лишних не больше четырёх, их суммы и сумма квадратов известны.
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α β : ℤ}

/-- Числа про класс: обычный или особый, сколько пропусков и когда их по два с каждой стороны. -/
theorem propuski_chislo {K : ℕ → Finset ℤ} {T : ℕ} {P R : ℤ → Prop} {mD mS : ℕ} {X X' : Finset ℤ}
    (hK : Klass K k T P R (Iskl α β) mD mS X X') :
    (X = ∅ ∧ X' = ∅ ∧ mD + mS = T) ∨
    ∃ D0 ∈ X, ∃ S0 ∈ X', ∃ h : ℕ, |D0| + |S0| + 2 * h = 2 * (k : ℤ) ∧ mD + mS = T + h + 1 ∧
      2 * (mD : ℤ) + |S0| = 2 * k + 2 - |S0| % 2 ∧ 2 * (mS : ℤ) + |D0| = 2 * k + 2 - |D0| % 2 ∧
      (S0 - D0 = α ∨ S0 + D0 = β) ∧ 1 ≤ X.card ∧ 1 ≤ X'.card ∧ X.card ≤ 2 ∧ X'.card ≤ 2 ∧
      (X.card = 1 → X = {D0}) ∧ (X'.card = 1 → X' = {S0}) ∧
      (X.card = 2 → X = {S0 - α, β - S0} ∧ S0 - α ≠ β - S0 ∧ (h = 0 → β = α)) ∧
      (X'.card = 2 → X' = {D0 + α, β - D0} ∧ D0 + α ≠ β - D0 ∧ (h = 0 → β = -α)) := by
  refine hK.tip.imp_right ?_
  rintro ⟨D0, hD, S0, hS, h, e1, e2, e3, e4, h1, h2⟩
  have sX : X ⊆ {S0 - α, β - S0} := fun D hD1 => by
    rw [mem_insert, mem_singleton]
    rcases (h1 D hD1).1 with e | e <;> omega
  have sX' : X' ⊆ {D0 + α, β - D0} := fun S hS1 => by
    rw [mem_insert, mem_singleton]
    rcases (h2 S hS1).1 with e | e <;> omega
  refine ⟨D0, hD, S0, hS, h, e1, e2, e3, e4, (h1 D0 hD).1, card_pos.mpr ⟨D0, hD⟩,
    card_pos.mpr ⟨S0, hS⟩, (card_le_card sX).trans card_le_two, (card_le_card sX').trans card_le_two,
    ?_, ?_, ?_, ?_⟩
  · intro hc
    obtain ⟨z, rfl⟩ := card_eq_one.mp hc
    rw [mem_singleton.mp hD]
  · intro hc
    obtain ⟨z, rfl⟩ := card_eq_one.mp hc
    rw [mem_singleton.mp hS]
  · intro hc
    have hne : S0 - α ≠ β - S0 := by
      intro e; rw [e, pair_eq_singleton] at sX
      have := card_le_card sX; rw [card_singleton] at this; omega
    have hX : X = {S0 - α, β - S0} := eq_of_subset_of_card_le sX (by rw [hc]; exact card_le_two)
    refine ⟨hX, hne, fun hh => ?_⟩
    have g1 := (h1 (S0 - α) (by rw [hX]; simp)).2
    have g2 := (h1 (β - S0) (by rw [hX]; simp)).2
    simp only [Int.abs_eq_natAbs] at g1 g2; omega
  · intro hc
    have hne : D0 + α ≠ β - D0 := by
      intro e; rw [e, pair_eq_singleton] at sX'
      have := card_le_card sX'; rw [card_singleton] at this; omega
    have hX : X' = {D0 + α, β - D0} := eq_of_subset_of_card_le sX' (by rw [hc]; exact card_le_two)
    refine ⟨hX, hne, fun hh => ?_⟩
    have g1 := (h2 (D0 + α) (by rw [hX]; simp)).2
    have g2 := (h2 (β - D0) (by rw [hX]; simp)).2
    simp only [Int.abs_eq_natAbs] at g1 g2; omega

/-- Если α = β = 0, то в особых классах h разной чётности. -/
theorem nol_chetnost {D0 S0 D1 S1 : ℤ} {h0 h1 : ℕ} (hA : β = α) (hB : β = -α)
    (e1 : |D0| + |S0| + 2 * h0 = 2 * (k : ℤ)) (e5 : S0 - D0 = α ∨ S0 + D0 = β)
    (f1 : |D1| + |S1| + 2 * h1 = 2 * (k : ℤ)) (f5 : S1 - D1 = α ∨ S1 + D1 = β)
    (p0 : D0 % 2 = 0) (p1 : D1 % 2 = 1) : (h0 + h1) % 2 = 1 := by
  obtain rfl : α = 0 := by omega
  subst hA
  have e6 : |S0| = |D0| := by
    rcases e5 with e | e
    · rw [show S0 = D0 by omega]
    · rw [show S0 = -D0 by omega, abs_neg]
  have f6 : |S1| = |D1| := by
    rcases f5 with e | e
    · rw [show S1 = D1 by omega]
    · rw [show S1 = -D1 by omega, abs_neg]
  rw [e6, Int.abs_eq_natAbs] at e1
  rw [f6, Int.abs_eq_natAbs] at f1
  omega

theorem chisla_vmeste {a a' b b' h0 h1 x x' y y' e g o o' : ℕ}
    (cD : o + x + y = 2 * a - 1 + 2 * b) (cS : o' + x' + y' = 2 * a' - 1 + 2 * b')
    (nE : o + e = 2 * k + 1) (nG : o' + g = 2 * k + 1) (ha : 1 ≤ a) (ha' : 1 ≤ a')
    (e2 : a + a' = k + 1 + h0 + 1) (f2 : b + b' = k + h1 + 1)
    (c1 : x ≤ 2) (c2 : x' ≤ 2) (d1 : y ≤ 2) (d2 : y' ≤ 2) (hn : ¬e + g ≤ 4)
    (hp : (h0 = 0 ∧ x = 2 ∧ x' = 2) ∨ (h1 = 0 ∧ y = 2 ∧ y' = 2) → (h0 + h1) % 2 = 1) : False := by
  have : (h0 = 0 ∧ x = 2 ∧ x' = 2) ∨ (h1 = 0 ∧ y = 2 ∧ y' = 2) := by clear hp; omega
  have := hp this
  clear hp; omega

/-- Ферзь стоит на пересечении столбца α и строки β. -/
theorem Vid11.chetnye_vmeste (h : Vid11 k Q α β) (ha : α % 2 = 0) (hb : β % 2 = 0)
    (hq0 : (α, β) ∈ Q) :
    ∃ a a' X X' b b' Y Y',
      Klass chet k (k + 1) (ZanD Q) (ZanS Q) (Iskl α β) a a' X X' ∧
      Klass nech k k (ZanD Q) (ZanS Q) (Iskl α β) b b' Y Y' ∧
      ∃ E G : Multiset ℤ,
        Q.val.map polD = (obyazBez a X b Y).val + E ∧
        Q.val.map polS = (obyazBez a' X' b' Y').val + G ∧
        (obyazBez a X b Y).card + Multiset.card E = 2 * k + 1 ∧
        (obyazBez a' X' b' Y').card + Multiset.card G = 2 * k + 1 ∧
        Multiset.card E + Multiset.card G ≤ 4 ∧
        2 * (∑ z ∈ obyazBez a X b Y, z + E.sum) = β - α ∧
        2 * (∑ z ∈ obyazBez a' X' b' Y', z + G.sum) = α + β ∧
        2 * (∑ z ∈ obyazBez a X b Y, z ^ 2 + (E.map (· ^ 2)).sum
          + ∑ z ∈ obyazBez a' X' b' Y', z ^ 2 + (G.map (· ^ 2)).sum)
          = 2 * ∑ z ∈ nech k, z ^ 2 + α ^ 2 + β ^ 2 := by
  obtain ⟨qa, _, _, hunA⟩ := h.ferzA ha
  obtain ⟨qb, _, _, hunB⟩ := h.ferzB hb
  have eA := hunA _ hq0 ha
  have eB := hunB _ hq0 hb
  have hQ : chetDiag Q = Q := filter_true_of_mem fun q hq => by
    rcases h.x hq with e | e <;> rcases h.y hq with f | f
    · omega
    · have := hunB q hq (by omega); rw [this, ← eB]; dsimp; omega
    · have := hunA q hq (by omega); rw [this, ← eA]; dsimp; omega
    · omega
  obtain ⟨⟨a, a', X, X', K0⟩, b, b', Y, Y', K1⟩ := h.klassy
  obtain ⟨E, hE, nE⟩ := lishnieD (Q := Q) _ (zanyaty_obyazBez K0.zanD K1.zanD)
  obtain ⟨G, hG, nG⟩ := lishnieS (Q := Q) _ (zanyaty_obyazBez K0.zanS K1.zanS)
  have cD := card_obyazBez K0.subD K1.subD
  have cS := card_obyazBez K0.subS K1.subS
  rw [hQ] at hE hG nE nG
  rw [h.rasst.chislo] at nE nG
  refine ⟨a, a', X, X', b, b', Y, Y', K0, K1, E, G, hE, hG, nE, nG, ?_, ?_⟩
  · -- лишних не больше четырёх
    rcases propuski_chislo K0 with ⟨rfl, rfl, e0⟩ |
        ⟨D0, hD0, S0, hS0, h0, e1, e2, e3, e4, e5, _, _, c1, c2, -, -, c3, c4⟩ <;>
      rcases propuski_chislo K1 with ⟨rfl, rfl, f0⟩ |
        ⟨D1, hD1, S1, hS1, h1, f1, f2, f3, f4, f5, _, _, d1, d2, -, -, d3, d4⟩ <;>
      try simp only [card_empty] at cD cS
    · omega
    · omega
    · omega
    · have p0 := (mem_chet.mp (K0.subD hD0)).1
      have p1 := (mem_nech.mp (K1.subD hD1)).1
      by_contra hn
      refine chisla_vmeste cD cS nE nG (by clear c3 c4 d3 d4; have := abs_nonneg S0; have := abs_nonneg D0; omega)
        (by clear c3 c4 d3 d4; have := abs_nonneg S0; have := abs_nonneg D0; omega) e2 f2 c1 c2 d1 d2 hn ?_
      rintro (⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩)
      · exact nol_chetnost ((c3 g1).2.2 g0) ((c4 g2).2.2 g0) e1 e5 f1 f5 p0 p1
      · exact nol_chetnost ((d3 g1).2.2 g0) ((d4 g2).2.2 g0) e1 e5 f1 f5 p0 p1
  · obtain ⟨s1, s2, s3⟩ := summy_chetDiag Q
    rw [hQ] at s1 s2 s3
    have X1 := h.sumX (fun z => z)
    have Y1 := h.sumY (fun z => z)
    have X2 := h.sumX (fun z => z ^ 2)
    have Y2 := h.sumY (fun z => z ^ 2)
    have E1 := sum_po_liniyam hE (fun z => z)
    have G1 := sum_po_liniyam hG (fun z => z)
    have E2 := sum_po_liniyam hE (fun z => z ^ 2)
    have G2 := sum_po_liniyam hG (fun z => z ^ 2)
    simp only [sum_nech, Multiset.map_id'] at X1 Y1 E1 G1
    exact ⟨by linarith, by linarith, by linarith⟩

end

end Granica
