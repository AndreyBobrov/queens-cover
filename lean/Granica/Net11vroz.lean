import Granica.Ocenka11

/-!
# Вид 11, α и β чётны, на столбце α и строке β разные ферзи: при k >= 587 невозможно
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α β : ℤ}

/-- Два ферзя на нечётных диагоналях, остальные на нечётных столбцах и строках. -/
theorem Vid11.vroz_ferzi (h : Vid11 k Q α β) (ha : α % 2 = 0) (hb : β % 2 = 0) (hq0 : (α, β) ∉ Q) :
    ∃ qa ∈ Q, ∃ qb ∈ Q, qa.1 = α ∧ qb.2 = β ∧ qb ≠ qa ∧ chetDiag Q = (Q.erase qa).erase qb ∧
      ∀ q ∈ chetDiag Q, q ∈ Q ∧ q.1 % 2 = 1 ∧ q.2 % 2 = 1 := by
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
  have nech : ∀ q ∈ Q, q ≠ qa → q ≠ qb → q.1 % 2 = 1 ∧ q.2 % 2 = 1 := by
    intro q hq h1 h2
    constructor
    · by_contra ho; exact h1 (hunA q hq (by omega))
    · by_contra ho; exact h2 (hunB q hq (by omega))
  have hQ : chetDiag Q = (Q.erase qa).erase qb := by
    ext q
    rw [mem_chetDiag, mem_erase, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => by rw [e] at h2; omega, fun e => by rw [e] at h2; omega, h1⟩
    · rintro ⟨h1, h2, h3⟩
      have := nech q h3 h2 h1
      exact ⟨h3, by omega⟩
  refine ⟨qa, hqa, qb, hqb, eA, eB, hne, hQ, fun q hq => ?_⟩
  rw [hQ, mem_erase, mem_erase] at hq
  exact ⟨hq.2.2, nech q hq.2.2 hq.2.1 hq.1⟩

/-- Лишних линий в этом случае нет. -/
theorem vroz_lishnih_net {a a' b b' M : ℕ} {X X' Y Y' : Finset ℤ} {e g o o' : ℕ}
    (K0 : Klass chet k (k + 1) (ZanD Q) (ZanS Q) (Iskl α β) a a' X X')
    (K1 : Klass nech k k (ZanD Q) (ZanS Q) (Iskl α β) b b' Y Y')
    (cD : o + X.card + Y.card = 2 * a - 1 + 2 * b) (cS : o' + X'.card + Y'.card = 2 * a' - 1 + 2 * b')
    (nE : o + e = M) (nG : o' + g = M) (hM : M + 1 = 2 * k) : e = 0 ∧ g = 0 ∧ 1 ≤ a ∧ 1 ≤ a' := by
  rcases propuski_chislo K0 with ⟨rfl, rfl, e0⟩ |
      ⟨D0, hD0, S0, hS0, h0, e1, e2, e3, e4, e5, c5, c6, c1, c2, c7, c8, c3, c4⟩ <;>
    rcases propuski_chislo K1 with ⟨rfl, rfl, f0⟩ |
      ⟨D1, hD1, S1, hS1, h1, f1, f2, f3, f4, f5, d5, d6, d1, d2, d7, d8, d3, d4⟩
  · simp only [card_empty] at cD cS; omega
  · simp only [card_empty] at cD cS
    clear d3 d4 d7 d8; omega
  · simp only [card_empty] at cD cS
    have hS := abs_nonneg S0
    have hD := abs_nonneg D0
    clear c3 c4 c7 c8; omega
  · have hS := abs_nonneg S0
    have hD := abs_nonneg D0
    have pD0 := (mem_chet.mp (K0.subD hD0)).1
    have pD1 := (mem_nech.mp (K1.subD hD1)).1
    have hp : (h0 = 0 ∧ X.card = 2 ∧ X'.card = 2) ∨ (h1 = 0 ∧ Y.card = 2 ∧ Y'.card = 2) →
        (h0 + h1) % 2 = 1 := by
      rintro (⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩)
      · exact nol_chetnost ((c3 g1).2.2 g0) ((c4 g2).2.2 g0) e1 e5 f1 f5 pD0 pD1
      · exact nol_chetnost ((d3 g1).2.2 g0) ((d4 g2).2.2 g0) e1 e5 f1 f5 pD0 pD1
    obtain ⟨ha1, ha2⟩ : 1 ≤ a ∧ 1 ≤ a' := by clear c3 c4 d3 d4 c7 c8 d7 d8 hp; omega
    rcases chisla_vroz cD cS nE nG hM ha1 ha2 e2 f2 c1 c2 d1 d2 hp with
      ⟨_, _, _, _, g5, g6, _⟩ | ⟨g5, g6, _⟩
    · exact ⟨g5, g6, ha1, ha2⟩
    · exact ⟨g5, g6, ha1, ha2⟩

theorem Vid11.net_vroz (hk : 587 ≤ k) (h : Vid11 k Q α β) (ha : α % 2 = 0) (hb : β % 2 = 0)
    (hq0 : (α, β) ∉ Q) : False := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  obtain ⟨qa, hqa, qb, hqb, eA, eB, hne, hQ, hodd⟩ := h.vroz_ferzi ha hb hq0
  have hqb' : qb ∈ Q.erase qa := mem_erase.mpr ⟨hne, hqb⟩
  have hsum : ∀ f : Kletka → ℚ, ∑ q ∈ chetDiag Q, f q = ∑ q ∈ Q, f q - f qa - f qb := fun f => by
    rw [hQ, ← add_sum_erase Q f hqa, ← add_sum_erase _ f hqb']; ring
  have hsumZ : ∀ f : Kletka → ℤ, ∑ q ∈ chetDiag Q, f q = ∑ q ∈ Q, f q - f qa - f qb := fun f => by
    rw [hQ, ← add_sum_erase Q f hqa, ← add_sum_erase _ f hqb']; ring
  have hcard : (chetDiag Q).card + 1 = 2 * k := by
    rw [hQ, card_erase_of_mem hqb', card_erase_of_mem hqa, h.rasst.chislo]; omega
  -- квадраты
  have T3 : 2 * (∑ q ∈ chetDiag Q, polD q ^ 2 + ∑ q ∈ chetDiag Q, polS q ^ 2)
        = 2 * ∑ z ∈ nech k, z ^ 2 - qb.1 ^ 2 - qa.2 ^ 2 := by
    obtain ⟨-, -, s3⟩ := summy_chetDiag Q
    have X2 := h.sumX (fun z => z ^ 2)
    have Y2 := h.sumY (fun z => z ^ 2)
    have u3 := hsumZ (fun q => q.1 ^ 2)
    have u4 := hsumZ (fun q => q.2 ^ 2)
    simp only [eA] at u3
    simp only [eB] at u4
    linarith
  obtain ⟨⟨a, a', X, X', K0⟩, b, b', Y, Y', K1⟩ := h.klassy
  obtain ⟨E, hE, nE⟩ := lishnieD (Q := Q) _ (zanyaty_obyazBez K0.zanD K1.zanD)
  obtain ⟨G, hG, nG⟩ := lishnieS (Q := Q) _ (zanyaty_obyazBez K0.zanS K1.zanS)
  have cD := card_obyazBez K0.subD K1.subD
  have cS := card_obyazBez K0.subS K1.subS
  obtain ⟨hE0, hG0, a1, a1'⟩ := vroz_lishnih_net K0 K1 cD cS nE nG hcard
  obtain rfl := Multiset.card_eq_zero.mp hE0
  obtain rfl := Multiset.card_eq_zero.mp hG0
  have E2 := sum_po_liniyam hE (fun z => z ^ 2)
  have G2 := sum_po_liniyam hG (fun z => z ^ 2)
  rw [Multiset.map_zero, Multiset.sum_zero, add_zero] at E2 G2
  obtain ⟨δ0, m0, i0, uX, uX'⟩ := kray11 K0 (c := 1) ost_chet le_rfl
  obtain ⟨δ1, m1, i1, uY, uY'⟩ := kray11 K1 (c := 0) ost_nech (by norm_num)
  rw [Multiset.card_zero, add_zero] at nE nG
  -- числа
  have cX : X.card ≤ 2 := by omega
  have cX' : X'.card ≤ 2 := by omega
  have cY : Y.card ≤ 2 := by omega
  have cY' : Y'.card ≤ 2 := by omega
  have r1 : 2 * a + 2 * b = 2 * k + X.card + Y.card := by omega
  have r2 : 2 * a' + 2 * b' = 2 * k + X'.card + Y'.card := by omega
  obtain ⟨n1, n2, n3, n4⟩ : δ0 ≤ δ1 + 3 ∧ δ1 ≤ δ0 + 3 ∧ δ0 ≤ 3 ∧ δ1 ≤ 3 := by omega
  clear i0 i1 cD cS
  have r1q : 2 * (a : ℚ) + 2 * b = 2 * k + X.card + Y.card := by exact_mod_cast r1
  have r2q : 2 * (a' : ℚ) + 2 * b' = 2 * k + X'.card + Y'.card := by exact_mod_cast r2
  have n1q : (δ0 : ℚ) ≤ δ1 + 3 := by exact_mod_cast n1
  have n2q : (δ1 : ℚ) ≤ δ0 + 3 := by exact_mod_cast n2
  have n3q : (δ0 : ℚ) ≤ 3 := by exact_mod_cast n3
  have n4q : (δ1 : ℚ) ≤ 3 := by exact_mod_cast n4
  have xq : (X.card : ℚ) ≤ 2 := by exact_mod_cast cX
  have xq' : (X'.card : ℚ) ≤ 2 := by exact_mod_cast cX'
  have yq : (Y.card : ℚ) ≤ 2 := by exact_mod_cast cY
  have yq' : (Y'.card : ℚ) ≤ 2 := by exact_mod_cast cY'
  have x0 : (0 : ℚ) ≤ X.card := by positivity
  have x0' : (0 : ℚ) ≤ X'.card := by positivity
  have y0 : (0 : ℚ) ≤ Y.card := by positivity
  have y0' : (0 : ℚ) ≤ Y'.card := by positivity
  have b1 := h.rasst.doska qa hqa
  have b2 := h.rasst.doska qb hqb
  have k1 : (qb.1 : ℚ) ^ 2 ≤ 4 * (k : ℚ) ^ 2 := by exact_mod_cast kvadrat_do b2.1
  have k2 : (qa.2 : ℚ) ^ 2 ≤ 4 * (k : ℚ) ^ 2 := by exact_mod_cast kvadrat_do b1.2
  obtain ⟨p, hok, st1, st2⟩ := ocenka11 (k := k) hk (w := 6) (c0 := 5) (ρ := -2) (Rd := 5) (Rs := 5)
    (U := -2 * ((qb.1 : ℚ) ^ 2 + (qa.2 : ℚ) ^ 2))
    a1 a1' K0.subD K1.subD K0.subS K1.subS cX cY cX' cY'
    (fun z hz => ⟨by have := (uX z hz).1; push_cast at this; linarith, (uX z hz).2⟩)
    (fun z hz => ⟨by have := (uX' z hz).1; push_cast at this; linarith, (uX' z hz).2⟩)
    (fun z hz => ⟨by have := (uY z hz).1; push_cast at this; linarith, (uY z hz).2⟩)
    (fun z hz => ⟨by have := (uY' z hz).1; push_cast at this; linarith, (uY' z hz).2⟩)
    m0 m1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl le_rfl (by linarith)
    (by linarith [sq_nonneg (k : ℚ)])
    (by linarith [sq_nonneg (k : ℚ), sq_nonneg (qb.1 : ℚ), sq_nonneg (qa.2 : ℚ)])
    (by
      have q0 := congrArg (Int.cast : ℤ → ℚ) T3
      have q4 := congrArg (Int.cast : ℤ → ℚ) (sq_nech k)
      rw [E2, G2] at q0
      push_cast at q0 q4 ⊢
      linarith)
  have hp := hok.p01
  -- веса
  have we := ves11 (k := k) (by omega) (B := chetDiag Q) (p := p) (fun q hq => by
    obtain ⟨c1, c2, c3⟩ := hodd q hq
    exact ⟨(h.rasst.doska q c1).1, (h.rasst.doska q c1).2, c2, c3⟩) hp
  have hcq : ((chetDiag Q).card : ℚ) + 1 = 2 * k := by exact_mod_cast hcard
  have sX := hsum (fun q => vO k q.1)
  have sY := hsum (fun q => vO k q.2)
  have oX := sum_po_liniyam h.stolb (vO k)
  have oY := sum_po_liniyam h.strok (vO k)
  rw [Multiset.map_singleton, Multiset.sum_singleton] at oX oY
  simp only [eA] at sX
  simp only [eB] at sY
  have vx := (vO_granicy (k := k) (by omega) b2.1).2
  have vy := (vO_granicy (k := k) (by omega) b1.2).2
  have w3 := sum_po_liniyam hE (vW k p)
  have w4 := sum_po_liniyam hG (vW k (1 - p))
  rw [Multiset.map_zero, Multiset.sum_zero, add_zero] at w3 w4
  have w7 := osi_nech hk
  have e2 : ∀ x : ℚ, x / (k : ℚ) = x * (1 / k) := fun x => by ring
  rw [e2 (4/10)] at w7
  have j1 : 1 / (k : ℚ) ≤ 1/587 := one_div_le_one_div_of_le (by norm_num) hk'
  unfold aD aK ves0 popr at st1 st2
  unfold aO at w7
  unfold lam at vx vy
  clear T3 E2 G2 hE hG K0 K1 uX uX' uY uY' hsum hsumZ
  linarith

end

end Granica
