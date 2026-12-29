import Granica.Osnova10

/-!
# Вид 10, лишний столбец нечётный: при k >= 587 невозможно
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α : ℤ}

/-- **α нечётно.** -/
theorem Vid10.net_nechet (hk : 587 ≤ k) (h : Vid10 k Q α) (ha : α % 2 = 1) : False := by
  obtain ⟨a, b, ha2, hb2, E, G, hE, hG, nE, eg, -, -, hsq⟩ := h.nechetnyj ha
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  have ca : ((2 * k - a : ℕ) : ℚ) = 2 * k - a := by rw [Nat.cast_sub ha2]; push_cast; ring
  have cb : ((2 * k - b : ℕ) : ℚ) = 2 * k - b := by rw [Nat.cast_sub hb2]; push_cast; ring
  have r1q : (a : ℚ) + b = 2 * k + (1 - Multiset.card E) := by
    have : (a : ℚ) + b + Multiset.card E = 2 * k + 1 := by exact_mod_cast nE
    linarith
  have r2q : ((2 * k - a : ℕ) : ℚ) + ((2 * k - b : ℕ) : ℚ) = 2 * k + (Multiset.card E - 1) := by
    rw [ca, cb]; linarith
  have egq : (Multiset.card E : ℚ) + Multiset.card G = 2 := by exact_mod_cast eg
  have e0 : (0 : ℚ) ≤ Multiset.card E := by positivity
  have g0 : (0 : ℚ) ≤ Multiset.card G := by positivity
  obtain ⟨p, hp, v, hv, hpv⟩ := vybor10 a b
  have hpv' : (4 - p = 1 ∧ ((2 * k - b : ℕ) : ℚ) - ((2 * k - a : ℕ) : ℚ) = v) ∨
      (4 - p = 3 ∧ ((2 * k - a : ℕ) : ℚ) - ((2 * k - b : ℕ) : ℚ) = v) := by
    rw [ca, cb]
    rcases hpv with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact Or.inr ⟨by norm_num, by linarith⟩
    · exact Or.inl ⟨by norm_num, by linarith⟩
  have kE := kvadrat_lishnih (E := E) (m := 4 * (k : ℤ)) (by
    intro z hz
    have : z ∈ Q.val.map (fun q => q.2 - q.1) := by
      rw [hE]; exact Multiset.mem_add.mpr (Or.inr hz)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
    obtain ⟨b1, b2⟩ := h.rasst.doska q hq
    rw [abs_le] at b1 b2 ⊢; omega)
  have kG := kvadrat_lishnih (E := G) (m := 4 * (k : ℤ)) (by
    intro z hz
    have : z ∈ Q.val.map (fun q => q.1 + q.2) := by
      rw [hG]; exact Multiset.mem_add.mpr (Or.inr hz)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
    obtain ⟨b1, b2⟩ := h.rasst.doska q hq
    rw [abs_le] at b1 b2 ⊢; omega)
  have kα := kvadrat_do h.modA
  rw [sum_obyaz10 (empty_subset _) (empty_subset _), sum_obyaz10 (empty_subset _) (empty_subset _)] at hsq
  simp only [sum_empty, sub_zero] at hsq
  have q1 := kvadraty10 r1q (hpv.imp And.right And.right)
  have q2 := kvadraty10 r2q (hpv'.imp And.right And.right)
  have q3 := congrArg (Int.cast : ℤ → ℚ) (sq_chet (k + 1))
  have q4 := congrArg (Int.cast : ℤ → ℚ) (sq_nech k)
  have hδ : |v - tau * k| ≤ 11 + 0 + 1/1000000 * k := by
    generalize (E.map (fun z => z ^ 2)).sum = SE at hsq kE
    generalize (G.map (fun z => z ^ 2)).sum = SG at hsq kG
    have ext0 : (0 : ℚ) ≤ ((SE + SG : ℤ) : ℚ) := by exact_mod_cast add_nonneg kE.1 kG.1
    have ext1 : ((SE + SG : ℤ) : ℚ) ≤ 32 * (k : ℚ) ^ 2 := by
      have : SE + SG ≤ 32 * (k : ℤ) ^ 2 := by
        have a1 := add_le_add kE.2 kG.2
        have a2 : ((Multiset.card E : ℤ) + Multiset.card G) * (4 * (k : ℤ)) ^ 2 = 2 * (4 * (k : ℤ)) ^ 2 := by
          congr 1; exact_mod_cast eg
        linarith
      exact_mod_cast this
    have y1 : 2 * (α : ℚ) ^ 2 ≤ 64 * (k : ℚ) ^ 2 := by
      have : (α : ℚ) ^ 2 ≤ 4 * (k : ℚ) ^ 2 := by exact_mod_cast kα
      linarith [sq_nonneg (k : ℚ)]
    have q0' := congrArg (Int.cast : ℤ → ℚ) hsq
    push_cast at q0' q1 q2 q3 q4 ext0 ext1
    refine otklon2 (M := 2 * k + (1 - Multiset.card E)) (M' := 2 * k + (Multiset.card E - 1)) (v' := v)
      (A := 81) (w := 0) hk' hv le_rfl (by rw [sub_self, abs_zero]) (by norm_num) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (eq_add_of_sub_eq' rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
    refine T10 (r := 1 - Multiset.card E) (r' := Multiset.card E - 1) (y := 0)
      (rem := 2 * (α : ℚ) ^ 2) (ext := SE + SG) hk'
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by linarith) (by linarith) le_rfl (by positivity) (by positivity) y1 ext0 ext1 ?_
    linarith
  obtain ⟨d1, d2⟩ := abs_le.mp hδ
  have st1 := storona10 (k := k) hk (X := ∅) (Y := ∅) (p := p) (δ := v - tau * k) (G := 13/2 + 1/1000000 * k)
    (c0 := 0) r1q
    (by rcases hpv with ⟨e, f⟩ | ⟨e, f⟩
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr ⟨e, by linarith⟩)
    (by
      have a1 : |1 - (Multiset.card E : ℚ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith) le_rfl (by linarith) (empty_subset _) (empty_subset _) (by simp) (by simp) (by simp) (by simp)
  have st2 := storona10 (k := k) hk (X := ∅) (Y := ∅) (p := 4 - p) (δ := v - tau * k) (G := 13/2 + 1/1000000 * k)
    (c0 := 0) r2q
    (by rcases hpv' with ⟨e, f⟩ | ⟨e, f⟩
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr ⟨e, by linarith⟩)
    (by
      have a1 : |(Multiset.card E : ℚ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith) le_rfl (by linarith) (empty_subset _) (empty_subset _) (by simp) (by simp) (by simp) (by simp)
  have j1 : 1 / (k : ℚ) ≤ 1/587 := one_div_le_one_div_of_le (by norm_num) hk'
  have pp := popravka2 (k := k) (c := 13/2) (c0 := 0) (by norm_num) (by linarith) rfl
  have we := ves10 (k := k) (by omega) (B := Q) (p := p) (by
    intro q hq
    obtain ⟨b1, b2⟩ := h.rasst.doska q hq
    refine ⟨b1, b2, ?_, h.y hq⟩
    rcases h.x hq with e | e <;> omega) hp
  rw [h.rasst.chislo] at we
  have oX := sum_po_liniyam h.stolb (vO k)
  have oY := sum_po_liniyam h.strok (vO k)
  rw [Multiset.map_singleton, Multiset.sum_singleton] at oX
  rw [Multiset.map_zero, Multiset.sum_zero, add_zero] at oY
  have vy := (vO_granicy (k := k) (by omega) h.modA).1
  have w3 := sum_po_liniyam hE (uW k p)
  have w4 := sum_po_liniyam hG (uW k (4 - p))
  have w5 := lishnie_min10 k p E
  have w6 := lishnie_min10 k (4 - p) G
  have w7 := osi_nech hk
  have w8 := osi_chet hk
  have e2 : ∀ x : ℚ, x / (k : ℚ) = x * (1 / k) := fun x => by ring
  rw [e2 (4/10)] at w7
  rw [e2 (65/100)] at w8
  simp only [card_empty, Nat.cast_zero, sub_zero] at st1 st2
  unfold aD aK ves0 at st1 st2
  unfold aO at w7 w8
  unfold lam at w8
  push_cast at we
  linarith

end

end Granica
