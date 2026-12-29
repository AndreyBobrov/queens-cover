import Granica.Storona11

/-!
# Вид 11, α и β нечётны: при k >= 587 невозможно
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α β : ℤ}

theorem Vid11.net_nechet (hk : 587 ≤ k) (h : Vid11 k Q α β) (ha : α % 2 = 1) (hb : β % 2 = 1) : False := by
  obtain ⟨a, b, a1, ak, bk, E, G, hE, hG, nE, eg, -, -, hsq⟩ := h.nechetnye (by omega) ha hb
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  have ca : ((k + 1 - a : ℕ) : ℚ) = k + 1 - a := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have cb : ((k - b : ℕ) : ℚ) = k - b := Nat.cast_sub bk
  have r1q : 2 * (a : ℚ) - 1 + 2 * b = 2 * k + (1 - Multiset.card E) := by
    have : 2 * (a : ℚ) + 2 * b + Multiset.card E = 2 * k + 2 := by exact_mod_cast nE
    linarith
  have r2q : 2 * ((k + 1 - a : ℕ) : ℚ) - 1 + 2 * ((k - b : ℕ) : ℚ) = 2 * k + (Multiset.card E - 1) := by
    rw [ca, cb]; linarith
  have egq : (Multiset.card E : ℚ) + Multiset.card G = 2 := by exact_mod_cast eg
  have e0 : (0 : ℚ) ≤ Multiset.card E := by positivity
  have g0 : (0 : ℚ) ≤ Multiset.card G := by positivity
  obtain ⟨p, v, hv, hpv⟩ := vybor a b
  have hp : p = 0 ∨ p = 1 := hpv.imp And.left And.left
  have hpv' : (1 - p = 0 ∧ 2 * ((k - b : ℕ) : ℚ) - (2 * ((k + 1 - a : ℕ) : ℚ) - 1) = v) ∨
      (1 - p = 1 ∧ (2 * ((k + 1 - a : ℕ) : ℚ) - 1) - 2 * ((k - b : ℕ) : ℚ) = v) := by
    rw [ca, cb]
    rcases hpv with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact Or.inr ⟨by norm_num, by linarith⟩
    · exact Or.inl ⟨by norm_num, by linarith⟩
  obtain ⟨nD, nS⟩ := na_doske h.rasst
  have bE : ∀ z ∈ E, |z| ≤ 2 * (k : ℤ) := by
    intro z hz
    have : z ∈ Q.val.map polD := by rw [hE]; exact Multiset.mem_add.mpr (Or.inr hz)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
    exact nD q hq
  have bG : ∀ z ∈ G, |z| ≤ 2 * (k : ℤ) := by
    intro z hz
    have : z ∈ Q.val.map polS := by rw [hG]; exact Multiset.mem_add.mpr (Or.inr hz)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
    exact nS q hq
  have kE := kvadrat_lishnih bE
  have kG := kvadrat_lishnih bG
  have kα := kvadrat_do h.modA
  have kβ := kvadrat_do h.modB
  have q1 := kvadraty_obyaz r1q (hpv.imp And.right And.right)
  have q2 := kvadraty_obyaz r2q (hpv'.imp And.right And.right)
  have q4 := congrArg (Int.cast : ℤ → ℚ) (sq_nech k)
  have hδ : |v - tau * k| ≤ 7 + 0 + 1/1000000 * k := by
    generalize (E.map (fun z => z ^ 2)).sum = SE at hsq kE
    generalize (G.map (fun z => z ^ 2)).sum = SG at hsq kG
    have ext0 : (0 : ℚ) ≤ ((SE + SG : ℤ) : ℚ) := by exact_mod_cast add_nonneg kE.1 kG.1
    have ext1 : ((SE + SG : ℤ) : ℚ) ≤ 8 * (k : ℚ) ^ 2 := by
      have : SE + SG ≤ 8 * (k : ℤ) ^ 2 := by
        have a1 := add_le_add kE.2 kG.2
        have a2 : ((Multiset.card E : ℤ) + Multiset.card G) * (2 * (k : ℤ)) ^ 2 = 2 * (2 * (k : ℤ)) ^ 2 := by
          congr 1; exact_mod_cast eg
        linarith
      exact_mod_cast this
    have y1 : (α : ℚ) ^ 2 ≤ 4 * (k : ℚ) ^ 2 := by exact_mod_cast kα
    have y2 : (β : ℚ) ^ 2 ≤ 4 * (k : ℚ) ^ 2 := by exact_mod_cast kβ
    have y3 := sq_nonneg (α : ℚ)
    have y4 := sq_nonneg (β : ℚ)
    have q0' := congrArg (Int.cast : ℤ → ℚ) hsq
    push_cast at q0' q1 q2 q4 ext0 ext1
    refine otklon2 (M := 2 * k + (1 - Multiset.card E)) (M' := 2 * k + (Multiset.card E - 1)) (v' := v)
      (A := 65/2) (w := 0) hk' hv le_rfl (by rw [sub_self, abs_zero]) (by norm_num) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (eq_add_of_sub_eq' rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
    have := T11 (r := 1 - Multiset.card E) (r' := Multiset.card E - 1) (A := 32)
      (Z := 2 * ((α : ℚ) ^ 2 + (β : ℚ) ^ 2) - 4 * (SE + SG)) hk'
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) rfl
    refine le_trans (le_of_eq (congrArg abs ?_)) (this.trans (by linarith))
    linarith
  obtain ⟨d1, d2⟩ := abs_le.mp hδ
  have cE : |1 - (Multiset.card E : ℚ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have cE' : |(Multiset.card E : ℚ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have st1 := storona11 (k := k) hk a1 (X := ∅) (Y := ∅) (p := p) (δ := v - tau * k)
    (G := 4 + 1/1000000 * k) (c0 := 0) r1q
    (by rcases hpv with ⟨e, f⟩ | ⟨e, f⟩
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr ⟨e, by linarith⟩)
    (by linarith) le_rfl (by linarith) (by linarith) (empty_subset _) (empty_subset _)
    (by simp) (by simp) (by simp) (by simp)
  have st2 := storona11 (k := k) hk (show 1 ≤ k + 1 - a by omega) (X := ∅) (Y := ∅) (p := 1 - p)
    (δ := v - tau * k) (G := 4 + 1/1000000 * k) (c0 := 0) r2q
    (by rcases hpv' with ⟨e, f⟩ | ⟨e, f⟩
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr ⟨e, by linarith⟩)
    (by linarith) le_rfl (by linarith) (by linarith) (empty_subset _) (empty_subset _)
    (by simp) (by simp) (by simp) (by simp)
  have j1 : 1 / (k : ℚ) ≤ 1/587 := one_div_le_one_div_of_le (by norm_num) hk'
  have pp := popravka2 (k := k) (c := 4) (c0 := 0) (by norm_num) (by linarith) rfl
  have we := ves11 (k := k) (by omega) (B := Q) (p := p) (by
    intro q hq
    obtain ⟨b1, b2⟩ := h.rasst.doska q hq
    refine ⟨b1, b2, ?_, ?_⟩
    · rcases h.x hq with e | e <;> omega
    · rcases h.y hq with e | e <;> omega) hp
  rw [h.rasst.chislo] at we
  have oX := sum_po_liniyam h.stolb (vO k)
  have oY := sum_po_liniyam h.strok (vO k)
  rw [Multiset.map_singleton, Multiset.sum_singleton] at oX oY
  have vx := (vO_granicy (k := k) (by omega) h.modA).1
  have vy := (vO_granicy (k := k) (by omega) h.modB).1
  have w3 := sum_po_liniyam hE (vW k p)
  have w4 := sum_po_liniyam hG (vW k (1 - p))
  have w5 := lishnie_min (k := k) (by omega) p bE
  have w6 := lishnie_min (k := k) (by omega) (1 - p) bG
  have w7 := osi_nech hk
  have e2 : ∀ x : ℚ, x / (k : ℚ) = x * (1 / k) := fun x => by ring
  rw [e2 (4/10)] at w7
  rw [obyazBez_pusto] at st1 st2
  simp only [card_empty, Nat.cast_zero, sub_zero] at st1 st2
  unfold aD aK ves0 at st1 st2
  unfold aO at w7
  push_cast at we
  linarith

end

end Granica
