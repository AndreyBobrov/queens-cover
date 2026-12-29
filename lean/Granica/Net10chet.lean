import Granica.Osnova10

/-!
# Вид 10, лишний столбец чётный: при k >= 587 невозможно
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α : ℤ}

/-- **α чётно.** -/
theorem Vid10.net_chet (hk : 587 ≤ k) (h : Vid10 k Q α) (ha : α % 2 = 0) : False := by
  obtain ⟨q0, hq0, hA, hy0, a, a', X, X', b, b', Y, Y', K0, K1, E, G, hE, hG, nE, nG, eg, -, -, -, hsq⟩ :=
    h.chetnyj ha
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  obtain ⟨δ1, m1, i1, uX, uX'⟩ := kray10 (Or.inl rfl) K0
  obtain ⟨δ3, m3, i3, uY, uY'⟩ := kray10 (Or.inr rfl) K1
  have cD := card_obyaz10 K0.subD K1.subD
  have cS := card_obyaz10 K0.subS K1.subS
  -- числа
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ : δ1 ≤ 3 ∧ δ3 ≤ 3 ∧ δ1 ≤ δ3 + 2 ∧ δ3 ≤ δ1 + 2 ∧ X.card ≤ 1 ∧
      X'.card ≤ 1 ∧ Y.card ≤ 1 ∧ Y'.card ≤ 1 := by omega
  have r1 : a + b + Multiset.card E = 2 * k + X.card + Y.card := by omega
  have r2 : a' + b' + Multiset.card G = 2 * k + X'.card + Y'.card := by omega
  have r1q : (a : ℚ) + b = 2 * k + (X.card + Y.card - Multiset.card E) := by
    have : (a : ℚ) + b + Multiset.card E = 2 * k + X.card + Y.card := by exact_mod_cast r1
    linarith
  have r2q : (a' : ℚ) + b' = 2 * k + (X'.card + Y'.card - Multiset.card G) := by
    have : (a' : ℚ) + b' + Multiset.card G = 2 * k + X'.card + Y'.card := by exact_mod_cast r2
    linarith
  have egq : (Multiset.card E : ℚ) + Multiset.card G ≤ 2 := by exact_mod_cast eg
  have e0 : (0 : ℚ) ≤ Multiset.card E := by positivity
  have g0 : (0 : ℚ) ≤ Multiset.card G := by positivity
  have xq : (X.card : ℚ) ≤ 1 := by exact_mod_cast n5
  have xq' : (X'.card : ℚ) ≤ 1 := by exact_mod_cast n6
  have yq : (Y.card : ℚ) ≤ 1 := by exact_mod_cast n7
  have yq' : (Y'.card : ℚ) ≤ 1 := by exact_mod_cast n8
  have x0 : (0 : ℚ) ≤ X.card := by positivity
  have x0' : (0 : ℚ) ≤ X'.card := by positivity
  have y0 : (0 : ℚ) ≤ Y.card := by positivity
  have y0' : (0 : ℚ) ≤ Y'.card := by positivity
  -- разности классов
  obtain ⟨p, hp, v, hv, hpv⟩ := vybor10 a b
  obtain ⟨v', hpv', hvv⟩ : ∃ v' : ℚ, ((4 - p = 1 ∧ (b' : ℚ) - a' = v') ∨ (4 - p = 3 ∧ (a' : ℚ) - b' = v')) ∧
      |v' - v| ≤ 2 := by
    have m1q : (a : ℚ) + a' = 2 * k + δ1 := by exact_mod_cast m1
    have m3q : (b : ℚ) + b' = 2 * k + δ3 := by exact_mod_cast m3
    have n3q : (δ1 : ℚ) ≤ δ3 + 2 := by exact_mod_cast n3
    have n4q : (δ3 : ℚ) ≤ δ1 + 2 := by exact_mod_cast n4
    rcases hpv with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact ⟨_, Or.inr ⟨by norm_num, rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨_, Or.inl ⟨by norm_num, rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  -- квадраты
  have kE := kvadrat_lishnih (E := E) (m := 4 * (k : ℤ)) (by
    intro z hz
    have : z ∈ (Q.erase q0).val.map (fun q => q.2 - q.1) := by
      rw [hE]; exact Multiset.mem_add.mpr (Or.inr hz)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
    obtain ⟨b1, b2⟩ := h.rasst.doska q (mem_of_mem_erase hq)
    rw [abs_le] at b1 b2 ⊢; omega)
  have kG := kvadrat_lishnih (E := G) (m := 4 * (k : ℤ)) (by
    intro z hz
    have : z ∈ (Q.erase q0).val.map (fun q => q.1 + q.2) := by
      rw [hG]; exact Multiset.mem_add.mpr (Or.inr hz)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
    obtain ⟨b1, b2⟩ := h.rasst.doska q (mem_of_mem_erase hq)
    rw [abs_le] at b1 b2 ⊢; omega)
  have kX := kvadrat_odnoj n5 fun z hz => (uX z hz).2
  have kX' := kvadrat_odnoj n6 fun z hz => (uX' z hz).2
  have kY := kvadrat_odnoj n7 fun z hz => (uY z hz).2
  have kY' := kvadrat_odnoj n8 fun z hz => (uY' z hz).2
  have ky := kvadrat_do (h.rasst.doska q0 hq0).2
  rw [sum_obyaz10 K0.subD K1.subD, sum_obyaz10 K0.subS K1.subS] at hsq
  have q1 := kvadraty10 r1q (hpv.imp And.right And.right)
  have q2 := kvadraty10 r2q (hpv'.imp And.right And.right)
  have q3 := congrArg (Int.cast : ℤ → ℚ) (sq_chet (k + 1))
  have q4 := congrArg (Int.cast : ℤ → ℚ) (sq_nech k)
  have hδ : |v - tau * k| ≤ 11 + 2 + 1/1000000 * k := by
    generalize (E.map (fun z => z ^ 2)).sum = SE at hsq kE
    generalize (G.map (fun z => z ^ 2)).sum = SG at hsq kG
    generalize ∑ z ∈ X, z ^ 2 = SX at hsq kX
    generalize ∑ z ∈ X', z ^ 2 = SX' at hsq kX'
    generalize ∑ z ∈ Y, z ^ 2 = SY at hsq kY
    generalize ∑ z ∈ Y', z ^ 2 = SY' at hsq kY'
    have ext0 : (0 : ℚ) ≤ ((SE + SG : ℤ) : ℚ) := by exact_mod_cast add_nonneg kE.1 kG.1
    have ext1 : ((SE + SG : ℤ) : ℚ) ≤ 32 * (k : ℚ) ^ 2 := by
      have : SE + SG ≤ 32 * (k : ℤ) ^ 2 := by
        have a1 := add_le_add kE.2 kG.2
        have a2 : ((Multiset.card E : ℤ) + Multiset.card G) * (4 * (k : ℤ)) ^ 2 ≤ 2 * (4 * (k : ℤ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast eg) (sq_nonneg _)
        linarith
      exact_mod_cast this
    have rem0 : (0 : ℚ) ≤ ((SX + SX' + SY + SY' : ℤ) : ℚ) := by
      exact_mod_cast (by linarith [kX.1, kX'.1, kY.1, kY'.1] : (0 : ℤ) ≤ SX + SX' + SY + SY')
    have rem1 : ((SX + SX' + SY + SY' : ℤ) : ℚ) ≤ 64 * (k : ℚ) ^ 2 := by
      exact_mod_cast (by linarith [kX.2, kX'.2, kY.2, kY'.2] : SX + SX' + SY + SY' ≤ 64 * (k : ℤ) ^ 2)
    have y1 : 2 * (q0.2 : ℚ) ^ 2 ≤ 8 * (k : ℚ) ^ 2 := by
      have : (q0.2 : ℚ) ^ 2 ≤ 4 * (k : ℚ) ^ 2 := by exact_mod_cast ky
      linarith
    have q0' := congrArg (Int.cast : ℤ → ℚ) hsq
    push_cast at q0' q1 q2 q3 q4 ext0 ext1 rem0 rem1
    refine otklon2 (M := 2 * k + (X.card + Y.card - Multiset.card E))
      (M' := 2 * k + (X'.card + Y'.card - Multiset.card G)) (v' := v') (A := 81) (w := 2)
      hk' hv (by norm_num) hvv (by norm_num) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (eq_add_of_sub_eq' rfl) ?_ (by norm_num) (by norm_num) (by norm_num)
    refine T10 (r := X.card + Y.card - Multiset.card E) (r' := X'.card + Y'.card - Multiset.card G)
      (y := 2 * (q0.2 : ℚ) ^ 2) (rem := SX + SX' + SY + SY') (ext := SE + SG) hk'
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by linarith) (by linarith) (by positivity) y1 rem0 rem1 ext0 ext1 ?_
    linarith
  -- веса
  obtain ⟨d1, d2⟩ := abs_le.mp hδ
  obtain ⟨w1, w2⟩ := abs_le.mp hvv
  have near : ∀ {Z : Finset ℤ} {m δ : ℕ}, δ ≤ 3 →
      (∀ z ∈ Z, 2 * (m : ℤ) + 1 ≤ |z| + 2 * δ ∧ |z| ≤ 4 * (k : ℤ)) →
      ∀ z ∈ Z, (m : ℚ) - 5/2 ≤ mo z / 2 := by
    intro Z m δ hδ3 hZ z hz
    have a1 := (hZ z hz).1
    have a2 : 2 * (m : ℚ) + 1 ≤ mo z + 2 * δ := by unfold mo; exact_mod_cast a1
    have a3 : (δ : ℚ) ≤ 3 := by exact_mod_cast hδ3
    linarith
  have st1 := storona10 (k := k) hk (p := p) (δ := v - tau * k) (G := 17/2 + 1/1000000 * k) (c0 := 5/2) r1q
    (by rcases hpv with ⟨e, f⟩ | ⟨e, f⟩
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr ⟨e, by linarith⟩)
    (by
      have a1 : |(X.card : ℚ) + Y.card - Multiset.card E| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith) (by norm_num) (by linarith) K0.subD K1.subD (by omega) (by omega) (near n1 uX) (near n2 uY)
  have st2 := storona10 (k := k) hk (p := 4 - p) (δ := v' - tau * k) (G := 17/2 + 1/1000000 * k) (c0 := 5/2) r2q
    (by rcases hpv' with ⟨e, f⟩ | ⟨e, f⟩
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr ⟨e, by linarith⟩)
    (by
      have a1 : |(X'.card : ℚ) + Y'.card - Multiset.card G| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have a2 : |v' - tau * k| ≤ 15 + 1/1000000 * k := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith) (by norm_num) (by linarith) K0.subS K1.subS (by omega) (by omega) (near n1 uX') (near n2 uY')
  have j1 : 1 / (k : ℚ) ≤ 1/587 := one_div_le_one_div_of_le (by norm_num) hk'
  have pp := popravka2 (k := k) (c := 17/2) (c0 := 5/2) (by norm_num) (by linarith) rfl
  have we := ves10 (k := k) (by omega) (B := Q.erase q0) (p := p) (by
    intro q hq
    obtain ⟨hne, hq'⟩ := mem_erase.mp hq
    obtain ⟨b1, b2⟩ := h.rasst.doska q hq'
    refine ⟨b1, b2, ?_, h.y hq'⟩
    -- нечётный столбец: на чётном столбце стоит только q0
    by_contra ho
    have hq1 : q.1 = α := (h.x hq').resolve_left ho
    have cnt := h.sumX (fun z => if z % 2 = 0 then 1 else 0)
    rw [sum_eq_zero (s := nech k) (fun z hz => by
      have := (mem_nech.mp hz).1; exact ite_eq_right (by omega)), ite_eq_left ha, zero_add] at cnt
    have two : ∑ q ∈ ({q, q0} : Finset Kletka), (if q.1 % 2 = 0 then (1 : ℤ) else 0)
        ≤ ∑ q ∈ Q, (if q.1 % 2 = 0 then (1 : ℤ) else 0) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by split_ifs <;> norm_num)
      intro z hz; rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hq'
      · exact hq0
    rw [sum_pair hne, hq1, hA, ite_eq_left ha] at two
    omega) hp
  rw [card_erase_of_mem hq0, h.rasst.chislo, Nat.add_sub_cancel] at we
  have sX := add_sum_erase Q (fun q => vO k q.1) hq0
  have sY := add_sum_erase Q (fun q => vO k q.2) hq0
  have oX := sum_po_liniyam h.stolb (vO k)
  have oY := sum_po_liniyam h.strok (vO k)
  rw [Multiset.map_singleton, Multiset.sum_singleton] at oX
  rw [Multiset.map_zero, Multiset.sum_zero, add_zero] at oY
  have vy := (vO_granicy (k := k) (by omega) (h.rasst.doska q0 hq0).2).2
  have w3 := sum_po_liniyam hE (uW k p)
  have w4 := sum_po_liniyam hG (uW k (4 - p))
  have w5 := lishnie_min10 k p E
  have w6 := lishnie_min10 k (4 - p) G
  have w7 := osi_nech hk
  have w8 := osi_chet hk
  have e2 : ∀ x : ℚ, x / (k : ℚ) = x * (1 / k) := fun x => by ring
  rw [e2 (4/10)] at w7
  rw [e2 (65/100)] at w8
  simp only [hA] at sX
  unfold aD aK ves0 at st1 st2
  unfold aO at w7 w8
  unfold lam at w8 vy
  push_cast at we
  linarith

end

end Granica
