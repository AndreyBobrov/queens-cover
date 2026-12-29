import Granica.Ocenka11

/-!
# Вид 11, α и β чётны, на их пересечении стоит ферзь

* лишних линий не больше двух: при k >= 587 невозможно;
* лишних три: невозможно при k >= 705; лишних четыре: при k >= 845.
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α β : ℤ}

/-- Числа: сколько лишних e и насколько сдвинуты классы. -/
theorem chisla11 {δ0 δ1 x x' y y' e : ℕ} (h : 2 * δ0 + 2 * δ1 + e = 2 + x + x' + y + y')
    (i0 : (δ0 = 0 ∧ x = 0 ∧ x' = 0) ∨ (1 ≤ δ0 ∧ 1 ≤ x ∧ x ≤ 2 ∧ 1 ≤ x' ∧ x' ≤ 2))
    (i1 : (δ1 = 0 ∧ y = 0 ∧ y' = 0) ∨ (1 ≤ δ1 ∧ 1 ≤ y ∧ y ≤ 2 ∧ 1 ≤ y' ∧ y' ≤ 2)) (he : e ≤ 4) :
    2 * δ0 + e ≤ 2 * δ1 + 6 ∧ 2 * δ1 + e ≤ 2 * δ0 + 6 ∧ 2 * δ0 + e ≤ 8 ∧ 2 * δ1 + e ≤ 8 := by
  omega

/-- Последний шаг: при каком k неравенство ещё возможно. -/
theorem itog11 {e : ℕ} (hk : 587 ≤ k) (eg : e ≤ 4)
    (itog : 2002796/1000000 * (k : ℚ) + 2899/10000 * (2 - e) - 1528/10000 * e
      - (2 * popr (6 - e) (7 - e) + 8/10) * (1 / k) - 1/10000 - 2 * (k / 1000000000000) ≤ 2 * k + 9891/10000) :
    (e = 3 ∧ k < 705) ∨ (e = 4 ∧ k < 845) := by
  have ob : ∀ n : ℕ, 0 < n → n ≤ k → (n : ℚ) ≤ k ∧ 1 / (k : ℚ) ≤ 1 / n := fun n h0 hn => by
    have h1 : (n : ℚ) ≤ k := by exact_mod_cast hn
    exact ⟨h1, one_div_le_one_div_of_le (by exact_mod_cast h0) h1⟩
  obtain ⟨k1, j1⟩ := ob 587 (by norm_num) hk
  have hcase : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
  unfold popr at itog
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · exfalso; push_cast at itog k1 j1; linarith
  · exfalso; push_cast at itog k1 j1; linarith
  · exfalso; push_cast at itog k1 j1; linarith
  · left; refine ⟨rfl, ?_⟩
    by_contra hn
    obtain ⟨k2, j2⟩ := ob 705 (by norm_num) (not_lt.mp hn)
    push_cast at itog k2 j2; linarith
  · right; refine ⟨rfl, ?_⟩
    by_contra hn
    obtain ⟨k2, j2⟩ := ob 845 (by norm_num) (not_lt.mp hn)
    push_cast at itog k2 j2; linarith

theorem Vid11.net_vmeste (hk : 587 ≤ k) (h : Vid11 k Q α β) (ha : α % 2 = 0) (hb : β % 2 = 0)
    (hq0 : (α, β) ∈ Q) {a a' b b' : ℕ} {X X' Y Y' : Finset ℤ}
    (K0 : Klass chet k (k + 1) (ZanD Q) (ZanS Q) (Iskl α β) a a' X X')
    (K1 : Klass nech k k (ZanD Q) (ZanS Q) (Iskl α β) b b' Y Y') {E G : Multiset ℤ}
    (hE : Q.val.map polD = (obyazBez a X b Y).val + E)
    (hG : Q.val.map polS = (obyazBez a' X' b' Y').val + G)
    (nE : (obyazBez a X b Y).card + Multiset.card E = 2 * k + 1)
    (nG : (obyazBez a' X' b' Y').card + Multiset.card G = 2 * k + 1)
    (eg : Multiset.card E + Multiset.card G ≤ 4)
    (hsq : 2 * (∑ z ∈ obyazBez a X b Y, z ^ 2 + (E.map (· ^ 2)).sum
          + ∑ z ∈ obyazBez a' X' b' Y', z ^ 2 + (G.map (· ^ 2)).sum)
          = 2 * ∑ z ∈ nech k, z ^ 2 + α ^ 2 + β ^ 2) :
    (Multiset.card E + Multiset.card G = 3 ∧ k < 705) ∨ (Multiset.card E + Multiset.card G = 4 ∧ k < 845) := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  obtain ⟨δ0, m0, i0, uX, uX'⟩ := kray11 K0 (c := 1) ost_chet le_rfl
  obtain ⟨δ1, m1, i1, uY, uY'⟩ := kray11 K1 (c := 0) ost_nech (by norm_num)
  have cD := card_obyazBez K0.subD K1.subD
  have cS := card_obyazBez K0.subS K1.subS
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
  have hsum : ∑ z ∈ obyazBez a X b Y, z ^ 2 + ∑ z ∈ obyazBez a' X' b' Y', z ^ 2
      ≤ ∑ z ∈ nech k, z ^ 2 + 4 * (k : ℤ) ^ 2 := by linarith [kE.1, kG.1]
  -- обе центральные диагонали заняты
  have a1 : 1 ≤ a := by
    by_contra hn
    refine centr11 (b := b) (b' := b') hk (show a = 0 by omega) (show a' = k + 1 by omega) (by omega) (by omega)
      K0.subD K1.subD K0.subS K1.subS (by omega) (by omega) (by omega) (fun z hz => (uY z hz).2)
      (fun z hz => (uY' z hz).2) hsum
  have a1' : 1 ≤ a' := by
    by_contra hn
    refine centr11 (b := b') (b' := b) hk (show a' = 0 by omega) (show a = k + 1 by omega) (by omega) (by omega)
      K0.subS K1.subS K0.subD K1.subD (by omega) (by omega) (by omega) (fun z hz => (uY' z hz).2)
      (fun z hz => (uY z hz).2) (by linarith)
  -- числа
  have i0' : (δ0 = 0 ∧ X.card = 0 ∧ X'.card = 0) ∨
      (1 ≤ δ0 ∧ 1 ≤ X.card ∧ X.card ≤ 2 ∧ 1 ≤ X'.card ∧ X'.card ≤ 2) := by omega
  have i1' : (δ1 = 0 ∧ Y.card = 0 ∧ Y'.card = 0) ∨
      (1 ≤ δ1 ∧ 1 ≤ Y.card ∧ Y.card ≤ 2 ∧ 1 ≤ Y'.card ∧ Y'.card ≤ 2) := by omega
  have cX : X.card ≤ 2 := by omega
  have cX' : X'.card ≤ 2 := by omega
  have cY : Y.card ≤ 2 := by omega
  have cY' : Y'.card ≤ 2 := by omega
  have r1 : 2 * a + 2 * b + Multiset.card E = 2 * k + 2 + X.card + Y.card := by omega
  have r2 : 2 * a' + 2 * b' + Multiset.card G = 2 * k + 2 + X'.card + Y'.card := by omega
  obtain ⟨n1, n2, n3, n4⟩ := chisla11 (e := Multiset.card E + Multiset.card G)
    (show 2 * δ0 + 2 * δ1 + (Multiset.card E + Multiset.card G)
      = 2 + X.card + X'.card + Y.card + Y'.card by omega) i0' i1' eg
  clear i0 i1 i0' i1' cD cS
  obtain ⟨e, he⟩ : ∃ e, Multiset.card E + Multiset.card G = e := ⟨_, rfl⟩
  rw [he] at eg n1 n2 n3 n4 ⊢
  have r1q : 2 * (a : ℚ) + 2 * b + Multiset.card E = 2 * k + 2 + X.card + Y.card := by exact_mod_cast r1
  have r2q : 2 * (a' : ℚ) + 2 * b' + Multiset.card G = 2 * k + 2 + X'.card + Y'.card := by exact_mod_cast r2
  have heq : (Multiset.card E : ℚ) + Multiset.card G = e := by exact_mod_cast he
  have egq : (e : ℚ) ≤ 4 := by exact_mod_cast eg
  have n1q : 2 * (δ0 : ℚ) + e ≤ 2 * δ1 + 6 := by exact_mod_cast n1
  have n2q : 2 * (δ1 : ℚ) + e ≤ 2 * δ0 + 6 := by exact_mod_cast n2
  have n3q : 2 * (δ0 : ℚ) + e ≤ 8 := by exact_mod_cast n3
  have n4q : 2 * (δ1 : ℚ) + e ≤ 8 := by exact_mod_cast n4
  have e0 : (0 : ℚ) ≤ Multiset.card E := by positivity
  have g0 : (0 : ℚ) ≤ Multiset.card G := by positivity
  have xq : (X.card : ℚ) ≤ 2 := by exact_mod_cast cX
  have xq' : (X'.card : ℚ) ≤ 2 := by exact_mod_cast cX'
  have yq : (Y.card : ℚ) ≤ 2 := by exact_mod_cast cY
  have yq' : (Y'.card : ℚ) ≤ 2 := by exact_mod_cast cY'
  have x0 : (0 : ℚ) ≤ X.card := by positivity
  have x0' : (0 : ℚ) ≤ X'.card := by positivity
  have y0 : (0 : ℚ) ≤ Y.card := by positivity
  have y0' : (0 : ℚ) ≤ Y'.card := by positivity
  -- вес обязательных линий
  obtain ⟨p, hp, st1, st2⟩ := ocenka11 (k := k) hk (w := 6 - e) (c0 := 7 - e)
    (ρ := 2 - e)
    (U := 2 * ((α : ℚ) ^ 2 + (β : ℚ) ^ 2) - 4 * (((E.map (· ^ 2)).sum + (G.map (· ^ 2)).sum : ℤ) : ℚ))
    a1 a1' K0.subD K1.subD K0.subS K1.subS cX cY cX' cY'
    (fun z hz => ⟨by have := (uX z hz).1; push_cast at this; linarith, (uX z hz).2⟩)
    (fun z hz => ⟨by have := (uX' z hz).1; push_cast at this; linarith, (uX' z hz).2⟩)
    (fun z hz => ⟨by have := (uY z hz).1; push_cast at this; linarith, (uY z hz).2⟩)
    (fun z hz => ⟨by have := (uY' z hz).1; push_cast at this; linarith, (uY' z hz).2⟩)
    m0 m1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
    (by
      have b1 : (((E.map (· ^ 2)).sum + (G.map (· ^ 2)).sum : ℤ) : ℚ) ≤ e * (4 * (k : ℚ) ^ 2) := by
        have : (E.map (· ^ 2)).sum + (G.map (· ^ 2)).sum ≤ (e : ℤ) * (4 * (k : ℤ) ^ 2) := by
          rw [← he]; push_cast; linarith [kE.2, kG.2]
        exact_mod_cast this
      have b2 := mul_le_mul_of_nonneg_right egq (sq_nonneg (k : ℚ))
      linarith [sq_nonneg (α : ℚ), sq_nonneg (β : ℚ)])
    (by
      have b1 : (0 : ℚ) ≤ (((E.map (· ^ 2)).sum + (G.map (· ^ 2)).sum : ℤ) : ℚ) := by
        exact_mod_cast add_nonneg kE.1 kG.1
      have b2 := mul_le_mul_of_nonneg_right egq (sq_nonneg (k : ℚ))
      have b3 : (α : ℚ) ^ 2 ≤ 4 * (k : ℚ) ^ 2 := by exact_mod_cast kα
      have b4 : (β : ℚ) ^ 2 ≤ 4 * (k : ℚ) ^ 2 := by exact_mod_cast kβ
      linarith)
    (by
      have q0 := congrArg (Int.cast : ℤ → ℚ) hsq
      have q4 := congrArg (Int.cast : ℤ → ℚ) (sq_nech k)
      generalize (E.map (· ^ 2)).sum = SE at q0 ⊢
      generalize (G.map (· ^ 2)).sum = SG at q0 ⊢
      push_cast at q0 q4 ⊢
      linarith)
  -- ферзь на пересечении α и β не участвует
  obtain ⟨qa, _, _, hunA⟩ := h.ferzA ha
  obtain ⟨qb, _, _, hunB⟩ := h.ferzB hb
  have eA := hunA _ hq0 ha
  have eB := hunB _ hq0 hb
  have we := ves11 (k := k) (by omega) (B := Q.erase (α, β)) (p := p) (by
    intro q hq
    obtain ⟨hne, hq'⟩ := mem_erase.mp hq
    obtain ⟨b1, b2⟩ := h.rasst.doska q hq'
    refine ⟨b1, b2, ?_, ?_⟩
    · by_contra ho
      exact hne ((hunA q hq' (by omega)).trans eA.symm)
    · by_contra ho
      exact hne ((hunB q hq' (by omega)).trans eB.symm)) hp
  rw [card_erase_of_mem hq0, h.rasst.chislo, Nat.add_sub_cancel] at we
  have sX := add_sum_erase Q (fun q => vO k q.1) hq0
  have sY := add_sum_erase Q (fun q => vO k q.2) hq0
  have sD := add_sum_erase Q (fun q => vW k p (polD q)) hq0
  have sS := add_sum_erase Q (fun q => vW k (1 - p) (polS q)) hq0
  have ug : vW k p (polD (α, β)) + vW k (1 - p) (polS (α, β)) ≤ 9891/10000 := by
    have c1 := nD _ hq0
    have c2 := nS _ hq0
    have c3 := vK_max (k := k) (by omega) c1
    have c4 := vD_max (k := k) (by omega) c1
    have c5 := vK_max (k := k) (by omega) c2
    have c6 := vD_max (k := k) (by omega) c2
    have c7 : polD (α, β) % 2 = polS (α, β) % 2 := by unfold polD polS; dsimp only; omega
    unfold vW; rw [c7]
    rcases hp with rfl | rfl <;> rcases Int.emod_two_eq_zero_or_one (polS (α, β)) with f | f <;> rw [f] <;>
      norm_num <;> linarith
  have oX := sum_po_liniyam h.stolb (vO k)
  have oY := sum_po_liniyam h.strok (vO k)
  rw [Multiset.map_singleton, Multiset.sum_singleton] at oX oY
  have w3 := sum_po_liniyam hE (vW k p)
  have w4 := sum_po_liniyam hG (vW k (1 - p))
  have w5 := lishnie_min (k := k) (by omega) p bE
  have w6 := lishnie_min (k := k) (by omega) (1 - p) bG
  have w7 := osi_nech hk
  have e2 : ∀ x : ℚ, x / (k : ℚ) = x * (1 / k) := fun x => by ring
  rw [e2 (4/10)] at w7
  unfold aD aK ves0 at st1 st2
  unfold aO at w7
  push_cast at we
  dsimp only at sX sY
  have itog : 2002796/1000000 * (k : ℚ) + 2899/10000 * (2 - e) - 1528/10000 * e
      - (2 * popr (6 - e) (7 - e) + 8/10) * (1 / k) - 1/10000 - 2 * (k / 1000000000000) ≤ 2 * k + 9891/10000 := by
    linarith
  clear st1 st2 we sX sY sD sS oX oY w3 w4 w5 w6 w7 ug
  exact itog11 hk eg itog

end

end Granica
