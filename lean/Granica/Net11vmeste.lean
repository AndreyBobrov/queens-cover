import Granica.Ocenka11

/-!
# Вид 11, α и β чётны, на их пересечении стоит ферзь

* `Vmeste.osnova`: основное неравенство для весов;
* `Vmeste.net_vmeste`: при k >= 587 лишних линий три или четыре.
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
      - (2 * popr 5 (6 - e) (7 - e) + 8/10) * (1 / k) - 1/10000 - 2 * (k / 1000000000000) ≤ 2 * k + 9891/10000) :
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

/-- Данные случая «ферзь на пересечении α и β» (из `Vid11.chetnye_vmeste`). -/
structure Vmeste (k : ℕ) (Q : Finset Kletka) (α β : ℤ) (a a' b b' : ℕ) (X X' Y Y' : Finset ℤ)
    (E G : Multiset ℤ) : Prop where
  vid : Vid11 k Q α β
  cha : α % 2 = 0
  chb : β % 2 = 0
  ferz : (α, β) ∈ Q
  K0 : Klass chet k (k + 1) (ZanD Q) (ZanS Q) (Iskl α β) a a' X X'
  K1 : Klass nech k k (ZanD Q) (ZanS Q) (Iskl α β) b b' Y Y'
  hE : Q.val.map polD = (obyazBez a X b Y).val + E
  hG : Q.val.map polS = (obyazBez a' X' b' Y').val + G
  nE : (obyazBez a X b Y).card + Multiset.card E = 2 * k + 1
  nG : (obyazBez a' X' b' Y').card + Multiset.card G = 2 * k + 1
  eg : Multiset.card E + Multiset.card G ≤ 4
  sE : 2 * (∑ z ∈ obyazBez a X b Y, z + E.sum) = β - α
  sG : 2 * (∑ z ∈ obyazBez a' X' b' Y', z + G.sum) = α + β
  sq : 2 * (∑ z ∈ obyazBez a X b Y, z ^ 2 + (E.map (· ^ 2)).sum
      + ∑ z ∈ obyazBez a' X' b' Y', z ^ 2 + (G.map (· ^ 2)).sum) = 2 * ∑ z ∈ nech k, z ^ 2 + α ^ 2 + β ^ 2

section
variable {a a' b b' : ℕ} {X X' Y Y' : Finset ℤ} {E G : Multiset ℤ}

theorem Vmeste.bE (V : Vmeste k Q α β a a' b b' X X' Y Y' E G) : ∀ z ∈ E, |z| ≤ 2 * (k : ℤ) := by
  intro z hz
  have : z ∈ Q.val.map polD := by rw [V.hE]; exact Multiset.mem_add.mpr (Or.inr hz)
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
  exact (na_doske V.vid.rasst).1 q hq

theorem Vmeste.bG (V : Vmeste k Q α β a a' b b' X X' Y Y' E G) : ∀ z ∈ G, |z| ≤ 2 * (k : ℤ) := by
  intro z hz
  have : z ∈ Q.val.map polS := by rw [V.hG]; exact Multiset.mem_add.mpr (Or.inr hz)
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
  exact (na_doske V.vid.rasst).2 q hq

/-- Числа про классы: сдвиги δ0, δ1 и число вынутых линий. -/
structure Chisla (k a a' b b' δ0 δ1 : ℕ) (X X' Y Y' : Finset ℤ) (E G : Multiset ℤ) : Prop where
  a1 : 1 ≤ a
  a1' : 1 ≤ a'
  m0 : a + a' = k + 1 + δ0
  m1 : b + b' = k + δ1
  i0 : (δ0 = 0 ∧ X.card = 0 ∧ X'.card = 0) ∨ (1 ≤ δ0 ∧ 1 ≤ X.card ∧ X.card ≤ 2 ∧ 1 ≤ X'.card ∧ X'.card ≤ 2)
  i1 : (δ1 = 0 ∧ Y.card = 0 ∧ Y'.card = 0) ∨ (1 ≤ δ1 ∧ 1 ≤ Y.card ∧ Y.card ≤ 2 ∧ 1 ≤ Y'.card ∧ Y'.card ≤ 2)
  r1 : 2 * a + 2 * b + Multiset.card E = 2 * k + 2 + X.card + Y.card
  r2 : 2 * a' + 2 * b' + Multiset.card G = 2 * k + 2 + X'.card + Y'.card
  uX : ∀ z ∈ X, 2 * (a : ℤ) ≤ |z| + 2 * δ0 ∧ |z| ≤ 2 * (k : ℤ)
  uX' : ∀ z ∈ X', 2 * (a' : ℤ) ≤ |z| + 2 * δ0 ∧ |z| ≤ 2 * (k : ℤ)
  uY : ∀ z ∈ Y, 2 * (b : ℤ) + 1 ≤ |z| + 2 * δ1 ∧ |z| ≤ 2 * (k : ℤ)
  uY' : ∀ z ∈ Y', 2 * (b' : ℤ) + 1 ≤ |z| + 2 * δ1 ∧ |z| ≤ 2 * (k : ℤ)

theorem Vmeste.chisla (hk : 587 ≤ k) (V : Vmeste k Q α β a a' b b' X X' Y Y' E G) :
    ∃ δ0 δ1, Chisla k a a' b b' δ0 δ1 X X' Y Y' E G := by
  obtain ⟨δ0, m0, i0, uX, uX'⟩ := kray11 V.K0 (c := 1) ost_chet le_rfl
  obtain ⟨δ1, m1, i1, uY, uY'⟩ := kray11 V.K1 (c := 0) ost_nech (by norm_num)
  have cD := card_obyazBez V.K0.subD V.K1.subD
  have cS := card_obyazBez V.K0.subS V.K1.subS
  have nE := V.nE
  have nG := V.nG
  have kE := kvadrat_lishnih V.bE
  have kG := kvadrat_lishnih V.bG
  have kα := kvadrat_do V.vid.modA
  have kβ := kvadrat_do V.vid.modB
  have hsum : ∑ z ∈ obyazBez a X b Y, z ^ 2 + ∑ z ∈ obyazBez a' X' b' Y', z ^ 2
      ≤ ∑ z ∈ nech k, z ^ 2 + 4 * (k : ℤ) ^ 2 := by linarith [kE.1, kG.1, V.sq]
  have a1 : 1 ≤ a := by
    by_contra hn
    refine centr11 (b := b) (b' := b') hk (show a = 0 by omega) (show a' = k + 1 by omega) (by omega) (by omega)
      V.K0.subD V.K1.subD V.K0.subS V.K1.subS (by omega) (by omega) (by omega) (fun z hz => (uY z hz).2)
      (fun z hz => (uY' z hz).2) hsum
  have a1' : 1 ≤ a' := by
    by_contra hn
    refine centr11 (b := b') (b' := b) hk (show a' = 0 by omega) (show a = k + 1 by omega) (by omega) (by omega)
      V.K0.subS V.K1.subS V.K0.subD V.K1.subD (by omega) (by omega) (by omega) (fun z hz => (uY' z hz).2)
      (fun z hz => (uY z hz).2) (by linarith)
  exact ⟨δ0, δ1, ⟨a1, a1', m0, m1, by omega, by omega, by omega, by omega,
    fun z hz => ⟨by have := (uX z hz).1; push_cast at this; linarith, (uX z hz).2⟩,
    fun z hz => ⟨by have := (uX' z hz).1; push_cast at this; linarith, (uX' z hz).2⟩,
    fun z hz => ⟨by have := (uY z hz).1; push_cast at this; linarith, (uY z hz).2⟩,
    fun z hz => ⟨by have := (uY' z hz).1; push_cast at this; linarith, (uY' z hz).2⟩⟩⟩

/-- **Основное неравенство** с настоящими весами лишних линий и ферзя на пересечении. -/
theorem Vmeste.osnova (hk : 587 ≤ k) (V : Vmeste k Q α β a a' b b' X X' Y Y' E G) {δ0 δ1 : ℕ}
    (C : Chisla k a a' b b' δ0 δ1 X X' Y Y' E G) {w c0 Rd Rs : ℚ}
    (w1 : 2 * (δ0 : ℚ) - 2 * δ1 ≤ w) (w2 : 2 * (δ1 : ℚ) - 2 * δ0 ≤ w) (w3 : w ≤ 6)
    (d0 : 2 * (δ0 : ℚ) - 1 ≤ c0) (d1 : 2 * (δ1 : ℚ) - 1 ≤ c0) (c00 : 0 ≤ c0) (c7 : c0 ≤ 7)
    (R1 : Rd ≤ 5) (R2 : Rs ≤ 5)
    (r1 : |1 + (X.card : ℚ) + Y.card - Multiset.card E| ≤ Rd)
    (r2 : |1 + (X'.card : ℚ) + Y'.card - Multiset.card G| ≤ Rs) :
    ∃ p : ℤ, Okno k w a b a' b' p ∧
      2002796/1000000 * (k : ℚ) + 2899/10000 * (2 - (Multiset.card E + Multiset.card G))
        + ((E.map (vW k p)).sum + (G.map (vW k (1 - p))).sum)
        - (popr Rd w c0 + popr Rs w c0 + 8/10) * (1 / k) - 1/10000 - 2 * (k / 1000000000000)
      ≤ 2 * k + (vW k p (polD (α, β)) + vW k (1 - p) (polS (α, β))) := by
  obtain ⟨a1, a1', m0, m1, i0, i1, n1, n2, uX, uX', uY, uY'⟩ := C
  have h := V.vid
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  have kE := kvadrat_lishnih V.bE
  have kG := kvadrat_lishnih V.bG
  have kα := kvadrat_do h.modA
  have kβ := kvadrat_do h.modB
  have eg := V.eg
  have n1q : 2 * (a : ℚ) + 2 * b + Multiset.card E = 2 * k + 2 + X.card + Y.card := by exact_mod_cast n1
  have n2q : 2 * (a' : ℚ) + 2 * b' + Multiset.card G = 2 * k + 2 + X'.card + Y'.card := by exact_mod_cast n2
  have egq : (Multiset.card E : ℚ) + Multiset.card G ≤ 4 := by exact_mod_cast eg
  have eg0 : (0 : ℚ) ≤ (Multiset.card E : ℚ) + Multiset.card G := by positivity
  obtain ⟨p, hok, st1, st2⟩ := ocenka11 (k := k) hk (w := w) (c0 := c0) (Rd := Rd) (Rs := Rs)
    (ρ := 2 - (Multiset.card E + Multiset.card G))
    (U := 2 * ((α : ℚ) ^ 2 + (β : ℚ) ^ 2) - 4 * (((E.map (· ^ 2)).sum + (G.map (· ^ 2)).sum : ℤ) : ℚ))
    a1 a1' V.K0.subD V.K1.subD V.K0.subS V.K1.subS (by omega) (by omega) (by omega) (by omega)
    uX uX' uY uY' m0 m1 w1 w2 w3 d0 d1 c00 c7
    (by refine le_trans (le_of_eq (congrArg abs ?_)) r1; linarith)
    (by refine le_trans (le_of_eq (congrArg abs ?_)) r2; linarith) R1 R2 (by linarith)
    (by
      have b1 : (((E.map (· ^ 2)).sum + (G.map (· ^ 2)).sum : ℤ) : ℚ)
          ≤ ((Multiset.card E : ℚ) + Multiset.card G) * (4 * (k : ℚ) ^ 2) := by
        have : (E.map (· ^ 2)).sum + (G.map (· ^ 2)).sum
            ≤ ((Multiset.card E : ℤ) + Multiset.card G) * (4 * (k : ℤ) ^ 2) := by linarith [kE.2, kG.2]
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
      have q0 := congrArg (Int.cast : ℤ → ℚ) V.sq
      have q4 := congrArg (Int.cast : ℤ → ℚ) (sq_nech k)
      generalize (E.map (· ^ 2)).sum = SE at q0 ⊢
      generalize (G.map (· ^ 2)).sum = SG at q0 ⊢
      push_cast at q0 q4 ⊢
      linarith)
  refine ⟨p, hok, ?_⟩
  -- ферзь на пересечении α и β учитывается отдельно
  obtain ⟨qa, _, _, hunA⟩ := h.ferzA V.cha
  obtain ⟨qb, _, _, hunB⟩ := h.ferzB V.chb
  have hq0 := V.ferz
  have eA := hunA _ hq0 V.cha
  have eB := hunB _ hq0 V.chb
  have we := ves11 (k := k) (by omega) (B := Q.erase (α, β)) (p := p) (by
    intro q hq
    obtain ⟨hne, hq'⟩ := mem_erase.mp hq
    obtain ⟨b1, b2⟩ := h.rasst.doska q hq'
    refine ⟨b1, b2, ?_, ?_⟩
    · by_contra ho
      exact hne ((hunA q hq' (by omega)).trans eA.symm)
    · by_contra ho
      exact hne ((hunB q hq' (by omega)).trans eB.symm)) hok.p01
  rw [card_erase_of_mem hq0, h.rasst.chislo, Nat.add_sub_cancel] at we
  have sX := add_sum_erase Q (fun q => vO k q.1) hq0
  have sY := add_sum_erase Q (fun q => vO k q.2) hq0
  have sD := add_sum_erase Q (fun q => vW k p (polD q)) hq0
  have sS := add_sum_erase Q (fun q => vW k (1 - p) (polS q)) hq0
  have oX := sum_po_liniyam h.stolb (vO k)
  have oY := sum_po_liniyam h.strok (vO k)
  rw [Multiset.map_singleton, Multiset.sum_singleton] at oX oY
  have w3 := sum_po_liniyam V.hE (vW k p)
  have w4 := sum_po_liniyam V.hG (vW k (1 - p))
  have w7 := osi_nech hk
  have e2 : ∀ x : ℚ, x / (k : ℚ) = x * (1 / k) := fun x => by ring
  rw [e2 (4/10)] at w7
  unfold aD aK ves0 at st1 st2
  unfold aO at w7
  push_cast at we
  dsimp only at sX sY
  linarith

end

/-- **Лишних линий не меньше трёх**, если k >= 587. -/
theorem Vmeste.net_vmeste {a a' b b' : ℕ} {X X' Y Y' : Finset ℤ} {E G : Multiset ℤ} (hk : 587 ≤ k)
    (V : Vmeste k Q α β a a' b b' X X' Y Y' E G) :
    (Multiset.card E + Multiset.card G = 3 ∧ k < 705) ∨ (Multiset.card E + Multiset.card G = 4 ∧ k < 845) := by
  obtain ⟨δ0, δ1, C⟩ := V.chisla hk
  have eg := V.eg
  obtain ⟨n1, n2, n3, n4⟩ := chisla11 (e := Multiset.card E + Multiset.card G)
    (show 2 * δ0 + 2 * δ1 + (Multiset.card E + Multiset.card G)
      = 2 + X.card + X'.card + Y.card + Y'.card by have := C.r1; have := C.r2; have := C.m0; have := C.m1; omega)
    C.i0 C.i1 eg
  have i0 := C.i0
  have i1 := C.i1
  obtain ⟨e, he⟩ : ∃ e, Multiset.card E + Multiset.card G = e := ⟨_, rfl⟩
  have cx : X.card ≤ 2 ∧ Y.card ≤ 2 ∧ X'.card ≤ 2 ∧ Y'.card ≤ 2 := by omega
  rw [he] at eg n1 n2 n3 n4 ⊢
  have heq : (Multiset.card E : ℚ) + Multiset.card G = e := by exact_mod_cast he
  have egq : (e : ℚ) ≤ 4 := by exact_mod_cast eg
  have n1q : 2 * (δ0 : ℚ) + e ≤ 2 * δ1 + 6 := by exact_mod_cast n1
  have n2q : 2 * (δ1 : ℚ) + e ≤ 2 * δ0 + 6 := by exact_mod_cast n2
  have n3q : 2 * (δ0 : ℚ) + e ≤ 8 := by exact_mod_cast n3
  have n4q : 2 * (δ1 : ℚ) + e ≤ 8 := by exact_mod_cast n4
  have e0 : (0 : ℚ) ≤ Multiset.card E := by positivity
  have g0 : (0 : ℚ) ≤ Multiset.card G := by positivity
  have xq : (X.card : ℚ) ≤ 2 := by exact_mod_cast cx.1
  have yq : (Y.card : ℚ) ≤ 2 := by exact_mod_cast cx.2.1
  have xq' : (X'.card : ℚ) ≤ 2 := by exact_mod_cast cx.2.2.1
  have yq' : (Y'.card : ℚ) ≤ 2 := by exact_mod_cast cx.2.2.2
  have x0 : (0 : ℚ) ≤ X.card := by positivity
  have x0' : (0 : ℚ) ≤ X'.card := by positivity
  have y0 : (0 : ℚ) ≤ Y.card := by positivity
  have y0' : (0 : ℚ) ≤ Y'.card := by positivity
  obtain ⟨p, hok, st⟩ := V.osnova hk C (w := 6 - e) (c0 := 7 - e) (Rd := 5) (Rs := 5)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    le_rfl le_rfl (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have ug : vW k p (polD (α, β)) + vW k (1 - p) (polS (α, β)) ≤ 9891/10000 := by
    obtain ⟨nD, nS⟩ := na_doske V.vid.rasst
    have c1 := nD _ V.ferz
    have c2 := nS _ V.ferz
    have c3 := vK_max (k := k) (by omega) c1
    have c4 := vD_max (k := k) (by omega) c1
    have c5 := vK_max (k := k) (by omega) c2
    have c6 := vD_max (k := k) (by omega) c2
    have ha := V.cha
    have hb := V.chb
    have c7 : polD (α, β) % 2 = polS (α, β) % 2 := by unfold polD polS; dsimp only; omega
    unfold vW; rw [c7]
    rcases hok.p01 with rfl | rfl <;> rcases Int.emod_two_eq_zero_or_one (polS (α, β)) with f | f <;> rw [f] <;>
      norm_num <;> linarith
  have w5 := lishnie_min (k := k) (by omega) p V.bE
  have w6 := lishnie_min (k := k) (by omega) (1 - p) V.bG
  rw [heq] at st
  refine itog11 hk eg ?_
  linarith

end

end Granica
