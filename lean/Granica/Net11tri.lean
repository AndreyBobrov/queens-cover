import Granica.Geom11

/-!
# Вид 11 невозможен при k >= 587

Три или четыре лишние линии: по чётности среди них есть «длинные», а длинная лишняя линия весит
намного больше худшей короткой. Этого хватает, перебор не нужен.
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α : ℤ}
variable {a a' b b' : ℕ} {X X' Y Y' : Finset ℤ} {E G : Multiset ℤ}

/-! ## Чётность лишних -/

/-- Сколько чётных линий в наборе. -/
def chch (E : Multiset ℤ) : ℕ := E.countP (fun z => z % 2 = 0)

theorem chch_le (E : Multiset ℤ) : chch E ≤ Multiset.card E := Multiset.countP_le_card _ _

theorem chch_sumZ (E : Multiset ℤ) :
    (E.map (fun z => if z % 2 = 0 then (1 : ℤ) else 0)).sum = chch E := by
  unfold chch
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.countP_cons]
    split_ifs <;> push_cast <;> ring

theorem chch_sumQ (E : Multiset ℤ) : (E.map chi).sum = (chch E : ℚ) := by
  unfold chch
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.countP_cons]
    unfold chi; split_ifs <;> push_cast <;> ring

/-- Чётных разностей и чётных сумм вместе 2k+2: у ферзя (α, α) обе чётные, у остальных одна. -/
theorem Vmeste.chetnost (V : Vmeste k Q α α a a' b b' X X' Y Y' E G) :
    (2 * a - 1) + (2 * a' - 1) + chch E + chch G = 2 * k + 2 + X.card + X'.card := by
  obtain ⟨qa, _, _, hunA⟩ := V.vid.ferzA V.cha
  obtain ⟨qb, _, _, hunB⟩ := V.vid.ferzB V.chb
  have eA := hunA _ V.ferz V.cha
  have eB := hunB _ V.ferz V.chb
  have ha := V.cha
  have h1 : ∑ q ∈ Q, ((if polD q % 2 = 0 then (1 : ℤ) else 0) + (if polS q % 2 = 0 then (1 : ℤ) else 0))
      = 2 * k + 2 := by
    rw [← add_sum_erase Q _ V.ferz]
    have h2 : ∀ q ∈ Q.erase (α, α), ((if polD q % 2 = 0 then (1 : ℤ) else 0)
        + (if polS q % 2 = 0 then (1 : ℤ) else 0)) = 1 := by
      intro q hq
      obtain ⟨hne, hq'⟩ := mem_erase.mp hq
      have o1 : q.1 % 2 = 1 := by
        by_contra ho; exact hne ((hunA q hq' (by omega)).trans eA.symm)
      have o2 : q.2 % 2 = 1 := by
        by_contra ho; exact hne ((hunB q hq' (by omega)).trans eB.symm)
      unfold polD polS
      split_ifs <;> omega
    rw [sum_congr rfl h2, sum_const, card_erase_of_mem V.ferz, V.vid.rasst.chislo, Nat.add_sub_cancel]
    have e1 : polD (α, α) % 2 = 0 := by unfold polD; dsimp only; omega
    have e2 : polS (α, α) % 2 = 0 := by unfold polS; dsimp only; omega
    rw [ite_eq_left e1, ite_eq_left e2]
    simp; ring
  rw [sum_add_distrib] at h1
  have s1 := sum_po_liniyam V.hE (fun z => if z % 2 = 0 then (1 : ℤ) else 0)
  have s2 := sum_po_liniyam V.hG (fun z => if z % 2 = 0 then (1 : ℤ) else 0)
  have c1 := chislo_chet V.K0.subD V.K1.subD
  have c2 := chislo_chet V.K0.subS V.K1.subS
  rw [chch_sumZ] at s1 s2
  omega

/-- Сумма лишних сумм через вынутые. -/
theorem Vmeste.summaG (V : Vmeste k Q α α a a' b b' X X' Y Y' E G) :
    G.sum = α + ∑ z ∈ X', z + ∑ z ∈ Y', z := by
  have h1 := V.sG
  rw [sum_obyazBez V.K0.subS V.K1.subS (fun z => z), sum_obyaz] at h1
  omega

/-- Лишние линии, когда короткая чётность разностей 0: длинные это нечётные разности и чётные суммы. -/
theorem lishnie_p0 (hk : 1 ≤ k) (hE : ∀ z ∈ E, |z| ≤ 2 * (k : ℤ)) (hG : ∀ z ∈ G, |z| ≤ 2 * (k : ℤ)) :
    -(1528/10000) * ((Multiset.card E : ℚ) + Multiset.card G)
      + 2426/10000 * ((chch G : ℚ) + (Multiset.card E - chch E))
      ≤ (E.map (vW k 0)).sum + (G.map (vW k (1 - 0))).sum := by
  have h1 := lishnie_chi (p := 0) hk (Or.inl rfl) hE
  have h2 := lishnie_chi (p := 1) hk (Or.inr rfl) hG
  rw [ite_eq_left rfl, chch_sumQ] at h1
  rw [ite_eq_right (by norm_num), chch_sumQ] at h2
  rw [show (1 : ℤ) - 0 = 1 by norm_num]
  linarith

/-! ## Ферзь на пересечении -/

theorem ferz_p0 (hk : 1 ≤ k) (ha : α % 2 = 0) (hb : |α| ≤ 2 * (k : ℤ)) :
    vW k 0 (polD (α, α)) + vW k (1 - 0) (polS (α, α)) ≤ 9891/10000 ∧
    (109 * (k : ℤ) ≤ 100 * |α| → 100 * |α| ≤ 125 * (k : ℤ) →
      vW k 0 (polD (α, α)) + vW k (1 - 0) (polS (α, α)) ≤ 8/10) := by
  have h0 : (0 : ℚ) < k := by exact_mod_cast hk
  have e1 : polD (α, α) = 0 := by unfold polD; simp
  have e2 : polS (α, α) = α := by unfold polS; dsimp only; omega
  rw [e1, e2]
  have e3 : vW k 0 0 = vK k 0 := ite_eq_left (by norm_num)
  have e4 : vW k (1 - 0) α = vD k α := ite_eq_right (by omega)
  rw [e3, e4]
  have h1 := vK_max (k := k) (z := 0) hk (by simp)
  have h2 := vD_max (k := k) hk hb
  refine ⟨by linarith, fun h3 h4 => ?_⟩
  have h5 : 109/100 ≤ mo α / k := by
    rw [le_div_iff₀ h0]
    have : 109 * (k : ℚ) ≤ 100 * mo α := by unfold mo; exact_mod_cast h3
    linarith
  have h6 : mo α / k ≤ 125/100 := by
    rw [div_le_iff₀ h0]
    have : 100 * mo α ≤ 125 * (k : ℚ) := by unfold mo; exact_mod_cast h4
    linarith
  have h7 : vD k α ≤ 3/10 := by
    have := dl_le_qo (mo α / k)
    unfold qo at this
    unfold vD lam; nlinarith
  linarith

theorem ferz_p1 (hk : 1 ≤ k) (ha : α % 2 = 0) (hb : |α| ≤ 2 * (k : ℤ)) (h3 : 109 * (k : ℤ) ≤ 100 * |α|) :
    vW k 1 (polD (α, α)) + vW k (1 - 1) (polS (α, α)) ≤ 17/100 := by
  have h0 : (0 : ℚ) < k := by exact_mod_cast hk
  have e1 : polD (α, α) = 0 := by unfold polD; simp
  have e2 : polS (α, α) = α := by unfold polS; dsimp only; omega
  rw [e1, e2]
  have e3 : vW k 1 0 = vD k 0 := ite_eq_right (by norm_num)
  have e4 : vW k (1 - 1) α = vK k α := ite_eq_left (by omega)
  rw [e3, e4]
  have h1 : vD k 0 = 898/10000 := by
    have : mo 0 = 0 := by simp [mo]
    unfold vD; rw [this, zero_div]; norm_num [vesDl, qi]
  have h5 : 109/100 ≤ mo α / k := by
    rw [le_div_iff₀ h0]
    have : 109 * (k : ℚ) ≤ 100 * mo α := by unfold mo; exact_mod_cast h3
    linarith
  have h6 := (dolya hk hb).2
  have h7 : vK k α ≤ 8/100 := by
    unfold vK
    generalize mo α / (k : ℚ) = t at *
    unfold vesKor lam
    rw [ite_eq_right (by linarith)]
    split_ifs
    · nlinarith
    · unfold g2; nlinarith
  linarith

/-! ## Две лишние суммы у самого края -/

theorem dve_u_kraya (hk : 587 ≤ k) (hG : ∀ z ∈ G, |z| ≤ 2 * (k : ℤ)) (h2 : Multiset.card G = 2)
    (hs : |G.sum| = 4 * (k : ℤ) - 1) : 1/2 ≤ (G.map (vW k (1 - 0))).sum := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp h2
  have hx := hG x (by simp)
  have hy := hG y (by simp)
  have es : ({x, y} : Multiset ℤ).sum = x + y := by simp
  rw [es] at hs
  have em : (({x, y} : Multiset ℤ).map (vW k (1 - 0))).sum = vW k (1 - 0) x + vW k (1 - 0) y := by simp
  rw [em]
  have dl2 : ∀ z : ℤ, |z| = 2 * (k : ℤ) → 48/100 ≤ vW k (1 - 0) z := fun z hz => by
    have e : vW k (1 - 0) z = vD k z := ite_eq_right (by rw [Int.abs_eq_natAbs] at hz; omega)
    have e2 : mo z / k = 2 := by
      have : mo z = 2 * (k : ℚ) := by unfold mo; exact_mod_cast hz
      rw [this]; field_simp
    rw [e]; unfold vD; rw [e2]; norm_num [vesDl, qo, lam]
  have kor2 : ∀ z : ℤ, |z| = 2 * (k : ℤ) - 1 → 7/100 ≤ vW k (1 - 0) z := fun z hz => by
    have e : vW k (1 - 0) z = vK k z := ite_eq_left (by rw [Int.abs_eq_natAbs] at hz; omega)
    have e2 : 199/100 ≤ mo z / k := by
      have : mo z = 2 * (k : ℚ) - 1 := by unfold mo; exact_mod_cast hz
      rw [this, le_div_iff₀ h0]; linarith
    have e3 := (dolya (k := k) (by omega) (show |z| ≤ 2 * (k : ℤ) by omega)).2
    rw [e]; unfold vK
    generalize mo z / (k : ℚ) = t at *
    unfold vesKor lam
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    unfold g2; nlinarith
  have : (|x| = 2 * (k : ℤ) ∧ |y| = 2 * (k : ℤ) - 1) ∨ (|y| = 2 * (k : ℤ) ∧ |x| = 2 * (k : ℤ) - 1) := by
    simp only [Int.abs_eq_natAbs] at *; omega
  rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · linarith [dl2 x e1, kor2 y e2]
  · linarith [dl2 y e1, kor2 x e2]

/-- Одна лишняя сумма недалеко от центра. -/
theorem odna_blizko (hk : 1 ≤ k) (h1 : Multiset.card G = 1) (hs : 100 * |G.sum| ≤ 80 * (k : ℤ)) :
    -(68/1000) ≤ (G.map (vW k (1 - 0))).sum := by
  have h0 : (0 : ℚ) < k := by exact_mod_cast hk
  obtain ⟨g, rfl⟩ := Multiset.card_eq_one.mp h1
  rw [Multiset.sum_singleton] at hs
  rw [Multiset.map_singleton, Multiset.sum_singleton]
  have t0 : 0 ≤ mo g / k := div_nonneg (mo_nonneg g) h0.le
  have t1 : mo g / k ≤ 8/10 := by
    rw [div_le_iff₀ h0]
    have : 100 * mo g ≤ 80 * (k : ℚ) := by unfold mo; exact_mod_cast hs
    linarith
  have a1 : -(68/1000) ≤ vK k g := by
    unfold vK lam
    generalize mo g / (k : ℚ) = t at *
    have : 0 ≤ vesKor t := by
      unfold vesKor; split_ifs
      · exact le_max_left _ _
      · exact le_rfl
      · unfold g2; positivity
    nlinarith
  unfold vW; split_ifs
  · exact a1
  · linarith [vD_min k g]

/-! ## Окна в целых числах -/

theorem okna_celye (hk : 587 ≤ k) {δ0 δ1 : ℕ} (C : Chisla k a a' b b' δ0 δ1 X X' Y Y' E G)
    (eE : Multiset.card E ≤ 4) {w : ℚ} (hw : w ≤ 3) {p : ℤ} (hok : Okno k w a b a' b' p) :
    (p = 0 ∧ 39 * k ≤ 200 * a ∧ 200 * a ≤ 45 * k ∧ 155 * k ≤ 200 * b ∧ 2000 * b ≤ 1595 * k) ∨
    (p = 1 ∧ 155 * k ≤ 200 * a ∧ 200 * a ≤ 161 * k ∧ 39 * k ≤ 200 * b ∧ 200 * b ≤ 45 * k) := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have i0 := C.i0
  have i1 := C.i1
  have r1q : 2 * (a : ℚ) + 2 * b + Multiset.card E = 2 * k + 2 + X.card + Y.card := by exact_mod_cast C.r1
  have xq : (X.card : ℚ) ≤ 2 := by exact_mod_cast (show X.card ≤ 2 by omega)
  have yq : (Y.card : ℚ) ≤ 2 := by exact_mod_cast (show Y.card ≤ 2 by omega)
  have eq : (Multiset.card E : ℚ) ≤ 4 := by exact_mod_cast eE
  have x0 : (0 : ℚ) ≤ X.card := by positivity
  have y0 : (0 : ℚ) ≤ Y.card := by positivity
  have e0 : (0 : ℚ) ≤ Multiset.card E := by positivity
  rcases hok with ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩
  · obtain ⟨h2, h3⟩ := abs_le.mp h1
    unfold tau at h2 h3
    refine Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩
    · have : 39 * (k : ℚ) ≤ 200 * a := by linarith
      exact_mod_cast this
    · have : 200 * (a : ℚ) ≤ 45 * k := by linarith
      exact_mod_cast this
    · have : 155 * (k : ℚ) ≤ 200 * b := by linarith
      exact_mod_cast this
    · have : 2000 * (b : ℚ) ≤ 1595 * k := by linarith
      exact_mod_cast this
  · obtain ⟨h2, h3⟩ := abs_le.mp h1
    unfold tau at h2 h3
    refine Or.inr ⟨rfl, ?_, ?_, ?_, ?_⟩
    · have : 155 * (k : ℚ) ≤ 200 * a := by linarith
      exact_mod_cast this
    · have : 200 * (a : ℚ) ≤ 161 * k := by linarith
      exact_mod_cast this
    · have : 39 * (k : ℚ) ≤ 200 * b := by linarith
      exact_mod_cast this
    · have : 200 * (b : ℚ) ≤ 45 * k := by linarith
      exact_mod_cast this

end

end Granica
