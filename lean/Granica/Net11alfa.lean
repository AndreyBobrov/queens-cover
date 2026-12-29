import Granica.Net11tri

/-!
# Вид 11, три и четыре лишние линии при α = β
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α β : ℤ}

/-- Класс при α = β: обычный или особый. При h = 0 пропущенная сумма одна. -/
theorem klass_alfa {K : ℕ → Finset ℤ} {T m m' δ : ℕ} {π : ℤ} {P R : ℤ → Prop} {X X' : Finset ℤ}
    (hK : Klass K k T P R (Iskl α α) m m' X X') (hm : m + m' = T + δ)
    (hπ : ∀ n, ∀ z ∈ K n, |z| % 2 = π) (hw : 2 * (m : ℤ) + k ≠ 2 * k + 2 - π) :
    (X.card = 0 ∧ X'.card = 0 ∧ δ = 0 ∧ ∑ z ∈ X', z = 0) ∨
    ∃ (D S : ℤ) (h : ℕ), (S - D = α ∨ S + D = α) ∧ |D| + |S| + 2 * h = 2 * (k : ℤ) ∧ δ = h + 1 ∧
      2 * (m : ℤ) + |S| = 2 * k + 2 - π ∧ 1 ≤ X.card ∧ X.card ≤ 2 ∧
      ((X'.card = 1 ∧ ∑ z ∈ X', z = S) ∨ (X'.card = 2 ∧ 1 ≤ h ∧ ∑ z ∈ X', z = 2 * α)) := by
  rcases propuski_chislo hK with ⟨rfl, rfl, e⟩ |
    ⟨D, hD, S, hS, h, e1, e2, e3, e4, e5, c1, c2, c3, c4, c5, c6, c7, c8⟩
  · exact Or.inl ⟨rfl, rfl, by omega, sum_empty⟩
  · right
    rw [hπ _ _ (hK.subS hS)] at e3
    refine ⟨D, S, h, e5, e1, by omega, e3, c1, c3, ?_⟩
    rcases (show X'.card = 1 ∨ X'.card = 2 by omega) with f | f
    · left; exact ⟨f, by rw [c6 f, sum_singleton]⟩
    · right
      obtain ⟨g1, g2, g3⟩ := c8 f
      refine ⟨f, ?_, by rw [g1, sum_para g2]; ring⟩
      by_contra hn
      have h0 : h = 0 := by omega
      have hα : α = -α := g3 h0
      have hα0 : α = 0 := by omega
      subst hα0 h0
      apply hw
      have : |S| = k := by
        clear c5 c6 c7 c8 g1 g2 g3
        simp only [Int.abs_eq_natAbs] at *; omega
      rw [← this]; rw [← this] at e3; linarith

/-- Все целочисленные следствия сразу, отдельно от остальных условий. -/
theorem sdvigi {k a a' b b' δ0 δ1 x x' y y' e g Ee Ge : ℕ} (he : e + g = 3 ∨ e + g = 4)
    (a1 : 1 ≤ a) (a1' : 1 ≤ a') (m0 : a + a' = k + 1 + δ0) (m1 : b + b' = k + δ1)
    (r1 : 2 * a + 2 * b + e = 2 * k + 2 + x + y) (r2 : 2 * a' + 2 * b' + g = 2 * k + 2 + x' + y')
    (i0 : (δ0 = 0 ∧ x = 0 ∧ x' = 0) ∨ (1 ≤ δ0 ∧ 1 ≤ x ∧ x ≤ 2 ∧ 1 ≤ x' ∧ x' ≤ 2))
    (i1 : (δ1 = 0 ∧ y = 0 ∧ y' = 0) ∨ (1 ≤ δ1 ∧ 1 ≤ y ∧ y ≤ 2 ∧ 1 ≤ y' ∧ y' ≤ 2))
    (ch : (2 * a - 1) + (2 * a' - 1) + Ee + Ge = 2 * k + 2 + x + x') :
    2 * δ0 + 2 * δ1 + (e + g) = 2 + x + x' + y + y' ∧ Ee + Ge + 2 * δ0 = 2 + x + x' ∧
    (x ≤ 2 ∧ y ≤ 2 ∧ x' ≤ 2 ∧ y' ≤ 2) ∧ 2 * δ0 ≤ 2 * δ1 + 3 ∧ 2 * δ1 ≤ 2 * δ0 + 3 ∧ 2 * δ0 ≤ 5 ∧ 2 * δ1 ≤ 5 := by
  have sm : 2 * δ0 + 2 * δ1 + (e + g) = 2 + x + x' + y + y' := by clear i0 i1 he ch; omega
  have ch0 : Ee + Ge + 2 * δ0 = 2 + x + x' := by clear i0 i1 he sm; omega
  clear a1 a1' m0 m1 r1 r2 ch
  refine ⟨sm, ch0, ?_⟩
  clear ch0
  rcases i0 with i0 | i0 <;> rcases i1 with i1 | i1 <;> omega

set_option maxHeartbeats 1000000 in
/-- Случай α = β: при k >= 587 невозможно. -/
theorem Vmeste.net_alfa {a a' b b' : ℕ} {X X' Y Y' : Finset ℤ} {E G : Multiset ℤ} (hk : 587 ≤ k)
    (V : Vmeste k Q α α a a' b b' X X' Y Y' E G) : False := by
  have he : Multiset.card E + Multiset.card G = 3 ∨ Multiset.card E + Multiset.card G = 4 :=
    (V.net_vmeste hk).imp And.left And.left
  obtain ⟨δ0, δ1, C⟩ := V.chisla hk
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have j0 : 0 < 1 / (k : ℚ) := by positivity
  have j1 : 1 / (k : ℚ) ≤ 1/587 := one_div_le_one_div_of_le (by norm_num) hk'
  have eE : Multiset.card E ≤ 4 := (Nat.le_add_right _ _).trans V.eg
  have m0 := C.m0
  have m1 := C.m1
  have r1 := C.r1
  have a1 := C.a1
  have cE := chch_le E
  have cG := chch_le G
  obtain ⟨sm, ch0, cx, q1n, q2n, q3n, q4n⟩ :=
    sdvigi he a1 C.a1' m0 m1 r1 C.r2 C.i0 C.i1 V.chetnost
  -- общая оценка
  have xq : (X.card : ℚ) ≤ 2 := by exact_mod_cast cx.1
  have yq : (Y.card : ℚ) ≤ 2 := by exact_mod_cast cx.2.1
  have xq' : (X'.card : ℚ) ≤ 2 := by exact_mod_cast cx.2.2.1
  have yq' : (Y'.card : ℚ) ≤ 2 := by exact_mod_cast cx.2.2.2
  have x0 : (0 : ℚ) ≤ X.card := by positivity
  have x0' : (0 : ℚ) ≤ X'.card := by positivity
  have y0 : (0 : ℚ) ≤ Y.card := by positivity
  have y0' : (0 : ℚ) ≤ Y'.card := by positivity
  have e0 : (0 : ℚ) ≤ Multiset.card E := by positivity
  have g0 : (0 : ℚ) ≤ Multiset.card G := by positivity
  have egq : (Multiset.card E : ℚ) + Multiset.card G ≤ 4 := by exact_mod_cast V.eg
  have q1 : 2 * (δ0 : ℚ) ≤ 2 * δ1 + 3 := by exact_mod_cast q1n
  have q2 : 2 * (δ1 : ℚ) ≤ 2 * δ0 + 3 := by exact_mod_cast q2n
  have q3 : 2 * (δ0 : ℚ) ≤ 5 := by exact_mod_cast q3n
  have q4 : 2 * (δ1 : ℚ) ≤ 5 := by exact_mod_cast q4n
  obtain ⟨p, hok, st⟩ := V.osnova hk C (w := 3) (c0 := 4) (Rd := 5) (Rs := 5)
    (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
    le_rfl le_rfl (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have okn := okna_celye hk C eE le_rfl hok
  -- строение классов
  have hs := V.summaG
  have ne0 : 2 * (a : ℤ) + k ≠ 2 * k + 2 - 0 := by
    clear sm ch0 cx m0 m1 r1 he
    rcases okn with ⟨_, w1, w2, _, _⟩ | ⟨_, w1, w2, _, _⟩ <;> omega
  have ne1 : 2 * (b : ℤ) + k ≠ 2 * k + 2 - 1 := by
    clear sm ch0 cx m0 m1 r1 he
    rcases okn with ⟨_, _, _, w1, w2⟩ | ⟨_, _, _, w1, w2⟩ <;> omega
  have I0 := klass_alfa (π := 0) V.K0 m0 (fun n z hz => by have := ost_chet n z hz; simpa using this) ne0
  have I1 := klass_alfa (π := 1) V.K1 m1 (fun n z hz => by have := ost_nech n z hz; simpa using this) ne1
  clear m0 m1 q1n q2n q3n q4n ne0 ne1
  have bG0 : Multiset.card G = 0 → G.sum = 0 := fun h => by rw [Multiset.card_eq_zero.mp h]; rfl
  have bG1 : Multiset.card G = 1 → |G.sum| ≤ 2 * (k : ℤ) := fun h => by
    obtain ⟨g, rfl⟩ := Multiset.card_eq_one.mp h
    rw [Multiset.sum_singleton]; exact V.bG g (by simp)
  have eqq : ∀ n : ℕ, Multiset.card E + Multiset.card G = n → (Multiset.card E : ℚ) + Multiset.card G = n :=
    fun n h => by exact_mod_cast h
  rcases okn with ⟨rfl, w1, w2, w3, w4⟩ | ⟨rfl, w1, w2, w3, w4⟩
  · -- короткие: чётные разности и нечётные суммы
    have L := lishnie_p0 (k := k) (by omega) V.bE V.bG
    obtain ⟨f1, f2⟩ := ferz_p0 (k := k) (by omega) V.cha V.vid.modA
    -- достаточно двух длинных при трёх лишних
    have hvatit2 : Multiset.card E + Multiset.card G = 3 → 2 + chch E ≤ chch G + Multiset.card E → False := by
      intro h3 h4
      have h5 := eqq 3 h3
      have h6 : 2 + (chch E : ℚ) ≤ chch G + Multiset.card E := by exact_mod_cast h4
      rw [h5] at st L
      unfold popr at st; push_cast at st L; linarith
    have hvatit1 : Multiset.card E + Multiset.card G = 3 → 1 + chch E ≤ chch G + Multiset.card E →
        109 * (k : ℤ) ≤ 100 * |α| → 100 * |α| ≤ 125 * (k : ℤ) → False := by
      intro h3 h4 h7 h8
      have h5 := eqq 3 h3
      have h6 : 1 + (chch E : ℚ) ≤ chch G + Multiset.card E := by exact_mod_cast h4
      have h9 := f2 h7 h8
      rw [h5] at st L
      unfold popr at st; push_cast at st L; linarith
    -- точная оценка при δ0 = δ1 = 1
    have tochno : δ0 = 1 → δ1 = 1 → ∀ Rs : ℚ, Rs ≤ 5 → |1 + (X'.card : ℚ) + Y'.card - Multiset.card G| ≤ Rs →
        2002796/1000000 * (k : ℚ) + 2899/10000 * (2 - (Multiset.card E + Multiset.card G))
          + ((E.map (vW k 0)).sum + (G.map (vW k (1 - 0))).sum)
          - (popr 5 0 1 + popr Rs 0 1 + 8/10) * (1 / k) - 1/10000 - 2 * (k / 1000000000000)
        ≤ 2 * k + 9891/10000 := by
      intro d0 d1 Rs h5 h6
      obtain ⟨p', hok', st'⟩ := V.osnova hk C (w := 0) (c0 := 1) (Rd := 5) (Rs := Rs)
        (by rw [d0, d1]; norm_num) (by rw [d0, d1]; norm_num) (by norm_num) (by rw [d0]; norm_num)
        (by rw [d1]; norm_num) (by norm_num) (by norm_num) le_rfl h5
        (abs_le.mpr ⟨by linarith, by linarith⟩) h6
      rcases okna_celye hk C eE (by norm_num) hok' with ⟨rfl, _⟩ | ⟨_, w5, _⟩
      · linarith
      · omega
    -- две лишние суммы у края
    have kraj : δ0 = 1 → δ1 = 1 → Multiset.card G = 2 → |G.sum| = 4 * (k : ℤ) - 1 → False := by
      intro d0 d1 h2 h3
      have t := tochno d0 d1 5 le_rfl (abs_le.mpr ⟨by linarith, by linarith⟩)
      have u := dve_u_kraya hk V.bG h2 h3
      have v := lishnie_min (k := k) (by omega) 0 V.bE
      have h4 : (Multiset.card G : ℚ) = 2 := by exact_mod_cast h2
      have h5 : (Multiset.card E : ℚ) ≤ 2 := by linarith
      rw [h4] at t
      unfold popr at t; linarith
    rcases he with he | he
    · -- три лишние
      rcases I0 with ⟨x1, x2, d0, s0⟩ | ⟨D0, S0, h0, g1, g2, d0, g3, x1, x2, g4⟩ <;>
        rcases I1 with ⟨y1, y2, d1, s1⟩ | ⟨D1, S1, h1, t1, t2, d1, t3, y1, y2, t4⟩
      · omega
      · -- Б, чётный класс обычный
        have hh : h1 = 0 ∧ Y.card = 2 ∧ Y'.card = 1 := by omega
        have s1 : ∑ z ∈ Y', z = S1 := by
          rcases t4 with ⟨_, e⟩ | ⟨e, _⟩
          · exact e
          · omega
        rcases geomB (a := a) (b := b) (x := X.card) (Ee := chch E) (Ge := chch G) (h0 := 0) (D0 := 0) (S0 := 0)
          (SG := G.sum) hk w3 w4 (by rw [hh.1] at t2; simpa using t2) (by linarith) t1 (by omega) he cE cG (by omega)
          (Or.inl ⟨x1, by rw [hs, s0, s1]; ring⟩) bG0 bG1 with r | ⟨_, nE, nG, r3, r4, r5⟩ | ⟨r, _, _⟩
        · exact hvatit2 he r
        · -- три короткие: точная оценка
          have h9 := f2 r4 r5
          have d1' : δ1 = 1 := by omega
          have nEq : (Multiset.card E : ℚ) = 2 := by exact_mod_cast nE
          have nGq : (Multiset.card G : ℚ) = 1 := by exact_mod_cast nG
          have x1q : (X.card : ℚ) = 0 := by exact_mod_cast x1
          have x2q : (X'.card : ℚ) = 0 := by exact_mod_cast x2
          have y1q : (Y.card : ℚ) = 2 := by exact_mod_cast hh.2.1
          have y2q : (Y'.card : ℚ) = 1 := by exact_mod_cast hh.2.2
          obtain ⟨p', hok', st'⟩ := V.osnova hk C (w := 2) (c0 := 1) (Rd := 1) (Rs := 1)
            (by rw [d0, d1']; norm_num) (by rw [d0, d1']; norm_num) (by norm_num) (by rw [d0]; norm_num)
            (by rw [d1']; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by rw [x1q, y1q, nEq]; norm_num) (by rw [x2q, y2q, nGq]; norm_num)
          rcases okna_celye hk C eE (by norm_num) hok' with ⟨rfl, _⟩ | ⟨_, w5, _⟩
          · have u := odna_blizko (k := k) (by omega) nG r3
            have v := lishnie_min (k := k) (by omega) 0 V.bE
            rw [nEq] at v st'
            rw [nGq] at st'
            unfold popr at st'; linarith
          · omega
        · omega
      · -- А, нечётный класс обычный
        have hh : h0 = 0 ∧ X.card = 2 ∧ X'.card = 1 := by omega
        have s0' : ∑ z ∈ X', z = S0 := by
          rcases g4 with ⟨_, e⟩ | ⟨e, _⟩
          · exact e
          · omega
        rcases geomA (a := a) (b := b) (y := Y.card) (D1 := 0) (S1 := 0) (h1 := 0) (SG := G.sum) hk w1 w2
          (by rw [hh.1] at g2; simpa using g2) (by linarith) g1 (by omega) he
          (Or.inl ⟨y1, by rw [hs, s0', s1]; ring⟩) bG0 bG1 with r | ⟨r1', r2', r3'⟩
        · exact hvatit2 he (by omega)
        · exact hvatit1 he (by omega) r2' r3'
      · -- особые оба
        rcases (show (h0 = 0 ∧ X.card = 2 ∧ X'.card = 1) ∨ (h1 = 0 ∧ Y.card = 2 ∧ Y'.card = 1 ∧ X.card = X'.card)
            by omega) with hh | hh
        · have s0' : ∑ z ∈ X', z = S0 := by
            rcases g4 with ⟨_, e⟩ | ⟨e, _⟩
            · exact e
            · omega
          rcases geomA (a := a) (b := b) (y := Y.card) (D1 := D1) (S1 := S1) (h1 := h1) (SG := G.sum) hk w1 w2
            (by rw [hh.1] at g2; simpa using g2) (by linarith) g1 (by omega) he
            (Or.inr ⟨t1, t2, by linarith, by
              rcases t4 with ⟨e, f⟩ | ⟨e, f, _⟩
              · left; exact ⟨by omega, by omega, by rw [hs, s0', f]⟩
              · right; omega⟩) bG0 bG1 with r | ⟨r1', r2', r3'⟩
          · exact hvatit2 he (by omega)
          · exact hvatit1 he (by omega) r2' r3'
        · have s1' : ∑ z ∈ Y', z = S1 := by
            rcases t4 with ⟨_, e⟩ | ⟨e, _⟩
            · exact e
            · omega
          rcases geomB (a := a) (b := b) (x := X.card) (Ee := chch E) (Ge := chch G) (h0 := h0) (D0 := D0) (S0 := S0)
            (SG := G.sum) hk w3 w4 (by rw [hh.1] at t2; simpa using t2) (by linarith) t1 (by omega) he cE cG (by omega)
            (Or.inr ⟨g1, g2, by linarith, by
              rcases g4 with ⟨e, f⟩ | ⟨e, _, f⟩
              · left; exact ⟨by omega, by omega, by rw [hs, s1', f]⟩
              · right; exact ⟨by omega, by omega, by rw [hs, s1', f]⟩⟩) bG0 bG1 with
            r | ⟨r, _⟩ | ⟨r, nG, r3⟩
          · exact hvatit2 he r
          · omega
          · exact kraj (by omega) (by omega) nG r3
    · -- четыре лишние
      rcases I0 with ⟨x1, x2, d0, s0⟩ | ⟨D0, S0, h0, g1, g2, d0, g3, x1, x2, g4⟩ <;>
        rcases I1 with ⟨y1, y2, d1, s1⟩ | ⟨D1, S1, h1, t1, t2, d1, t3, y1, y2, t4⟩
      · omega
      · omega
      · omega
      · have hh : h0 = 0 ∧ h1 = 0 ∧ X.card = 2 ∧ X'.card = 1 ∧ Y.card = 2 ∧ Y'.card = 1 := by omega
        have s0' : ∑ z ∈ X', z = S0 := by
          rcases g4 with ⟨_, e⟩ | ⟨e, _⟩
          · exact e
          · omega
        have s1' : ∑ z ∈ Y', z = S1 := by
          rcases t4 with ⟨_, e⟩ | ⟨e, _⟩
          · exact e
          · omega
        rcases geomV (a := a) (b := b) (SG := G.sum) hk w1 w2 w3 (by omega) (by rw [hh.1] at g2; simpa using g2)
          (by linarith) g1 (by rw [hh.2.1] at t2; simpa using t2) (by linarith) t1 (by omega) he
          (by rw [hs, s0', s1']) bG0 with r | ⟨r1', r2'⟩
        · -- все четыре лишние суммы, три из них чётные
          have nGq : (Multiset.card G : ℚ) = 4 := by exact_mod_cast (show Multiset.card G = 4 by omega)
          have nEq : (Multiset.card E : ℚ) = 0 := by exact_mod_cast r
          have x2q : (X'.card : ℚ) = 1 := by exact_mod_cast hh.2.2.2.1
          have y2q : (Y'.card : ℚ) = 1 := by exact_mod_cast hh.2.2.2.2.2
          have t := tochno (by omega) (by omega) 1 (by norm_num) (by rw [x2q, y2q, nGq]; norm_num)
          have gg : (3 : ℚ) + chch E ≤ chch G := by exact_mod_cast (show 3 + chch E ≤ chch G by omega)
          rw [nEq, nGq] at t L
          unfold popr at t; linarith
        · exact kraj (by omega) (by omega) r1' r2'
  · -- короткие: нечётные разности и чётные суммы
    have daleko : 109 * (k : ℤ) ≤ 100 * |α| := by
      have na := abs_nonneg α
      rcases I0 with ⟨x1, x2, d0, s0⟩ | ⟨D0, S0, h0, g1, g2, d0, g3, x1, x2, g4⟩
      · rcases I1 with ⟨y1, y2, d1, s1⟩ | ⟨D1, S1, h1, t1, t2, d1, t3, y1, y2, t4⟩
        · omega
        · have := modul_alfa t1
          have hh : h1 = 0 := by omega
          have := abs_nonneg D1
          have := abs_nonneg S1
          omega
      · by_cases hh : h0 = 0
        · have := modul_alfa g1
          have := abs_nonneg S0
          have := abs_nonneg D0
          omega
        · rcases I1 with ⟨y1, y2, d1, s1⟩ | ⟨D1, S1, h1, t1, t2, d1, t3, y1, y2, t4⟩
          · omega
          · have := modul_alfa t1
            have hh : h1 = 0 := by omega
            have := abs_nonneg D1
            have := abs_nonneg S1
            omega
    have f1 := ferz_p1 (k := k) (by omega) V.cha V.vid.modA daleko
    have v1 := lishnie_min (k := k) (by omega) 1 V.bE
    have v2 := lishnie_min (k := k) (by omega) (1 - 1) V.bG
    unfold popr at st
    linarith

end

end Granica
