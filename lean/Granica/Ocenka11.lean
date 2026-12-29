import Granica.Otklon11

/-!
# Вид 11: вес обязательных линий обоих семейств

Общая часть для двух случаев с чётными α и β.
-/

namespace Granica

open Finset

section
variable {k : ℕ}

/-- Поправка порядка 1/k для одного семейства. R: на сколько число линий отличается от 2k. -/
def popr (R w c0 : ℚ) : ℚ :=
  51/100 * ((R + 99/10 + w) / 2) ^ 2 + 27/10 * ((R + 99/10 + w) / 2 + c0) + 1/2

/-- Окна: насколько разность длинного и короткого классов близка к `tau`·k. -/
def Okno (k : ℕ) (w : ℚ) (a b a' b' : ℕ) (p : ℤ) : Prop :=
  (p = 0 ∧ |2 * (b : ℚ) - (2 * a - 1) - tau * k| ≤ 99/10 + w + 1/1000000 * k ∧
    |(2 * (a' : ℚ) - 1) - 2 * b' - tau * k| ≤ 99/10 + w + 1/1000000 * k) ∨
  (p = 1 ∧ |(2 * (a : ℚ) - 1) - 2 * b - tau * k| ≤ 99/10 + w + 1/1000000 * k ∧
    |2 * (b' : ℚ) - (2 * a' - 1) - tau * k| ≤ 99/10 + w + 1/1000000 * k)

theorem ocenka11 (hk : 587 ≤ k) {a a' b b' δ0 δ1 : ℕ} {X X' Y Y' : Finset ℤ} {w c0 U ρ Rd Rs : ℚ}
    (a1 : 1 ≤ a) (a1' : 1 ≤ a') (hX : X ⊆ chet a) (hY : Y ⊆ nech b) (hX' : X' ⊆ chet a') (hY' : Y' ⊆ nech b')
    (cX : X.card ≤ 2) (cY : Y.card ≤ 2) (cX' : X'.card ≤ 2) (cY' : Y'.card ≤ 2)
    (nX : ∀ z ∈ X, 2 * (a : ℤ) ≤ |z| + 2 * δ0 ∧ |z| ≤ 2 * (k : ℤ))
    (nX' : ∀ z ∈ X', 2 * (a' : ℤ) ≤ |z| + 2 * δ0 ∧ |z| ≤ 2 * (k : ℤ))
    (nY : ∀ z ∈ Y, 2 * (b : ℤ) + 1 ≤ |z| + 2 * δ1 ∧ |z| ≤ 2 * (k : ℤ))
    (nY' : ∀ z ∈ Y', 2 * (b' : ℤ) + 1 ≤ |z| + 2 * δ1 ∧ |z| ≤ 2 * (k : ℤ))
    (m0 : a + a' = k + 1 + δ0) (m1 : b + b' = k + δ1)
    (w1 : 2 * (δ0 : ℚ) - 2 * δ1 ≤ w) (w2 : 2 * (δ1 : ℚ) - 2 * δ0 ≤ w) (w3 : w ≤ 6)
    (d0 : 2 * (δ0 : ℚ) - 1 ≤ c0) (d1 : 2 * (δ1 : ℚ) - 1 ≤ c0) (c00 : 0 ≤ c0) (c7 : c0 ≤ 7)
    (r1 : |2 * (a : ℚ) - 1 + 2 * b - 2 * k| ≤ Rd) (r2 : |2 * (a' : ℚ) - 1 + 2 * b' - 2 * k| ≤ Rs)
    (R1 : Rd ≤ 5) (R2 : Rs ≤ 5)
    (hρ : (2 * (a : ℚ) - 1 + 2 * b - 2 * k) + (2 * (a' : ℚ) - 1 + 2 * b' - 2 * k)
      = ρ + (X.card + Y.card + X'.card + Y'.card))
    (hU : -56 * (k : ℚ) ^ 2 ≤ U - 4 * ρ * k ^ 2) (hU2 : U - 4 * ρ * k ^ 2 ≤ 24 * (k : ℚ) ^ 2)
    (h : 4 * (((∑ z ∈ obyazBez a X b Y, z ^ 2 : ℤ) : ℚ) + ((∑ z ∈ obyazBez a' X' b' Y', z ^ 2 : ℤ) : ℚ))
      = (32 * (k : ℚ) ^ 3 - 8 * k) / 3 + U) :
    ∃ p : ℤ, Okno k w a b a' b' p ∧
      k * (aD + aK) + ves0 * (2 * (a : ℚ) - 1 + 2 * b - 2 * k - X.card - Y.card) - popr Rd w c0 * (1 / k)
          - 1/20000 - k / 1000000000000 ≤ ∑ z ∈ obyazBez a X b Y, vW k p z ∧
      k * (aD + aK) + ves0 * (2 * (a' : ℚ) - 1 + 2 * b' - 2 * k - X'.card - Y'.card) - popr Rs w c0 * (1 / k)
          - 1/20000 - k / 1000000000000 ≤ ∑ z ∈ obyazBez a' X' b' Y', vW k (1 - p) z := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have w0 : 0 ≤ w := by linarith
  have m0q : (a : ℚ) + a' = k + 1 + δ0 := by exact_mod_cast m0
  have m1q : (b : ℚ) + b' = k + δ1 := by exact_mod_cast m1
  have cel : ∀ {Z : Finset ℤ} {m δ : ℕ} {e : ℤ}, (∀ z ∈ Z, 2 * (m : ℤ) + e ≤ |z| + 2 * δ ∧ |z| ≤ 2 * (k : ℤ)) →
      ∀ z ∈ Z, 2 * (m : ℚ) + e - 2 * δ ≤ mo z ∧ mo z ≤ 2 * k := by
    intro Z m δ e hZ z hz
    obtain ⟨b1, b2⟩ := hZ z hz
    have b3 : 2 * (m : ℚ) + e ≤ mo z + 2 * δ := by unfold mo; exact_mod_cast b1
    have b4 : mo z ≤ 2 * (k : ℚ) := by unfold mo; exact_mod_cast b2
    exact ⟨by linarith, b4⟩
  have verh0 : ∀ {Z : Finset ℤ} {m : ℕ}, Z ⊆ chet m → ∀ z ∈ Z, mo z ≤ 2 * (m : ℚ) - 1 := by
    intro Z m hZ z hz
    have h1 := (mem_chet.mp (hZ hz)).2
    have h2 : |z| ≤ 2 * (m : ℤ) - 1 := by omega
    unfold mo; exact_mod_cast h2
  have verh1 : ∀ {Z : Finset ℤ} {m : ℕ}, Z ⊆ nech m → ∀ z ∈ Z, mo z ≤ 2 * (m : ℚ) := by
    intro Z m hZ z hz
    have h1 := (mem_nech.mp (hZ hz)).2.le
    unfold mo; exact_mod_cast h1
  have eX := cel (e := 0) (fun z hz => by rw [add_zero]; exact nX z hz)
  have eX' := cel (e := 0) (fun z hz => by rw [add_zero]; exact nX' z hz)
  have eY := cel (e := 1) nY
  have eY' := cel (e := 1) nY'
  push_cast at eX eX' eY eY'
  -- разности классов
  obtain ⟨p, v, hv, hpv⟩ := vybor a b
  have hp : p = 0 ∨ p = 1 := hpv.imp And.left And.left
  obtain ⟨v', hpv', hvv⟩ : ∃ v' : ℚ, ((1 - p = 0 ∧ 2 * (b' : ℚ) - (2 * a' - 1) = v') ∨
      (1 - p = 1 ∧ (2 * (a' : ℚ) - 1) - 2 * b' = v')) ∧ |v' - v| ≤ w := by
    rcases hpv with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact ⟨_, Or.inr ⟨by norm_num, rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨_, Or.inl ⟨by norm_num, rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hM : 2 * (a : ℚ) - 1 + 2 * b = 2 * k + (2 * (a : ℚ) - 1 + 2 * b - 2 * k) := by ring
  have hM' : 2 * (a' : ℚ) - 1 + 2 * b' = 2 * k + (2 * (a' : ℚ) - 1 + 2 * b' - 2 * k) := by ring
  have q1 := kvadraty_obyaz hM (hpv.imp And.right And.right)
  have q2 := kvadraty_obyaz hM' (hpv'.imp And.right And.right)
  rw [sum_obyazBez hX hY, sum_obyazBez hX' hY'] at h
  rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_sub, q1, q2] at h
  obtain ⟨g1, g2⟩ : |v - tau * k| ≤ 99/10 + w + 1/1000000 * k ∧ |v' - tau * k| ≤ 99/10 + w + 1/1000000 * k := by
    generalize 2 * (a : ℚ) - 1 + 2 * b - 2 * k = r at *
    generalize 2 * (a' : ℚ) - 1 + 2 * b' - 2 * k = r' at *
    rcases hpv with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · have e' : (2 * (a' : ℚ) - 1) - 2 * b' = v' := by
        rcases hpv' with ⟨f, _⟩ | ⟨_, f⟩
        · norm_num at f
        · exact f
      exact otklon11 (S1 := X) (L1 := Y) (S2 := Y') (L2 := X') (s := 2 * a - 1) (l := 2 * b) (s' := 2 * b')
        (l' := 2 * a' - 1) (U := U) (ρ := ρ) hk' hM e (by linarith) e' hv hvv w3 (r1.trans R1) (r2.trans R2) (by linarith)
        cX cY cY' cX' (fun z hz => ⟨verh0 hX z hz, (eX z hz).2⟩)
        (fun z hz => ⟨by linarith [(eY z hz).1], verh1 hY z hz, (eY z hz).2⟩)
        (fun z hz => ⟨verh1 hY' z hz, (eY' z hz).2⟩)
        (fun z hz => ⟨by linarith [(eX' z hz).1], verh0 hX' z hz, (eX' z hz).2⟩) hU hU2 (by linarith)
    · have e' : 2 * (b' : ℚ) - (2 * a' - 1) = v' := by
        rcases hpv' with ⟨_, f⟩ | ⟨f, _⟩
        · exact f
        · norm_num at f
      exact otklon11 (S1 := Y) (L1 := X) (S2 := X') (L2 := Y') (s := 2 * b) (l := 2 * a - 1) (s' := 2 * a' - 1)
        (l' := 2 * b') (U := U) (ρ := ρ) hk' (by linarith) e hM' e' hv hvv w3 (r1.trans R1) (r2.trans R2) (by linarith)
        cY cX cX' cY' (fun z hz => ⟨verh1 hY z hz, (eY z hz).2⟩)
        (fun z hz => ⟨by linarith [(eX z hz).1], verh0 hX z hz, (eX z hz).2⟩)
        (fun z hz => ⟨verh0 hX' z hz, (eX' z hz).2⟩)
        (fun z hz => ⟨by linarith [(eY' z hz).1], verh1 hY' z hz, (eY' z hz).2⟩) hU hU2 (by linarith)
  -- веса
  have rd0 : 0 ≤ Rd := (abs_nonneg _).trans r1
  have rs0 : 0 ≤ Rs := (abs_nonneg _).trans r2
  have pp1 := popravka2 (k := k) (c := (Rd + 99/10 + w) / 2) (c0 := c0) (by linarith) (by linarith) rfl
  have pp2 := popravka2 (k := k) (c := (Rs + 99/10 + w) / 2) (c0 := c0) (by linarith) (by linarith) rfl
  have ep : ∀ R : ℚ, (51/100 * ((R + 99/10 + w) / 2) ^ 2 + 27/10 * ((R + 99/10 + w) / 2 + c0) + 1/2)
      * (1 / (k : ℚ)) = popr R w c0 * (1 / k) := fun _ => rfl
  rw [ep] at pp1 pp2
  have st1 := storona11 (k := k) hk a1 (p := p) (δ := v - tau * k)
    (G := (Rd + 99/10 + w) / 2 + 1/1000000 * k) (c0 := c0) hM
    (by rcases hpv with ⟨e, f⟩ | ⟨e, f⟩
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr ⟨e, by linarith⟩)
    (by linarith) c00 (by linarith) (by linarith) hX hY cX cY
    (fun z hz => by linarith [(eX z hz).1]) (fun z hz => by linarith [(eY z hz).1])
  have st2 := storona11 (k := k) hk a1' (p := 1 - p) (δ := v' - tau * k)
    (G := (Rs + 99/10 + w) / 2 + 1/1000000 * k) (c0 := c0) hM'
    (by rcases hpv' with ⟨e, f⟩ | ⟨e, f⟩
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr ⟨e, by linarith⟩)
    (by linarith) c00 (by linarith) (by linarith) hX' hY' cX' cY'
    (fun z hz => by linarith [(eX' z hz).1]) (fun z hz => by linarith [(eY' z hz).1])
  refine ⟨p, ?_, by linarith, by linarith⟩
  rcases hpv with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · rcases hpv' with ⟨f, _⟩ | ⟨_, f⟩
    · norm_num at f
    · exact Or.inl ⟨rfl, by rw [e]; exact g1, by rw [f]; exact g2⟩
  · rcases hpv' with ⟨_, f⟩ | ⟨f, _⟩
    · exact Or.inr ⟨rfl, by rw [e]; exact g1, by rw [f]; exact g2⟩
    · norm_num at f

theorem Okno.p01 {w : ℚ} {a b a' b' : ℕ} {p : ℤ} (h : Okno k w a b a' b' p) : p = 0 ∨ p = 1 :=
  h.imp And.left And.left

/-- Оба семейства занимают центральную диагональ: иначе квадратов слишком много. -/
theorem centr11 (hk : 587 ≤ k) {a a' b b' : ℕ} {X X' Y Y' : Finset ℤ}
    (h0 : a = 0) (h1 : a' = k + 1) (h2 : k ≤ b + 1) (h3 : b ≤ k + 4)
    (hX : X ⊆ chet a) (hY : Y ⊆ nech b) (hX' : X' ⊆ chet a') (hY' : Y' ⊆ nech b')
    (cX' : X'.card = 0) (cY : Y.card ≤ 2) (cY' : Y'.card ≤ 2)
    (nY : ∀ z ∈ Y, |z| ≤ 2 * (k : ℤ)) (nY' : ∀ z ∈ Y', |z| ≤ 2 * (k : ℤ))
    (h : ∑ z ∈ obyazBez a X b Y, z ^ 2 + ∑ z ∈ obyazBez a' X' b' Y', z ^ 2
      ≤ ∑ z ∈ nech k, z ^ 2 + 4 * (k : ℤ) ^ 2) : False := by
  subst h0 h1
  have eX : X = ∅ := by rw [chet_zero] at hX; exact subset_empty.mp hX
  have eX' : X' = ∅ := card_eq_zero.mp cX'
  subst eX eX'
  have kv : ∀ {Z : Finset ℤ}, Z.card ≤ 2 → (∀ z ∈ Z, |z| ≤ 2 * (k : ℤ)) → ∑ z ∈ Z, z ^ 2 ≤ 8 * (k : ℤ) ^ 2 := by
    intro Z cZ hZ
    have h1 := sum_le_card_nsmul Z (fun z => z ^ 2) (4 * (k : ℤ) ^ 2) fun z hz => kvadrat_do (hZ z hz)
    rw [nsmul_eq_mul] at h1
    have h2 : (Z.card : ℤ) ≤ 2 := by exact_mod_cast cZ
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 4 * (k : ℤ) ^ 2 by positivity)
    linarith
  rw [sum_obyazBez hX hY, sum_obyazBez hX' hY'] at h
  simp only [sum_empty, sub_zero] at h
  have e1 := sq_obyaz 0 b
  have e2 := sq_obyaz (k + 1) b'
  have e3 := sq_nech k
  have y1 := kv cY nY
  have y2 := kv cY' nY'
  push_cast at e1 e2
  refine massa11 (k := k) (b := b) (b' := b') (by exact_mod_cast hk) (by omega) (by omega) (by omega) ?_
  linarith

end

end Granica
