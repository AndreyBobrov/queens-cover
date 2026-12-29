import Granica.Osnova10
import Granica.Vid11Vroz

/-!
# Вид 11: обязательные линии с вынутыми у края
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α β : ℤ}

/-- Обязательные линии одного семейства. Чётность p короткая. -/
theorem storona11 (hk : 587 ≤ k) {a b : ℕ} (ha : 1 ≤ a) {X Y : Finset ℤ} {p : ℤ} {r δ G c0 : ℚ}
    (hr : 2 * (a : ℚ) - 1 + 2 * b = 2 * k + r)
    (hv : (p = 0 ∧ 2 * (b : ℚ) - (2 * a - 1) = tau * k + δ) ∨
      (p = 1 ∧ (2 * (a : ℚ) - 1) - 2 * b = tau * k + δ))
    (hG : |r| + |δ| ≤ 2 * G) (hc0 : 0 ≤ c0) (hG1 : G ≤ 27/1000 * k) (hG2 : G + c0 ≤ 7/100 * k)
    (hX : X ⊆ chet a) (hY : Y ⊆ nech b) (cX : X.card ≤ 2) (cY : Y.card ≤ 2)
    (uX : ∀ z ∈ X, 2 * (a : ℚ) - 1 - c0 ≤ mo z) (uY : ∀ z ∈ Y, 2 * (b : ℚ) - c0 ≤ mo z) :
    k * (aD + aK) + ves0 * (r - X.card - Y.card) - (51/100 * G ^ 2 + 27/10 * (G + c0) + 1/2) / k - 1/400000
      ≤ ∑ z ∈ obyazBez a X b Y, vW k p z := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have r1 := le_abs_self r
  have r2 := neg_abs_le r
  have r3 := le_abs_self δ
  have r4 := neg_abs_le δ
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have pa := podryad_chet n
  have pb := podryad_nech b
  have ea : 2 * (n : ℚ) + 1 = 2 * ((n + 1 : ℕ) : ℚ) - 1 := by push_cast; ring
  rw [ea] at pa
  generalize 2 * ((n + 1 : ℕ) : ℚ) - 1 = s at *
  have vX : ∀ z ∈ X, s - c0 ≤ mo z ∧ mo z ≤ s := fun z hz => by
    refine ⟨uX z hz, ?_⟩
    have h1 := mem_chet.mp (hX hz)
    have h2 : |z| ≤ 2 * (n : ℤ) := by
      have h4 := abs_lt.mp h1.2; push_cast at h4; exact abs_le.mpr (by omega)
    have h3 : mo z ≤ 2 * (n : ℚ) := by unfold mo; exact_mod_cast h2
    linarith
  have vY : ∀ z ∈ Y, 2 * (b : ℚ) - c0 ≤ mo z ∧ mo z ≤ 2 * b := fun z hz => by
    refine ⟨uY z hz, ?_⟩
    have h1 := (mem_nech.mp (hY hz)).2
    have h3 : mo z < 2 * (b : ℚ) := by unfold mo; exact_mod_cast h1
    linarith
  have mK : ∀ z : ℤ, 35/100 ≤ mo z / (k : ℚ) → mo z / (k : ℚ) ≤ 1/2 →
      vK k z ≤ ves0 + 1/1000000 + 105/100 * |mo z / k - sig| := fun z h1 h2 => kor_kray h1 h2
  have mD : ∀ z : ℤ, 3/2 ≤ mo z / (k : ℚ) → mo z / (k : ℚ) ≤ 166/100 →
      vD k z ≤ ves0 + 3/10 * |mo z / k - rho| := fun z h1 h2 => dl_kray h1 h2
  -- два класса по отдельности
  have raz : obyazBez (n + 1) X b Y = (chet (n + 1) \ X) ∪ (nech b \ Y) := by
    ext z
    simp only [obyazBez, mem_sdiff, mem_union, mem_obyaz]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, fun h => h2 (Or.inl h)⟩
      · exact Or.inr ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨Or.inl h1, ?_⟩
        rintro (h | h)
        · exact h2 h
        · exact (Finset.disjoint_left.mp (disj_chet_nech (n + 1) b)) h1 (hY h)
      · refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · exact (Finset.disjoint_left.mp (disj_chet_nech (n + 1) b)) (hX h) h1
        · exact h2 h
  rw [raz, sum_union (disjoint_of_subset_left sdiff_subset
    (disjoint_of_subset_right sdiff_subset (disj_chet_nech (n + 1) b)))]
  unfold tau at hv
  rcases hv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · have e1 : ∑ z ∈ chet (n + 1) \ X, vW k 0 z = ∑ z ∈ chet (n + 1) \ X, vK k z :=
      sum_congr rfl fun z hz => ite_eq_left (mem_chet.mp (mem_sdiff.mp hz).1).1
    have e2 : ∑ z ∈ nech b \ Y, vW k 0 z = ∑ z ∈ nech b \ Y, vD k z :=
      sum_congr rfl fun z hz => ite_eq_right (by have := (mem_nech.mp (mem_sdiff.mp hz).1).1; omega)
    rw [e1, e2]
    exact dve_bez hk' (t := mo) (kor_klass hk pa (by linarith) (by linarith))
      (dl_klass hk pb (by linarith) (by linarith)) hr (by unfold tau; linarith) hG hc0 hG2
      hX hY cX cY vX vY (fun z _ => mK z) (fun z _ => mD z)
  · have e1 : ∑ z ∈ chet (n + 1) \ X, vW k 1 z = ∑ z ∈ chet (n + 1) \ X, vD k z :=
      sum_congr rfl fun z hz => ite_eq_right (by have := (mem_chet.mp (mem_sdiff.mp hz).1).1; omega)
    have e2 : ∑ z ∈ nech b \ Y, vW k 1 z = ∑ z ∈ nech b \ Y, vK k z :=
      sum_congr rfl fun z hz => ite_eq_left (mem_nech.mp (mem_sdiff.mp hz).1).1
    rw [e1, e2]
    have := dve_bez hk' (t := mo) (kor_klass hk pb (by linarith) (by linarith))
      (dl_klass hk pa (by linarith) (by linarith)) (show 2 * (b : ℚ) + s = 2 * k + r by linarith)
      (by unfold tau; linarith) hG hc0 hG2
      hY hX cY cX vY vX (fun z _ => mK z) (fun z _ => mD z)
    linarith

/-- Строение класса: δ лишних мест, вынутых не больше двух с каждой стороны, все у края.
`c` это 1 для чётного класса и 0 для нечётного: в классе 2m - c линий. -/
theorem kray11 {K : ℕ → Finset ℤ} {T c : ℕ} {P R : ℤ → Prop} {mD mS : ℕ} {X X' : Finset ℤ}
    (hK : Klass K k T P R (Iskl α β) mD mS X X')
    (hc : ∀ m, ∀ z ∈ K m, |z| % 2 = 1 - (c : ℤ)) (hc1 : c ≤ 1) :
    ∃ δ : ℕ, mD + mS = T + δ ∧
      ((δ = 0 ∧ X.card = 0 ∧ X'.card = 0) ∨
        (1 ≤ δ ∧ 1 ≤ X.card ∧ X.card ≤ 2 ∧ 1 ≤ X'.card ∧ X'.card ≤ 2 ∧ (c = 1 → 1 ≤ mD ∧ 1 ≤ mS))) ∧
      (∀ z ∈ X, 2 * (mD : ℤ) - c + 1 ≤ |z| + 2 * δ ∧ |z| ≤ 2 * (k : ℤ)) ∧
      (∀ z ∈ X', 2 * (mS : ℤ) - c + 1 ≤ |z| + 2 * δ ∧ |z| ≤ 2 * (k : ℤ)) := by
  rcases hK.tip with ⟨rfl, rfl, e⟩ | ⟨D0, hD, S0, hS, h, e1, e2, e3, e4, h1, h2⟩
  · exact ⟨0, by omega, Or.inl ⟨rfl, rfl, rfl⟩, by simp, by simp⟩
  · have p1 := hc _ _ (hK.subD hD)
    have p2 := hc _ _ (hK.subS hS)
    have n1 := abs_nonneg D0
    have n2 := abs_nonneg S0
    have sX : X ⊆ {S0 - α, β - S0} := fun D hD1 => by
      rw [mem_insert, mem_singleton]
      rcases (h1 D hD1).1 with e | e <;> omega
    have sX' : X' ⊆ {D0 + α, β - D0} := fun S hS1 => by
      rw [mem_insert, mem_singleton]
      rcases (h2 S hS1).1 with e | e <;> omega
    refine ⟨h + 1, by omega, Or.inr ⟨by omega, card_pos.mpr ⟨D0, hD⟩, (card_le_card sX).trans card_le_two,
      card_pos.mpr ⟨S0, hS⟩, (card_le_card sX').trans card_le_two, by omega⟩, ?_, ?_⟩
    · intro z hz
      obtain ⟨_, a1, a2⟩ := h1 z hz
      push_cast; omega
    · intro z hz
      obtain ⟨_, a1, a2⟩ := h2 z hz
      push_cast; omega

theorem ost_chet (m : ℕ) (z : ℤ) (h : z ∈ chet m) : |z| % 2 = 1 - ((1 : ℕ) : ℤ) := by
  have := (mem_chet.mp h).1; rw [Int.abs_eq_natAbs]; omega
theorem ost_nech (m : ℕ) (z : ℤ) (h : z ∈ nech m) : |z| % 2 = 1 - ((0 : ℕ) : ℤ) := by
  have := (mem_nech.mp h).1; rw [Int.abs_eq_natAbs]; omega

/-! ## Квадраты -/

/-- Оценка правой части для `otklon2`: главное Z и мелочь. -/
theorem T11 {k r r' Z T A : ℚ} (hk : 587 ≤ k) (h1 : |r| ≤ 5) (h2 : |r'| ≤ 5) (hZ : |Z| ≤ A * k ^ 2)
    (hT : T = Z - 2 * k * (r ^ 2 + r' ^ 2) - (r ^ 3 + r' ^ 3) / 3 + (8 * k + 4 * (r + r')) / 3) :
    |T| ≤ (A + 1/2) * k ^ 2 := by
  have k4 : 587 * k ≤ k ^ 2 := by
    rw [show k ^ 2 = k * k by ring]; exact mul_le_mul_of_nonneg_right hk (by linarith)
  have c : ∀ x : ℚ, |x| ≤ 5 → 0 ≤ k * x ^ 2 ∧ k * x ^ 2 ≤ 25 * k ∧ -125 ≤ x ^ 3 ∧ x ^ 3 ≤ 125 := fun x hx => by
    have a1 : x ^ 2 ≤ 5 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have a2 : |x ^ 3| ≤ 5 ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx 3
    have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ k by linarith)
    obtain ⟨a4, a5⟩ := abs_le.mp a2
    exact ⟨mul_nonneg (by linarith) (sq_nonneg x), by linarith, by linarith, by linarith⟩
  obtain ⟨b1, b2, b3, b4⟩ := c r h1
  obtain ⟨c1, c2, c3, c4⟩ := c r' h2
  obtain ⟨z1, z2⟩ := abs_le.mp hZ
  obtain ⟨d1, d2⟩ := abs_le.mp h1
  obtain ⟨d3, d4⟩ := abs_le.mp h2
  rw [hT, abs_le]
  constructor <;> linarith

/-- Суммы квадратов по множеству линий, модуль которых между lo и hi. -/
theorem kvadraty_mezhdu {X : Finset ℤ} {lo hi : ℚ} (h0 : 0 ≤ lo) (h : ∀ z ∈ X, lo ≤ mo z ∧ mo z ≤ hi) :
    X.card * lo ^ 2 ≤ ((∑ z ∈ X, z ^ 2 : ℤ) : ℚ) ∧ ((∑ z ∈ X, z ^ 2 : ℤ) : ℚ) ≤ X.card * hi ^ 2 := by
  have e : ((∑ z ∈ X, z ^ 2 : ℤ) : ℚ) = ∑ z ∈ X, mo z ^ 2 := by
    push_cast; exact sum_congr rfl fun z _ => (mo_sq z).symm
  rw [e]
  constructor
  · have := card_nsmul_le_sum X (fun z => mo z ^ 2) (lo ^ 2) fun z hz => pow_le_pow_left₀ h0 (h z hz).1 2
    rwa [nsmul_eq_mul] at this
  · have := sum_le_card_nsmul X (fun z => mo z ^ 2) (hi ^ 2) fun z hz =>
      pow_le_pow_left₀ (mo_nonneg z) (h z hz).2 2
    rwa [nsmul_eq_mul] at this

/-- Веса ферзей на нечётных столбцах и строках: чётность разности и суммы разные. -/
theorem ves11 (hk : 1 ≤ k) {B : Finset Kletka}
    (hb : ∀ q ∈ B, |q.1| ≤ 2 * (k : ℤ) ∧ |q.2| ≤ 2 * (k : ℤ) ∧ q.1 % 2 = 1 ∧ q.2 % 2 = 1)
    {p : ℤ} (hp : p = 0 ∨ p = 1) :
    ∑ q ∈ B, vO k q.1 + ∑ q ∈ B, vO k q.2 + ∑ q ∈ B, vW k p (polD q)
      + ∑ q ∈ B, vW k (1 - p) (polS q) ≤ B.card := by
  have h1 : ∑ q ∈ B, (vO k q.1 + vO k q.2 + vW k p (polD q) + vW k (1 - p) (polS q))
      ≤ ∑ q ∈ B, (1 : ℚ) := sum_le_sum fun q hq => by
    obtain ⟨h1, h2, h3, h4⟩ := hb q hq
    refine kletka_vW hk h1 h2 (by omega) ?_
    unfold polD polS
    rcases hp with rfl | rfl <;> omega
  rwa [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h1

/-- Лишние линии на доске. -/
theorem na_doske (h : Rasstanovka k Q) :
    (∀ q ∈ Q, |polD q| ≤ 2 * (k : ℤ)) ∧ ∀ q ∈ Q, |polS q| ≤ 2 * (k : ℤ) := by
  constructor
  · intro q hq
    obtain ⟨b1, b2⟩ := h.doska q hq
    rw [abs_le] at b1 b2 ⊢; unfold polD; omega
  · intro q hq
    obtain ⟨b1, b2⟩ := h.doska q hq
    rw [abs_le] at b1 b2 ⊢; unfold polS; omega

end

end Granica
