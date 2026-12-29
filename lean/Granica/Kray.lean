import Granica.Bolshie00

/-!
# Классы, у края которых вынуты линии

Вынутая линия у края класса весит почти столько же, сколько `ves0`, поэтому вынуть линию
и не считать её вовсе почти одно и то же (`dve_bez`).
Здесь же отклонение разности классов для видов 10 и 11 (`otklon2`) и суммы по классам `ost` вида 10.
-/

namespace Granica

open Finset

/-! ## Вес у края -/

theorem dl_kray {t : ℚ} (h1 : 3/2 ≤ t) (h2 : t ≤ 166/100) :
    vesDl t - lam / 2 * t ^ 2 ≤ ves0 + 3/10 * |t - rho| := by
  have h3 := dl_le_qo t
  unfold qo at h3
  unfold lam ves0 rho
  rcases abs_cases (t - 157735/100000) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith

theorem kor_kray {t : ℚ} (h1 : 35/100 ≤ t) (h2 : t ≤ 1/2) :
    vesKor t - lam / 2 * t ^ 2 ≤ ves0 + 1/1000000 + 105/100 * |t - sig| := by
  have h3 : vesKor t = g1 t := by
    unfold vesKor; rw [ite_eq_left (by linarith), max_eq_right (by unfold g1; nlinarith)]
  rw [h3]
  unfold g1 lam ves0 sig
  rcases abs_cases (t - 42265/100000) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith

/-- Сумма по множеству из не более чем двух линий. -/
theorem dve_max {X : Finset ℤ} (hX : X.card ≤ 2) {f : ℤ → ℚ} {m c : ℚ} (hc : 0 ≤ c)
    (h : ∀ z ∈ X, f z ≤ m + c) : ∑ z ∈ X, f z ≤ m * X.card + 2 * c := by
  have h1 := sum_le_card_nsmul X f (m + c) h
  rw [nsmul_eq_mul] at h1
  have h2 : (X.card : ℚ) ≤ 2 := by exact_mod_cast hX
  have h3 := mul_le_mul_of_nonneg_right h2 hc
  linarith [show (X.card : ℚ) * (m + c) = m * X.card + X.card * c by ring]

/-- Короткий класс A без X и длинный B без Y. `t z` это половинный номер по модулю. -/
theorem dve_bez {k : ℚ} (hk : 587 ≤ k) {A B X Y : Finset ℤ} {fK fD t : ℤ → ℚ} {s l r δ G c0 : ℚ}
    (hA : k * aK + ves0 * (s - sig * k) - 51/100 * (s - sig * k) ^ 2 / k ≤ ∑ z ∈ A, fK z)
    (hB : k * aD + ves0 * (l - rho * k) - 5/10 / k ≤ ∑ z ∈ B, fD z)
    (h1 : s + l = 2 * k + r) (h2 : l - s = tau * k + δ) (hG : |r| + |δ| ≤ 2 * G) (hc0 : 0 ≤ c0)
    (hG2 : G + c0 ≤ 7/100 * k) (hX : X ⊆ A) (hY : Y ⊆ B) (cX : X.card ≤ 2) (cY : Y.card ≤ 2)
    (uX : ∀ z ∈ X, s - c0 ≤ t z ∧ t z ≤ s) (uY : ∀ z ∈ Y, l - c0 ≤ t z ∧ t z ≤ l)
    (mK : ∀ z ∈ X, 35/100 ≤ t z / k → t z / k ≤ 1/2 → fK z ≤ ves0 + 1/1000000 + 105/100 * |t z / k - sig|)
    (mD : ∀ z ∈ Y, 3/2 ≤ t z / k → t z / k ≤ 166/100 → fD z ≤ ves0 + 3/10 * |t z / k - rho|) :
    k * (aD + aK) + ves0 * (r - X.card - Y.card) - (51/100 * G ^ 2 + 27/10 * (G + c0) + 1/2) / k - 1/400000
      ≤ ∑ z ∈ A \ X, fK z + ∑ z ∈ B \ Y, fD z := by
  have h0 : 0 < k := by linarith
  have r1 := le_abs_self r
  have r2 := neg_abs_le r
  have r3 := le_abs_self δ
  have r4 := neg_abs_le δ
  have hG0 : 0 ≤ G := by linarith [abs_nonneg r, abs_nonneg δ]
  unfold tau at h2
  have e1 : s - sig * k = (r - δ) / 2 := by unfold sig; linarith
  have e2 : l - rho * k = (r + δ) / 2 := by unfold rho; linarith
  -- вынутые линии
  have d0 : 0 ≤ (G + c0) / k := div_nonneg (by linarith) h0.le
  have bX : ∀ z ∈ X, |t z / k - sig| ≤ (G + c0) / k := by
    intro z hz
    obtain ⟨a1, a2⟩ := uX z hz
    have : t z / k - sig = (t z - sig * k) / k := by field_simp
    rw [this, abs_div, abs_of_pos h0]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) h0.le
  have bY : ∀ z ∈ Y, |t z / k - rho| ≤ (G + c0) / k := by
    intro z hz
    obtain ⟨a1, a2⟩ := uY z hz
    have : t z / k - rho = (t z - rho * k) / k := by field_simp
    rw [this, abs_div, abs_of_pos h0]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) h0.le
  have d1 : (G + c0) / k ≤ 7/100 := by rwa [div_le_iff₀ h0]
  have sX := dve_max cX (f := fK) (m := ves0) (c := 1/1000000 + 105/100 * ((G + c0) / k)) (by linarith)
    (fun z hz => by
      have b1 := bX z hz
      obtain ⟨b2, b3⟩ := abs_le.mp (b1.trans d1)
      unfold sig at b2 b3
      have := mK z hz (by linarith) (by linarith)
      linarith)
  have sY := dve_max cY (f := fD) (m := ves0) (c := 3/10 * ((G + c0) / k)) (by linarith)
    (fun z hz => by
      have b1 := bY z hz
      obtain ⟨b2, b3⟩ := abs_le.mp (b1.trans d1)
      unfold rho at b2 b3
      have := mD z hz (by linarith) (by linarith)
      linarith)
  have q1 := sum_sdiff (f := fK) hX
  have q2 := sum_sdiff (f := fD) hY
  rw [e1] at hA
  rw [e2] at hB
  have hsq : ((r - δ) / 2) ^ 2 ≤ G ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
  have hsq2 := div_le_div_of_nonneg_right hsq h0.le
  have e3 : 51/100 * ((r - δ) / 2) ^ 2 / k = 51/100 * (((r - δ) / 2) ^ 2 / k) := by ring
  have e4 : (51/100 * G ^ 2 + 27/10 * (G + c0) + 1/2) / k
      = 51/100 * (G ^ 2 / k) + 27/10 * ((G + c0) / k) + 5/10 / k := by ring
  rw [e3] at hA
  rw [e4]
  linarith

/-- Запись поправки, когда G = c + k/10⁶. -/
theorem popravka2 {k c c0 j : ℚ} (hc : 0 ≤ c) (hk : 1 ≤ k) (hj : 1 / k = j) :
    (51/100 * (c + 1/1000000 * k) ^ 2 + 27/10 * (c + 1/1000000 * k + c0) + 1/2) / k
      ≤ (51/100 * c ^ 2 + 27/10 * (c + c0) + 1/2) * j + (2 * c + 3) / 1000000 + k / 1000000000000 := by
  have h0 : 0 < k := by linarith
  subst hj
  have : (51/100 * (c + 1/1000000 * k) ^ 2 + 27/10 * (c + 1/1000000 * k + c0) + 1/2) / k
      = (51/100 * c ^ 2 + 27/10 * (c + c0) + 1/2) * (1 / k) + (51/50 * c + 27/10) / 1000000
        + 51/100 * k / 1000000000000 := by field_simp; ring
  rw [this]; linarith

/-! ## Отклонение разности классов -/

/-- M v² + M' v'² близко к (16/3)k³, где M и M' около 2k, а v' отличается от v не больше чем на w. -/
theorem otklon2 {k v v' M M' T A w β : ℚ} (hk : 587 ≤ k) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hvv : |v' - v| ≤ w) (hw2 : w ≤ 10)
    (hM : 2 * k - 6 ≤ M ∧ M ≤ 2 * k + 6) (hM' : 2 * k - 6 ≤ M' ∧ M' ≤ 2 * k + 6)
    (h : M * v ^ 2 + M' * v' ^ 2 = 16/3 * k ^ 3 + T)
    (hT : |T| ≤ A * k ^ 2) (hβ : A + 17 ≤ 91/10 * β) (hA : 0 ≤ A) (hβ2 : β ≤ 25) :
    |v - tau * k| ≤ β + w + 1/1000000 * k := by
  obtain ⟨t1, t2⟩ := abs_le.mp hT
  obtain ⟨w1, w2⟩ := abs_le.mp hvv
  have h0 : 0 < k := by linarith
  have hβ0 : 17/10 ≤ β := by linarith
  have k2 : 0 < k ^ 2 := by positivity
  have k3 : 587 * k ^ 2 ≤ k ^ 3 := by
    rw [show k ^ 3 = k * k ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hk k2.le
  have k4 : 587 * k ≤ k ^ 2 := by
    rw [show k ^ 2 = k * k by ring]; exact mul_le_mul_of_nonneg_right hk h0.le
  have kb : β * k ≤ 25 * k := mul_le_mul_of_nonneg_right hβ2 h0.le
  have kb2 : (A + 17) * k ^ 2 ≤ 91/10 * β * k ^ 2 := mul_le_mul_of_nonneg_right hβ k2.le
  have kb3 : β * k ^ 2 ≤ 25 * k ^ 2 := mul_le_mul_of_nonneg_right hβ2 k2.le
  have kb4 : 587 * (β * k) ≤ β * k ^ 2 := by
    rw [show β * k ^ 2 = β * k * k by ring, mul_comm 587]
    exact mul_le_mul_of_nonneg_left hk (mul_nonneg (by linarith) h0.le)
  unfold tau
  rw [abs_le]
  constructor
  · by_contra hn
    set u := (11547/10000 - 1/1000000) * k - β with hu
    have u0 : 10 ≤ u := by rw [hu]; linarith
    have a1 : v ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hv (by linarith) 2
    have a2 : v' ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
    have b1 : M * v ^ 2 ≤ (2 * k + 6) * u ^ 2 :=
      mul_le_mul hM.2 a1 (sq_nonneg _) (by linarith)
    have b2 : M' * v' ^ 2 ≤ (2 * k + 6) * u ^ 2 :=
      mul_le_mul hM'.2 a2 (sq_nonneg _) (by linarith)
    have e : (4 * k + 12) * u ^ 2 = 4 * (11547/10000 - 1/1000000) ^ 2 * k ^ 3
        + 12 * (11547/10000 - 1/1000000) ^ 2 * k ^ 2
        - 8 * (11547/10000 - 1/1000000) * (β * k ^ 2) - 24 * (11547/10000 - 1/1000000) * (β * k)
        + 4 * β * (β * k) + 12 * β ^ 2 := by rw [hu]; ring
    have b3 : β * (β * k) ≤ 25 * (β * k) := mul_le_mul_of_nonneg_right hβ2 (mul_nonneg (by linarith) h0.le)
    have b4 : β ^ 2 ≤ 625 := by nlinarith
    linarith
  · by_contra hn
    set u := (11547/10000 + 1/1000000) * k + β with hu
    have u0 : 0 ≤ u := by rw [hu]; nlinarith
    have a1 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ u0 (by linarith) 2
    have a2 : u ^ 2 ≤ v' ^ 2 := pow_le_pow_left₀ u0 (by linarith) 2
    have b1 : (2 * k - 6) * u ^ 2 ≤ M * v ^ 2 := mul_le_mul hM.1 a1 (sq_nonneg _) (by linarith)
    have b2 : (2 * k - 6) * u ^ 2 ≤ M' * v' ^ 2 := mul_le_mul hM'.1 a2 (sq_nonneg _) (by linarith)
    have e : (4 * k - 12) * u ^ 2 = 4 * (11547/10000 + 1/1000000) ^ 2 * k ^ 3
        - 12 * (11547/10000 + 1/1000000) ^ 2 * k ^ 2
        + 8 * (11547/10000 + 1/1000000) * (β * k ^ 2) - 24 * (11547/10000 + 1/1000000) * (β * k)
        + 4 * (β ^ 2 * k) - 12 * β ^ 2 := by rw [hu]; ring
    have b3 : 0 ≤ β ^ 2 * k := by positivity
    have b4 : β ^ 2 ≤ 625 := by nlinarith
    linarith

end Granica
