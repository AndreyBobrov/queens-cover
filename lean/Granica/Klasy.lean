import Granica.Summy

/-!
# Сколько весит целый класс линий

`rho` ≈ 1 + 1/√3 и `sig` = 2 - rho: доли длинного и короткого класса. Класс из l длинных линий
весит не меньше прямой по l, класс из s коротких не меньше прямой с малой квадратичной поправкой.
Наклон у обеих прямых один и тот же, 0,2899, для этого и выбран сдвиг `lam`.
-/

namespace Granica

open Finset

def rho : ℚ := 157735/100000
def sig : ℚ := 42265/100000
/-- Вес одной линии у края класса. -/
def ves0 : ℚ := 2899/10000
/-- Среднее на ось, на длинный и на короткий класс. -/
def aO : ℚ := 2201475/10000000
def aD : ℚ := 379378/1000000
def aK : ℚ := 181725/1000000

/-- Чётные или нечётные номера подряд, l штук. -/
def Podryad (A : Finset ℤ) (l : ℚ) : Prop :=
  (∃ a : ℕ, A = chet (a + 1) ∧ l = 2 * a + 1) ∨ ∃ b : ℕ, A = nech b ∧ l = 2 * b

theorem podryad_chet (a : ℕ) : Podryad (chet (a + 1)) (2 * a + 1) := Or.inl ⟨a, rfl, rfl⟩
theorem podryad_nech (b : ℕ) : Podryad (nech b) (2 * b) := Or.inr ⟨b, rfl, rfl⟩

theorem Podryad.nonneg {A : Finset ℤ} {l : ℚ} (h : Podryad A l) : 0 ≤ l := by
  rcases h with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ <;> positivity

theorem Podryad.sq {A : Finset ℤ} {l : ℚ} (h : Podryad A l) :
    ∑ z ∈ A, mo z ^ 2 = (l ^ 3 - l) / 3 := by
  have e : ∑ z ∈ A, mo z ^ 2 = ((∑ z ∈ A, z ^ 2 : ℤ) : ℚ) := by
    push_cast; exact sum_congr rfl fun z _ => mo_sq z
  rw [e]
  rcases h with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
  · have h := congrArg (Int.cast : ℤ → ℚ) (sq_chet (a + 1))
    push_cast at h ⊢; linarith
  · have h := congrArg (Int.cast : ℤ → ℚ) (sq_nech b)
    push_cast at h ⊢; linarith

theorem Podryad.chislo {A : Finset ℤ} {l : ℚ} (h : Podryad A l) : (A.card : ℚ) = l := by
  rcases h with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
  · rw [card_chet, show 2 * (a + 1) - 1 = 2 * a + 1 by omega]; push_cast; ring
  · rw [card_nech]; push_cast; ring

/-- Сумма любого сдвинутого веса: вес и квадраты отдельно. -/
theorem summa_sdvig (A : Finset ℤ) (f : ℚ → ℚ) (K c : ℚ) :
    ∑ z ∈ A, (f (mo z / K) - c * (mo z / K) ^ 2)
      = ∑ z ∈ A, f (mo z / K) - c / K ^ 2 * ∑ z ∈ A, mo z ^ 2 := by
  rw [sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun z _ => by ring

/-! ## Столбцы и строки -/

theorem FC_odin : 150014503/1000000000 ≤ FC 1 := by
  rw [FC4 1 (by norm_num [u3]) le_rfl]
  norm_num [PH, PS, P0, u1, u2, u3]

/-- Все нечётные столбцы. -/
theorem osi_nech {k : ℕ} (hk : 587 ≤ k) :
    2 * (k : ℚ) * aO - 4/10 / k ≤ ∑ x ∈ nech k, vO k x := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  have h1 := summa_nech (f := vesOsi) (F := FC) (K := 2 * k) (R := 1) FC_nol
    (fun j hj hR => shagC (by linarith) j hj hR) (by linarith) k (by rw [div_self (by linarith)])
  rw [div_self (by linarith)] at h1
  have h2 := (podryad_nech k).sq
  have e : ∑ x ∈ nech k, vO k x = ∑ x ∈ nech k, vesOsi (mo x / (2 * k))
      + lam / (2 * k) ^ 2 * ∑ z ∈ nech k, mo z ^ 2 := by
    have := summa_sdvig (nech k) vesOsi (2 * k) (-lam)
    simp only [neg_mul, sub_neg_eq_add, neg_div] at this
    exact this
  rw [e, h2]
  have h3 : lam / (2 * k) ^ 2 * (((2 * k : ℚ) ^ 3 - 2 * k) / 3) = 2 * k * (lam / 3) - lam / 6 / k := by
    field_simp; ring
  have h4 : 2 * (k : ℚ) * (21419 / 30000 / (2 * k) ^ 2 + eta) = 21419/60000 / k + 2 * k * eta := by
    field_simp; ring
  rw [h4] at h1
  rw [h3]
  have h5 : 4/10 / (k : ℚ) = 4/10 * (1 / k) := by ring
  have h6 : lam / 6 / (k : ℚ) = lam / 6 * (1 / k) := by ring
  have h7 : 21419/60000 / (k : ℚ) = 21419/60000 * (1 / k) := by ring
  have h8 : 0 ≤ 1 / (k : ℚ) := by positivity
  rw [h5, h6]; rw [h7] at h1
  have h9 := mul_le_mul_of_nonneg_left FC_odin (show 0 ≤ 2 * (k : ℚ) by linarith)
  unfold aO; unfold lam; unfold eta at h1
  linarith

/-- Все чётные столбцы: из-за крайних ±2k на `lam` больше. -/
theorem osi_chet {k : ℕ} (hk : 587 ≤ k) :
    2 * (k : ℚ) * aO + lam - 65/100 / k ≤ ∑ x ∈ chet (k + 1), vO k x := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  set K : ℚ := ((n + 1 : ℕ) : ℚ) with hKdef
  have hn : (n : ℚ) = K - 1 := by rw [hKdef]; push_cast; ring
  have h8 : 0 ≤ 1 / K := by positivity
  have hR : (2 * (n : ℚ) + 1) / (2 * K) = 1 - 1 / (2 * K) := by rw [hn]; field_simp; ring
  have h1 := summa_chet (f := vesOsi) (F := FC) (K := 2 * K) (R := 1) (nachaloC (by linarith))
    (fun j hj hR => shagC (by linarith) j hj hR) (by linarith) n
    (by rw [hR]; have : 0 ≤ 1 / (2 * K) := by positivity
        linarith)
  rw [hR] at h1
  -- площадь у самого края мала
  have hsm : 1 / (2 * K) ≤ 1/500 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 := FC_pH (1 - 1 / (2 * K)) 1 (by linarith) (by linarith [show 0 ≤ 1 / (2 * K) by positivity]) le_rfl
  have h3 : 2 * K * (PH 1 - PH (1 - 1 / (2 * K)) + eta * (1 - (1 - 1 / (2 * K))))
      ≤ pH 1 + 28/100 / K + eta := by
    have : 2 * K * (PH 1 - PH (1 - 1 / (2 * K)) + eta * (1 - (1 - 1 / (2 * K))))
        = pH 1 + 12249/10000 * 4516/10000 / (2 * K) - 12249/30000 / (2 * K) ^ 2 + eta := by
      unfold PH pH; field_simp; ring
    rw [this]
    have a1 : 0 ≤ 12249/30000 / (2 * K) ^ 2 := by positivity
    have a2 : (12249/10000 * 4516/10000 : ℚ) / (2 * K) = 12249/10000 * 2258/10000 * (1 / K) := by
      field_simp; ring
    have a3 : 28/100 / K = 28/100 * (1 / K) := by ring
    rw [a2, a3]; linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * K by linarith)
  have hs := (podryad_chet (n + 1)).sq
  have e : ∑ x ∈ chet (n + 1 + 1), vO (n + 1) x = ∑ x ∈ chet (n + 1 + 1), vesOsi (mo x / (2 * K))
      + lam / (2 * K) ^ 2 * ∑ z ∈ chet (n + 1 + 1), mo z ^ 2 := by
    have := summa_sdvig (chet (n + 1 + 1)) vesOsi (2 * K) (-lam)
    simp only [neg_mul, sub_neg_eq_add, neg_div] at this
    exact this
  have e2 : ∑ x ∈ chet (n + 1 + 1), vesOsi (mo x / (2 * K))
      = 2 * pH 1 + ∑ x ∈ chet (n + 1), vesOsi (mo x / (2 * K)) := by
    have e3 : mo (2 * ((n : ℤ) + 1)) / (2 * K) = 1 := by
      have : mo (2 * ((n : ℤ) + 1)) = 2 * K := by
        rw [show (2 * ((n : ℤ) + 1)) = ((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring, mo_nat, hKdef]
        push_cast; ring
      rw [this]; exact div_self (by linarith)
    have e4 : vesOsi 1 = pH 1 := by norm_num [vesOsi, p0, pH, ps]
    rw [sum_chet_succ, mo_neg, e3, e4]; ring
  rw [e, e2, hs]
  have h5 : lam / (2 * K) ^ 2 * (((2 * K + 1) ^ 3 - (2 * K + 1)) / 3)
      = 2 * K * (lam / 3) + lam + lam / 3 / K := by field_simp; ring
  rw [← hKdef, h5]
  have h6 : (2 * (n : ℚ) + 1) * (21419 / 30000 / (2 * K) ^ 2 + eta)
      ≤ 21419/60000 / K + 2 * K * eta - eta := by
    rw [hn]
    have : (2 * (K - 1) + 1) * (21419 / 30000 / (2 * K) ^ 2 + eta)
        = 21419/60000 / K + 2 * K * eta - eta - 21419/120000 / K ^ 2 := by field_simp; ring
    rw [this]; have : 0 ≤ 21419/120000 / K ^ 2 := by positivity
    linarith
  have h9 := mul_le_mul_of_nonneg_left FC_odin (show 0 ≤ 2 * K by linarith)
  have b1 : 21419/60000 / K = 21419/60000 * (1 / K) := by ring
  have b2 : lam / 3 / K = lam / 3 * (1 / K) := by ring
  have b3 : 65/100 / K = 65/100 * (1 / K) := by ring
  have b4 : 28/100 / K = 28/100 * (1 / K) := by ring
  rw [b1] at h6
  rw [b4] at h3
  rw [b2, b3]
  have b5 : 0 ≤ pH 1 := by norm_num [pH]
  unfold aO; unfold lam; unfold eta at *
  linarith

/-! ## Длинный и короткий класс -/

/-- Площадь FL минус сдвиг лежит выше касательной. -/
theorem dl_kasat {x : ℚ} (h1 : 133/100 ≤ x) (h2 : x ≤ 21/10) :
    aD + 6/10000000 + ves0 * (x - rho) ≤ FL x - lam / 6 * x ^ 3 := by
  rw [FL3 x (by unfold t2; linarith) (by linarith)]
  have h3 := mul_nonneg (sq_nonneg (x - rho)) (sub_nonneg.mpr h1)
  unfold rho at h3
  norm_num [aD, ves0, rho, lam, QO, QM, QI, t1, t2]
  nlinarith [sq_nonneg (x - 157735/100000)]

theorem kor_kasat {y : ℚ} (h1 : 39/100 ≤ y) (h2 : y ≤ 45/100) :
    aK + ves0 * (y - sig) - 51/100 * (y - sig) ^ 2 ≤ y / 2 - (21419/60000 + lam / 6) * y ^ 3 := by
  have h3 := mul_nonneg (sq_nonneg (y - sig)) (sub_nonneg.mpr h2)
  unfold sig at h3
  unfold aK ves0 sig lam
  nlinarith [sq_nonneg (y - 42265/100000)]

theorem kor_ge_g1 {t : ℚ} (h : 0 ≤ t) : g1 t ≤ vesKor t := by
  unfold vesKor; split_ifs with h1 h2
  · exact le_max_right _ _
  · unfold g1; nlinarith
  · have : 0 ≤ g2 t := by unfold g2; positivity
    refine le_trans ?_ this
    unfold g1; nlinarith

/-- Длинный класс из l линий. -/
theorem dl_klass {k : ℕ} (hk : 587 ≤ k) {A : Finset ℤ} {l : ℚ} (hA : Podryad A l)
    (h1 : 133/100 * (k : ℚ) ≤ l) (h2 : l ≤ 21/10 * k) :
    k * aD + ves0 * (l - rho * k) - 5/10 / k ≤ ∑ z ∈ A, vD k z := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  have hx1 : 133/100 ≤ l / k := by rwa [le_div_iff₀ h0]
  have hx2 : l / k ≤ 21/10 := by rwa [div_le_iff₀ h0]
  have hs : (k : ℚ) * FL (l / k) - l * (12249/60000 / (k : ℚ) ^ 2 + eta) ≤ ∑ z ∈ A, vesDl (mo z / k) := by
    rcases hA with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact summa_chet (R := 3) (nachaloL (by linarith))
        (fun j hj hR => shagL (by linarith) j hj hR) h0 a (by linarith)
    · exact summa_nech (R := 3) FL_nol
        (fun j hj hR => shagL (by linarith) j hj hR) h0 b (by linarith)
  have e : ∑ z ∈ A, vD k z = ∑ z ∈ A, vesDl (mo z / k) - lam / 2 / (k : ℚ) ^ 2 * ((l ^ 3 - l) / 3) := by
    rw [← hA.sq]; exact summa_sdvig A vesDl k (lam / 2)
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left (dl_kasat hx1 hx2) h0.le
  obtain ⟨x, rfl⟩ : ∃ x, l = x * k := ⟨l / k, by field_simp⟩
  rw [mul_div_assoc, div_self h0.ne', mul_one] at hx1 hx2 h3 hs
  have e1 : lam / 2 / (k : ℚ) ^ 2 * (((x * k) ^ 3 - x * k) / 3)
      = k * (lam / 6 * x ^ 3) - lam / 6 * x * (1 / k) := by field_simp; ring
  have e2 : x * k * (12249/60000 / (k : ℚ) ^ 2 + eta) = 12249/60000 * x * (1 / k) + x * k * eta := by
    field_simp
  have e3 : 5/10 / (k : ℚ) = 5/10 * (1 / k) := by ring
  rw [e2] at hs
  rw [e1, e3]
  have h8 : 0 ≤ 1 / (k : ℚ) := by positivity
  have h9 := mul_le_mul_of_nonneg_right hx2 h8
  have h10 := mul_nonneg (show 0 ≤ x by linarith) h8
  have h11 := mul_le_mul_of_nonneg_right hx2 h0.le
  have h12 : x * k * eta ≤ 6/10000000 * k := by unfold eta; linarith
  have h13 : 0 ≤ lam / 6 * x * (1 / k) := by
    have : 0 ≤ lam / 6 := by norm_num [lam]
    rw [mul_assoc]; exact mul_nonneg this h10
  linarith [show (k : ℚ) * (aD + 6/10000000 + ves0 * (x - rho))
    = k * aD + 6/10000000 * k + ves0 * (x * k - rho * k) by ring]

/-- Короткий класс из s линий. -/
theorem kor_klass {k : ℕ} (hk : 587 ≤ k) {A : Finset ℤ} {s : ℚ} (hA : Podryad A s)
    (h1 : 39/100 * (k : ℚ) ≤ s) (h2 : s ≤ 45/100 * k) :
    k * aK + ves0 * (s - sig * k) - 51/100 * (s - sig * k) ^ 2 / k ≤ ∑ z ∈ A, vK k z := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  have hx1 : 39/100 ≤ s / k := by rwa [le_div_iff₀ h0]
  have hx2 : s / k ≤ 45/100 := by rwa [div_le_iff₀ h0]
  have hs : ∑ z ∈ A, (1/2 - 21419/20000 * (mo z / k) ^ 2) ≤ ∑ z ∈ A, vesKor (mo z / k) :=
    sum_le_sum fun z _ => kor_ge_g1 (div_nonneg (mo_nonneg z) h0.le)
  have e0 := summa_sdvig A (fun _ => 1/2) k (21419/20000)
  simp only [sum_const, nsmul_eq_mul, hA.chislo, hA.sq] at e0
  rw [e0] at hs
  have e : ∑ z ∈ A, vK k z = ∑ z ∈ A, vesKor (mo z / k) - lam / 2 / (k : ℚ) ^ 2 * ((s ^ 3 - s) / 3) := by
    rw [← hA.sq]; exact summa_sdvig A vesKor k (lam / 2)
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left (kor_kasat hx1 hx2) h0.le
  obtain ⟨y, rfl⟩ : ∃ y, s = y * k := ⟨s / k, by field_simp⟩
  rw [mul_div_assoc, div_self h0.ne', mul_one] at hx1 hx2 h3
  have h8 : 0 ≤ 1 / (k : ℚ) := by positivity
  have h10 := mul_nonneg (show 0 ≤ y by linarith) h8
  have e1 : lam / 2 / (k : ℚ) ^ 2 * (((y * k) ^ 3 - y * k) / 3)
      = k * (lam / 6 * y ^ 3) - lam / 6 * (y * (1 / k)) := by field_simp; ring
  have e2 : 21419/20000 / (k : ℚ) ^ 2 * (((y * k) ^ 3 - y * k) / 3)
      = k * (21419/60000 * y ^ 3) - 21419/60000 * (y * (1 / k)) := by field_simp; ring
  have e3 : 51/100 * (y * k - sig * k) ^ 2 / (k : ℚ) = k * (51/100 * (y - sig) ^ 2) := by
    field_simp
  rw [e2] at hs
  rw [e1, e3]
  have h13 : 0 ≤ lam / 6 * (y * (1 / k)) := mul_nonneg (by norm_num [lam]) h10
  linarith [show (k : ℚ) * (aK + ves0 * (y - sig) - 51/100 * (y - sig) ^ 2)
    = k * aK + ves0 * (y * k - sig * k) - k * (51/100 * (y - sig) ^ 2) by ring]

end Granica
