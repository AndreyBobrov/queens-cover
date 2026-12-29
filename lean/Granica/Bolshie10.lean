import Granica.Kray

/-!
# Большие доски, вид 10

`net10`: при k >= 587 (все доски больше 2345) расстановки вида 10 нет.
Диагонали здесь нечётные, номера не половинные, поэтому делим на 2k.
-/

namespace Granica

open Finset

def uK (k : ℕ) (z : ℤ) : ℚ := vesKor (mo z / (2 * k)) - lam / 2 * (mo z / (2 * k)) ^ 2
def uD (k : ℕ) (z : ℤ) : ℚ := vesDl (mo z / (2 * k)) - lam / 2 * (mo z / (2 * k)) ^ 2
/-- Вес нечётной диагонали: короткий класс это остаток p по модулю 4. -/
def uW (k : ℕ) (p : ℤ) (z : ℤ) : ℚ := if z % 4 = p then uK k z else uD k z

section
variable {k : ℕ}

/-! ## Классы `ost` -/

theorem sq_mo_ost {c : ℤ} (hc : c = 1 ∨ c = 3) (b : ℕ) :
    ∑ z ∈ ost c b, mo z ^ 2 = (4 * (b : ℚ) ^ 3 - b) / 3 := by
  have e : ∑ z ∈ ost c b, mo z ^ 2 = ((∑ z ∈ ost c b, z ^ 2 : ℤ) : ℚ) := by
    push_cast; exact sum_congr rfl fun z _ => mo_sq z
  have h := congrArg (Int.cast : ℤ → ℚ) (sq_ost hc b)
  rw [e]; push_cast at h ⊢; linarith

theorem dl_ost (hk : 587 ≤ k) {c : ℤ} (hc : c = 1 ∨ c = 3) {b : ℕ}
    (h1 : 133/100 * (k : ℚ) ≤ b) (h2 : (b : ℚ) ≤ 21/10 * k) :
    k * aD + ves0 * (b - rho * k) - 5/10 / k ≤ ∑ z ∈ ost c b, uD k z := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  have hx1 : 133/100 ≤ (b : ℚ) / k := by rwa [le_div_iff₀ h0]
  have hx2 : (b : ℚ) / k ≤ 21/10 := by rwa [div_le_iff₀ h0]
  have e0 : 2 * (b : ℚ) / (2 * k) = b / k := mul_div_mul_left _ _ (by norm_num)
  have hs := summa_ost (f := vesDl) (F := FL) (K := 2 * k) (R := 3) FL_nol hc
    (fun j hj hR => shagL (by linarith) j hj hR) (by linarith) b (by rw [e0]; linarith)
  rw [e0, show 2 * (k : ℚ) / 2 = k by ring] at hs
  have e : ∑ z ∈ ost c b, uD k z = ∑ z ∈ ost c b, vesDl (mo z / (2 * k))
      - lam / 2 / (2 * (k : ℚ)) ^ 2 * ((4 * (b : ℚ) ^ 3 - b) / 3) := by
    rw [← sq_mo_ost hc]; exact summa_sdvig _ vesDl (2 * k) (lam / 2)
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left (dl_kasat hx1 hx2) h0.le
  generalize (b : ℚ) = y at *
  obtain ⟨x, rfl⟩ : ∃ x, y = x * k := ⟨y / k, by field_simp⟩
  rw [mul_div_assoc, div_self h0.ne', mul_one] at hx1 hx2 h3 hs
  have e1 : lam / 2 / (2 * (k : ℚ)) ^ 2 * ((4 * (x * k) ^ 3 - x * k) / 3)
      = k * (lam / 6 * x ^ 3) - lam / 24 * (x * (1 / k)) := by field_simp; ring
  have e2 : x * k * (12249/60000 / (2 * (k : ℚ)) ^ 2 + eta)
      = 12249/240000 * (x * (1 / k)) + x * k * eta := by field_simp; ring
  have e3 : 5/10 / (k : ℚ) = 5/10 * (1 / k) := by ring
  rw [e2] at hs
  rw [e1, e3]
  have h8 : 0 ≤ 1 / (k : ℚ) := by positivity
  have h9 := mul_le_mul_of_nonneg_right hx2 h8
  have h10 := mul_nonneg (show 0 ≤ x by linarith) h8
  have h11 := mul_le_mul_of_nonneg_right hx2 h0.le
  have h12 : x * k * eta ≤ 6/10000000 * k := by unfold eta; linarith
  have h13 : 0 ≤ lam / 24 * (x * (1 / k)) := mul_nonneg (by norm_num [lam]) h10
  linarith [show (k : ℚ) * (aD + 6/10000000 + ves0 * (x - rho))
    = k * aD + 6/10000000 * k + ves0 * (x * k - rho * k) by ring]

theorem kor_ost (hk : 587 ≤ k) {c : ℤ} (hc : c = 1 ∨ c = 3) {b : ℕ}
    (h1 : 39/100 * (k : ℚ) ≤ b) (h2 : (b : ℚ) ≤ 45/100 * k) :
    k * aK + ves0 * (b - sig * k) - 51/100 * (b - sig * k) ^ 2 / k ≤ ∑ z ∈ ost c b, uK k z := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  have hx1 : 39/100 ≤ (b : ℚ) / k := by rwa [le_div_iff₀ h0]
  have hx2 : (b : ℚ) / k ≤ 45/100 := by rwa [div_le_iff₀ h0]
  have hs : ∑ z ∈ ost c b, (1/2 - 21419/20000 * (mo z / (2 * k)) ^ 2)
      ≤ ∑ z ∈ ost c b, vesKor (mo z / (2 * k)) :=
    sum_le_sum fun z _ => kor_ge_g1 (div_nonneg (mo_nonneg z) (by linarith))
  have e0 := summa_sdvig (ost c b) (fun _ => 1/2) (2 * k) (21419/20000)
  simp only [sum_const, nsmul_eq_mul, card_ost hc, sq_mo_ost hc] at e0
  rw [e0] at hs
  have e : ∑ z ∈ ost c b, uK k z = ∑ z ∈ ost c b, vesKor (mo z / (2 * k))
      - lam / 2 / (2 * (k : ℚ)) ^ 2 * ((4 * (b : ℚ) ^ 3 - b) / 3) := by
    rw [← sq_mo_ost hc]; exact summa_sdvig _ vesKor (2 * k) (lam / 2)
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left (kor_kasat hx1 hx2) h0.le
  clear e0 e
  generalize (b : ℚ) = x at *
  obtain ⟨y, rfl⟩ : ∃ y, x = y * k := ⟨x / k, by field_simp⟩
  rw [mul_div_assoc, div_self h0.ne', mul_one] at hx1 hx2 h3
  have h8 : 0 ≤ 1 / (k : ℚ) := by positivity
  have h10 := mul_nonneg (show 0 ≤ y by linarith) h8
  have e1 : lam / 2 / (2 * (k : ℚ)) ^ 2 * ((4 * (y * k) ^ 3 - y * k) / 3)
      = k * (lam / 6 * y ^ 3) - lam / 24 * (y * (1 / k)) := by field_simp; ring
  have e2 : 21419/20000 / (2 * (k : ℚ)) ^ 2 * ((4 * (y * k) ^ 3 - y * k) / 3)
      = k * (21419/60000 * y ^ 3) - 21419/240000 * (y * (1 / k)) := by field_simp; ring
  have e3 : 51/100 * (y * k - sig * k) ^ 2 / (k : ℚ) = k * (51/100 * (y - sig) ^ 2) := by
    field_simp
  rw [e2] at hs
  rw [e1, e3]
  have h13 : 0 ≤ lam / 24 * (y * (1 / k)) := mul_nonneg (by norm_num [lam]) h10
  linarith [show (k : ℚ) * (aK + ves0 * (y - sig) - 51/100 * (y - sig) ^ 2)
    = k * aK + ves0 * (y * k - sig * k) - k * (51/100 * (y - sig) ^ 2) by ring]

/-- Обязательные линии одного семейства вида 10. -/
theorem storona10 (hk : 587 ≤ k) {a b : ℕ} {X Y : Finset ℤ} {p : ℤ} {r δ G c0 : ℚ}
    (hr : (a : ℚ) + b = 2 * k + r)
    (hv : (p = 1 ∧ (b : ℚ) - a = tau * k + δ) ∨ (p = 3 ∧ (a : ℚ) - b = tau * k + δ))
    (hG : |r| + |δ| ≤ 2 * G) (hc0 : 0 ≤ c0) (hG2 : G + c0 ≤ 27/1000 * k)
    (hX : X ⊆ ost 1 a) (hY : Y ⊆ ost 3 b) (cX : X.card ≤ 2) (cY : Y.card ≤ 2)
    (uX : ∀ z ∈ X, (a : ℚ) - c0 ≤ mo z / 2) (uY : ∀ z ∈ Y, (b : ℚ) - c0 ≤ mo z / 2) :
    k * (aD + aK) + ves0 * (r - X.card - Y.card) - (51/100 * G ^ 2 + 27/10 * (G + c0) + 1/2) / k - 1/400000
      ≤ ∑ z ∈ obyaz10 a X b Y, uW k p z := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have r1 := le_abs_self r
  have r2 := neg_abs_le r
  have r3 := le_abs_self δ
  have r4 := neg_abs_le δ
  have vX : ∀ z ∈ X, (a : ℚ) - c0 ≤ mo z / 2 ∧ mo z / 2 ≤ a := fun z hz => by
    refine ⟨uX z hz, ?_⟩
    have := (mem_ost.mp (hX hz)).2
    have h2 : mo z < 2 * (a : ℚ) := by unfold mo; exact_mod_cast this
    linarith
  have vY : ∀ z ∈ Y, (b : ℚ) - c0 ≤ mo z / 2 ∧ mo z / 2 ≤ b := fun z hz => by
    refine ⟨uY z hz, ?_⟩
    have := (mem_ost.mp (hY hz)).2
    have h2 : mo z < 2 * (b : ℚ) := by unfold mo; exact_mod_cast this
    linarith
  have et : ∀ z : ℤ, mo z / 2 / (k : ℚ) = mo z / (2 * k) := fun z => by rw [div_div]
  have mK : ∀ z : ℤ, 35/100 ≤ mo z / 2 / (k : ℚ) → mo z / 2 / (k : ℚ) ≤ 1/2 →
      uK k z ≤ ves0 + 1/1000000 + 105/100 * |mo z / 2 / k - sig| := fun z h1 h2 => by
    rw [et] at *; exact kor_kray h1 h2
  have mD : ∀ z : ℤ, 3/2 ≤ mo z / 2 / (k : ℚ) → mo z / 2 / (k : ℚ) ≤ 166/100 →
      uD k z ≤ ves0 + 3/10 * |mo z / 2 / k - rho| := fun z h1 h2 => by
    rw [et] at *; exact dl_kray h1 h2
  rw [obyaz10, sum_union (disj_obyaz10 a b X Y)]
  unfold tau at hv
  rcases hv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · have e1 : ∑ z ∈ ost 1 a \ X, uW k 1 z = ∑ z ∈ ost 1 a \ X, uK k z :=
      sum_congr rfl fun z hz => ite_eq_left (mem_ost.mp (mem_sdiff.mp hz).1).1
    have e2 : ∑ z ∈ ost 3 b \ Y, uW k 1 z = ∑ z ∈ ost 3 b \ Y, uD k z :=
      sum_congr rfl fun z hz => ite_eq_right (by have := (mem_ost.mp (mem_sdiff.mp hz).1).1; omega)
    rw [e1, e2]
    exact dve_bez hk' (t := fun z => mo z / 2) (kor_ost hk (Or.inl rfl) (by linarith) (by linarith))
      (dl_ost hk (Or.inr rfl) (by linarith) (by linarith)) hr (by unfold tau; linarith) hG hc0 (by linarith)
      hX hY cX cY vX vY (fun z _ => mK z) (fun z _ => mD z)
  · have e1 : ∑ z ∈ ost 1 a \ X, uW k 3 z = ∑ z ∈ ost 1 a \ X, uD k z :=
      sum_congr rfl fun z hz => ite_eq_right (by have := (mem_ost.mp (mem_sdiff.mp hz).1).1; omega)
    have e2 : ∑ z ∈ ost 3 b \ Y, uW k 3 z = ∑ z ∈ ost 3 b \ Y, uK k z :=
      sum_congr rfl fun z hz => ite_eq_left (mem_ost.mp (mem_sdiff.mp hz).1).1
    rw [e1, e2]
    have := dve_bez hk' (t := fun z => mo z / 2) (kor_ost hk (Or.inr rfl) (b := b) (by linarith) (by linarith))
      (dl_ost hk (Or.inl rfl) (b := a) (by linarith) (by linarith)) (show (b : ℚ) + a = 2 * k + r by linarith)
      (by unfold tau; linarith) hG hc0 (by linarith)
      hY hX cY cX vY vX (fun z _ => mK z) (fun z _ => mD z)
    linarith

/-- Чему равна сумма квадратов обязательных линий через их число M и разность v классов. -/
theorem kvadraty10 {a b : ℕ} {M v : ℚ} (h1 : (a : ℚ) + b = M) (h2 : (b : ℚ) - a = v ∨ (a : ℚ) - b = v) :
    ((∑ z ∈ ost 1 a, z ^ 2 + ∑ z ∈ ost 3 b, z ^ 2 : ℤ) : ℚ) = M ^ 3 / 3 + M * v ^ 2 - M / 3 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (sq_ost (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = 3) a)
  have h' := congrArg (Int.cast : ℤ → ℚ) (sq_ost (Or.inr rfl : (3 : ℤ) = 1 ∨ (3 : ℤ) = 3) b)
  push_cast at h h' ⊢
  rcases h2 with h2 | h2
  · have ea : (a : ℚ) = (M - v) / 2 := by linarith
    have eb : (b : ℚ) = (M + v) / 2 := by linarith
    rw [ea] at h; rw [eb] at h'; linarith
  · have ea : (a : ℚ) = (M + v) / 2 := by linarith
    have eb : (b : ℚ) = (M - v) / 2 := by linarith
    rw [ea] at h; rw [eb] at h'; linarith

/-! ## Ферзи вида 10 -/

theorem ves_osi_neotr {u : ℚ} (h1 : u ≤ 1) : 0 ≤ vesOsi u := by
  unfold vesOsi; split_ifs with h
  · unfold p0; positivity
  · refine le_min (by unfold p0; positivity) (le_min ?_ ?_)
    · unfold pH; nlinarith
    · unfold ps; positivity

theorem vO_granicy (hk : 1 ≤ k) {x : ℤ} (hx : |x| ≤ 2 * (k : ℤ)) : 0 ≤ vO k x ∧ vO k x ≤ 1/4 + lam := by
  have h0 : (0 : ℚ) < 2 * k := by have : (1 : ℚ) ≤ k := by exact_mod_cast hk
                                  linarith
  have h1 : 0 ≤ mo x / (2 * k) := div_nonneg (mo_nonneg x) h0.le
  have h2 : mo x / (2 * k) ≤ 1 := by
    rw [div_le_one h0]; unfold mo; exact_mod_cast hx
  have h3 : (mo x / (2 * (k : ℚ))) ^ 2 ≤ 1 := by rw [sq_le_one_iff₀ h1]; exact h2
  have h4 := ves_osi_neotr h2
  have h5 := os_le_chetvert h1
  unfold vO lam
  constructor
  · positivity
  · linarith

theorem uW_min (k : ℕ) (p z : ℤ) : -(1528/10000) ≤ uW k p z := by
  have h1 : 0 ≤ mo z / (2 * (k : ℚ)) := div_nonneg (mo_nonneg z) (by positivity)
  unfold uW; split_ifs
  · exact kor_min h1
  · have := dl_min (mo z / (2 * (k : ℚ))); unfold uD; linarith

theorem lishnie_min10 (k : ℕ) (p : ℤ) (E : Multiset ℤ) :
    -(1528/10000) * (Multiset.card E : ℚ) ≤ (E.map (uW k p)).sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := uW_min k p a
    push_cast; linarith

theorem kletka_uW (hk : 1 ≤ k) {q : Kletka} (hx : |q.1| ≤ 2 * (k : ℤ)) (hy : |q.2| ≤ 2 * (k : ℤ))
    (ox : q.1 % 2 = 1) (oy : q.2 % 2 = 0) {p : ℤ} (hp : p = 1 ∨ p = 3) :
    vO k q.1 + vO k q.2 + uW k p (q.2 - q.1) + uW k (4 - p) (q.1 + q.2) ≤ 1 := by
  have h0 : (0 : ℚ) < 2 * k := by have : (1 : ℚ) ≤ k := by exact_mod_cast hk
                                  linarith
  have hx' : mo q.1 ≤ 2 * k := by unfold mo; exact_mod_cast hx
  have hy' : mo q.2 ≤ 2 * k := by unfold mo; exact_mod_cast hy
  unfold uW vO
  by_cases h : (q.2 - q.1) % 4 = p
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    have := kletka_obshch vesKor (fun u v h1 h2 h3 => lemma_kor h1 h2 h3) h0 hx' hy'
    unfold uK; linarith
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    have := kletka_obshch vesDl (fun u v h1 h2 h3 => lemma_dl h1 h2 h3) h0 hx' hy'
    unfold uD; linarith

theorem ves10 (hk : 1 ≤ k) {B : Finset Kletka}
    (hb : ∀ q ∈ B, |q.1| ≤ 2 * (k : ℤ) ∧ |q.2| ≤ 2 * (k : ℤ) ∧ q.1 % 2 = 1 ∧ q.2 % 2 = 0)
    {p : ℤ} (hp : p = 1 ∨ p = 3) :
    ∑ q ∈ B, vO k q.1 + ∑ q ∈ B, vO k q.2 + ∑ q ∈ B, uW k p (q.2 - q.1)
      + ∑ q ∈ B, uW k (4 - p) (q.1 + q.2) ≤ B.card := by
  have h1 : ∑ q ∈ B, (vO k q.1 + vO k q.2 + uW k p (q.2 - q.1) + uW k (4 - p) (q.1 + q.2))
      ≤ ∑ q ∈ B, (1 : ℚ) := sum_le_sum fun q hq => by
    obtain ⟨h1, h2, h3, h4⟩ := hb q hq
    exact kletka_uW hk h1 h2 h3 h4 hp
  rwa [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h1

/-- Квадраты лишних линий. -/
theorem kvadrat_lishnih {E : Multiset ℤ} {m : ℤ} (hE : ∀ z ∈ E, |z| ≤ m) :
    0 ≤ (E.map (fun z => z ^ 2)).sum ∧ (E.map (fun z => z ^ 2)).sum ≤ Multiset.card E * m ^ 2 := by
  refine ⟨kvadraty_neotr E, ?_⟩
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := hE a (Multiset.mem_cons_self a E)
    have h2 := ih fun z hz => hE z (Multiset.mem_cons_of_mem hz)
    have h3 : a ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg a) h1 2
    push_cast; linarith

/-- Какой класс короткий. -/
theorem vybor10 (a b : ℕ) : ∃ p : ℤ, (p = 1 ∨ p = 3) ∧ ∃ v : ℚ, 0 ≤ v ∧
    ((p = 1 ∧ (b : ℚ) - a = v) ∨ (p = 3 ∧ (a : ℚ) - b = v)) := by
  rcases le_total (0 : ℚ) ((b : ℚ) - a) with h | h
  · exact ⟨1, Or.inl rfl, _, h, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨3, Or.inr rfl, _, by linarith, Or.inr ⟨rfl, rfl⟩⟩

end

end Granica
