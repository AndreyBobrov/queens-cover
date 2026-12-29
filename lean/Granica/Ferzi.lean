import Granica.Klasy
import Granica.Vid11

/-!
# Вес клетки под ферзём и вес лишних линий

* `kletka_dl`, `kletka_kor`: у ферзя, обе диагонали которого длинные (или обе короткие),
  сумма четырёх сдвинутых весов не больше 1. Это лемма о весах, записанная для номеров линий.
* границы веса одной линии: лишняя линия весит не меньше -0,1528.
* `storona`: обязательные линии одного семейства (короткий класс и длинный) вместе.
-/

namespace Granica

open Finset

/-! ## Клетка -/

/-- Общая часть: номера x, y, d = y - x, s = x + y, все делятся на 2k. -/
theorem kletka_obshch (w : ℚ → ℚ)
    (hw : ∀ u v : ℚ, 0 ≤ u → u ≤ v → v ≤ 1 → vesOsi u + vesOsi v + w (v - u) + w (v + u) ≤ 1)
    {K : ℚ} (hK : 0 < K) {x y : ℤ} (hx : mo x ≤ K) (hy : mo y ≤ K) :
    vesOsi (mo x / K) + lam * (mo x / K) ^ 2 + (vesOsi (mo y / K) + lam * (mo y / K) ^ 2)
      + (w (mo (y - x) / K) - lam / 2 * (mo (y - x) / K) ^ 2)
      + (w (mo (x + y) / K) - lam / 2 * (mo (x + y) / K) ^ 2) ≤ 1 := by
  -- модули диагоналей это сумма и разность модулей столбца и строки
  have h : ∀ x y : ℤ, |x| ≤ |y| → (|y - x| = |y| - |x| ∧ |x + y| = |y| + |x|) ∨
      (|y - x| = |y| + |x| ∧ |x + y| = |y| - |x|) := by
    intro x y hxy; simp only [Int.abs_eq_natAbs] at *; omega
  have h' : ∀ x y : ℤ, |x| ≤ |y| → (mo (y - x) = mo y - mo x ∧ mo (x + y) = mo y + mo x) ∨
      (mo (y - x) = mo y + mo x ∧ mo (x + y) = mo y - mo x) := by
    intro x y hxy
    unfold mo
    rcases h x y hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; rw [e1, e2]; push_cast; exact ⟨rfl, rfl⟩
    · right; rw [e1, e2]; push_cast; exact ⟨rfl, rfl⟩
  have osn : ∀ x y : ℤ, |x| ≤ |y| → mo y ≤ K →
      vesOsi (mo x / K) + vesOsi (mo y / K) + w (mo y / K - mo x / K) + w (mo y / K + mo x / K) ≤ 1 := by
    intro x y hxy hy
    refine hw _ _ (div_nonneg (mo_nonneg x) hK.le) (div_le_div_of_nonneg_right ?_ hK.le)
      (by rwa [div_le_one hK])
    unfold mo; exact_mod_cast hxy
  rcases le_total |x| |y| with hxy | hxy
  · have h1 := osn x y hxy hy
    rcases h' x y hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> rw [sub_div, add_div] <;>
      linarith [show lam * (mo x / K) ^ 2 + lam * (mo y / K) ^ 2 = lam / 2 * (mo y / K - mo x / K) ^ 2
        + lam / 2 * (mo y / K + mo x / K) ^ 2 by ring]
  · have h1 := osn y x hxy hx
    have e0 : mo (y - x) = mo (x - y) := by rw [← mo_neg]; congr 1; ring
    rw [e0, add_comm x y]
    rcases h' y x hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> rw [sub_div, add_div] <;>
      linarith [show lam * (mo x / K) ^ 2 + lam * (mo y / K) ^ 2 = lam / 2 * (mo x / K - mo y / K) ^ 2
        + lam / 2 * (mo x / K + mo y / K) ^ 2 by ring]

theorem mo_dva (z : ℤ) : mo (2 * z) = 2 * mo z := by
  unfold mo; rw [abs_mul]; push_cast; norm_num

/-- Вес диагонали с половинным номером z: короткий, если чётность z равна p, иначе длинный. -/
def vW (k : ℕ) (p : ℤ) (z : ℤ) : ℚ := if z % 2 = p then vK k z else vD k z

/-- Ферзь с чётными диагоналями: обе короткие или обе длинные. -/
theorem kletka_vW {k : ℕ} (hk : 1 ≤ k) {q : Kletka} (hx : |q.1| ≤ 2 * (k : ℤ)) (hy : |q.2| ≤ 2 * (k : ℤ))
    (hd : (q.2 - q.1) % 2 = 0) {p p' : ℤ} (hp : polD q % 2 = p ↔ polS q % 2 = p') :
    vO k q.1 + vO k q.2 + vW k p (polD q) + vW k p' (polS q) ≤ 1 := by
  have h0 : (0 : ℚ) < 2 * k := by have : (1 : ℚ) ≤ k := by exact_mod_cast hk
                                  linarith
  have e1 : q.2 - q.1 = 2 * polD q := by unfold polD; omega
  have e2 : q.1 + q.2 = 2 * polS q := by unfold polS; omega
  have hx' : mo q.1 ≤ 2 * k := by unfold mo; exact_mod_cast hx
  have hy' : mo q.2 ≤ 2 * k := by unfold mo; exact_mod_cast hy
  have e3 : ∀ z : ℤ, mo (2 * z) / (2 * (k : ℚ)) = mo z / k := fun z => by
    rw [mo_dva, mul_div_mul_left _ _ (by norm_num)]
  unfold vW vO
  by_cases h : polD q % 2 = p
  · rw [ite_eq_left h, ite_eq_left (hp.mp h)]
    have := kletka_obshch vesKor (fun u v h1 h2 h3 => lemma_kor h1 h2 h3) h0 hx' hy'
    rw [e1, e2, e3, e3] at this
    unfold vK; linarith
  · rw [ite_eq_right h, ite_eq_right (fun h2 => h (hp.mpr h2))]
    have := kletka_obshch vesDl (fun u v h1 h2 h3 => lemma_dl h1 h2 h3) h0 hx' hy'
    rw [e1, e2, e3, e3] at this
    unfold vD; linarith

/-! ## Вес одной линии -/

theorem dl_min (t : ℚ) : 898/10000 ≤ vesDl t - lam / 2 * t ^ 2 := by
  unfold vesDl lam; split_ifs with h3 h4
  · unfold qi; nlinarith [sq_nonneg t]
  · have a1 : 898/10000 + 1052/10000 * t ^ 2 ≤ qi t := by unfold qi; nlinarith [sq_nonneg t]
    have a2 : 898/10000 + 1052/10000 * t ^ 2 ≤ qm t := by unfold qm; nlinarith
    have a3 : 898/10000 + 1052/10000 * t ^ 2 ≤ qo t := by unfold qo; nlinarith [sq_nonneg (t - 1)]
    have := le_min a1 (le_min a2 a3); linarith
  · unfold qo; nlinarith [sq_nonneg (t - 13243/10000)]

theorem kor_min {t : ℚ} (h1 : 0 ≤ t) : -(1528/10000) ≤ vesKor t - lam / 2 * t ^ 2 := by
  unfold vesKor lam; split_ifs with h3 h4
  · have := le_max_left 0 (g1 t); nlinarith
  · nlinarith
  · unfold g2; nlinarith [sq_nonneg (t - 13243/10000)]

theorem dl_max {t : ℚ} (h1 : 0 ≤ t) (h2 : t ≤ 2) : vesDl t - lam / 2 * t ^ 2 ≤ 4891/10000 := by
  have h3 := dl_le_qo t
  rcases le_or_gt t (85/100) with h | h
  · have := dl_le_qi h1; unfold qi at this; unfold lam; nlinarith
  · unfold qo at h3; unfold lam; nlinarith

theorem kor_max {t : ℚ} (h2 : t ≤ 2) : vesKor t - lam / 2 * t ^ 2 ≤ 1/2 := by
  have h3 : 0 ≤ lam / 2 * t ^ 2 := mul_nonneg (by norm_num [lam]) (sq_nonneg t)
  rcases le_or_gt t 1 with h | h
  · linarith [kor_le_polovina h]
  · unfold vesKor; rw [ite_eq_right (not_lt.mpr h.le)]; split_ifs with h4
    · linarith
    · unfold g2; nlinarith

section
variable {k : ℕ} {z : ℤ}

theorem dolya (hk : 1 ≤ k) (hz : |z| ≤ 2 * (k : ℤ)) : 0 ≤ mo z / k ∧ mo z / k ≤ 2 := by
  have h0 : (0 : ℚ) < k := by exact_mod_cast hk
  refine ⟨div_nonneg (mo_nonneg z) h0.le, ?_⟩
  rw [div_le_iff₀ h0]; unfold mo; exact_mod_cast hz

theorem vD_min (k : ℕ) (z : ℤ) : 898/10000 ≤ vD k z :=
  dl_min _
theorem vK_min (hk : 1 ≤ k) (hz : |z| ≤ 2 * (k : ℤ)) : -(1528/10000) ≤ vK k z :=
  kor_min (dolya hk hz).1
theorem vD_max (hk : 1 ≤ k) (hz : |z| ≤ 2 * (k : ℤ)) : vD k z ≤ 4891/10000 :=
  dl_max (dolya hk hz).1 (dolya hk hz).2
theorem vK_max (hk : 1 ≤ k) (hz : |z| ≤ 2 * (k : ℤ)) : vK k z ≤ 1/2 :=
  kor_max (dolya hk hz).2

theorem vW_min (hk : 1 ≤ k) (hz : |z| ≤ 2 * (k : ℤ)) (p : ℤ) : -(1528/10000) ≤ vW k p z := by
  unfold vW; split_ifs
  · exact vK_min hk hz
  · linarith [vD_min k z]

/-- Сумма по лишним линиям: каждая не легче -0,1528. -/
theorem lishnie_min (hk : 1 ≤ k) (p : ℤ) {E : Multiset ℤ} (hE : ∀ z ∈ E, |z| ≤ 2 * (k : ℤ)) :
    -(1528/10000) * (Multiset.card E : ℚ) ≤ (E.map (vW k p)).sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := vW_min hk (hE a (Multiset.mem_cons_self a E)) p
    have h2 := ih fun z hz => hE z (Multiset.mem_cons_of_mem hz)
    push_cast; linarith

end

/-! ## Обязательные линии одного семейства -/

/-- Доля v = (длинных - коротких)/k близка к `tau` = rho - sig. -/
def tau : ℚ := 11547/10000

/-- Короткий и длинный классы вместе. r: на сколько линий больше 2k, δ: отклонение разности. -/
theorem dve_storony {k : ℕ} (hk : 587 ≤ k) {A B : Finset ℤ} {s l r δ : ℚ}
    (hA : Podryad A s) (hB : Podryad B l) (h1 : s + l = 2 * k + r) (h2 : l - s = tau * k + δ)
    (h3 : |r| + |δ| ≤ 1/20 * k) :
    k * (aD + aK) + ves0 * r - 51/400 * (r - δ) ^ 2 / k - 5/10 / k
      ≤ ∑ z ∈ A, vK k z + ∑ z ∈ B, vD k z := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have r1 := le_abs_self r
  have r2 := neg_abs_le r
  have r3 := le_abs_self δ
  have r4 := neg_abs_le δ
  unfold tau at h2
  have a1 := kor_klass hk hA (by linarith) (by linarith)
  have a2 := dl_klass hk hB (by linarith) (by linarith)
  have e1 : s - sig * k = (r - δ) / 2 := by unfold sig; linarith
  have e2 : l - rho * k = (r + δ) / 2 := by unfold rho; linarith
  rw [e1] at a1
  rw [e2] at a2
  have e3 : 51/100 * ((r - δ) / 2) ^ 2 / (k : ℚ) = 51/400 * (r - δ) ^ 2 / k := by ring
  rw [e3] at a1
  linarith

/-- То же для `obyaz a b`: чётность p короткая. -/
theorem storona {k : ℕ} (hk : 587 ≤ k) {a b : ℕ} (ha : 1 ≤ a) {p : ℤ} {r δ : ℚ}
    (h1 : 2 * (a : ℚ) - 1 + 2 * b = 2 * k + r)
    (h2 : (p = 0 ∧ 2 * (b : ℚ) - (2 * a - 1) = tau * k + δ) ∨
      (p = 1 ∧ (2 * (a : ℚ) - 1) - 2 * b = tau * k + δ))
    (h3 : |r| + |δ| ≤ 1/20 * k) :
    k * (aD + aK) + ves0 * r - 51/400 * (r - δ) ^ 2 / k - 5/10 / k ≤ ∑ z ∈ obyaz a b, vW k p z := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  push_cast at h1 h2
  have c1 := podryad_chet n
  have c2 := podryad_nech b
  rw [obyaz, sum_disjUnion]
  rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · have e1 : ∑ z ∈ chet (n + 1), vW k 0 z = ∑ z ∈ chet (n + 1), vK k z :=
      sum_congr rfl fun z hz => ite_eq_left (mem_chet.mp hz).1
    have e2 : ∑ z ∈ nech b, vW k 0 z = ∑ z ∈ nech b, vD k z :=
      sum_congr rfl fun z hz => ite_eq_right (by have := (mem_nech.mp hz).1; omega)
    rw [e1, e2]
    exact dve_storony hk c1 c2 (by linarith) (by linarith) h3
  · have e1 : ∑ z ∈ chet (n + 1), vW k 1 z = ∑ z ∈ chet (n + 1), vD k z :=
      sum_congr rfl fun z hz => ite_eq_right (by have := (mem_chet.mp hz).1; omega)
    have e2 : ∑ z ∈ nech b, vW k 1 z = ∑ z ∈ nech b, vK k z :=
      sum_congr rfl fun z hz => ite_eq_left (mem_nech.mp hz).1
    rw [e1, e2, add_comm (∑ z ∈ chet (n + 1), vD k z)]
    exact dve_storony hk c2 c1 (by linarith) (by linarith) h3

/-! ## Насколько разность классов отличается от `tau`·k -/

/-- Если v² отличается от (4/3)k² не больше чем на 228/100·b·k, то v отличается от tau·k не больше
чем на b (плюс ошибка округления). -/
theorem razbros {k v b : ℚ} (hk : 1 ≤ k) (hv : 0 ≤ v) (hb : 0 ≤ b) (hb2 : b ≤ 1/35 * k)
    (h1 : v ^ 2 ≤ 4/3 * k ^ 2 + 228/100 * b * k) (h2 : 4/3 * k ^ 2 - 228/100 * b * k ≤ v ^ 2) :
    |v - tau * k| ≤ b + 1/1000000 * k := by
  have hbk : 0 ≤ b * k := mul_nonneg hb (by linarith)
  unfold tau
  rw [abs_le]
  constructor
  · by_contra h
    have h3 : v < 11547/10000 * k - b - 1/1000000 * k := by linarith
    have h4 : v * v ≤ (11547/10000 * k - b - 1/1000000 * k) * (11547/10000 * k - b - 1/1000000 * k) :=
      mul_self_le_mul_self hv h3.le
    have h5 := mul_le_mul_of_nonneg_left hb2 hb
    have h6 : 0 < k ^ 2 := by positivity
    linarith only [h2, h4, h5, h6, hbk, show v * v = v ^ 2 by ring,
      show (11547/10000 * k - b - 1/1000000 * k) * (11547/10000 * k - b - 1/1000000 * k)
        = (11547/10000 - 1/1000000) ^ 2 * k ^ 2 - 2 * (11547/10000 - 1/1000000) * (b * k) + b * b by ring,
      show b * (1/35 * k) = 1/35 * (b * k) by ring]
  · by_contra h
    have h3 : 11547/10000 * k + b + 1/1000000 * k < v := by linarith
    have h4 : (11547/10000 * k + b + 1/1000000 * k) * (11547/10000 * k + b + 1/1000000 * k) ≤ v * v :=
      mul_self_le_mul_self (by linarith) h3.le
    have h5 := sq_nonneg (b + 1/1000000 * k)
    have h6 : 0 < k ^ 2 := by positivity
    linarith only [h1, h4, h5, h6, hbk, show v * v = v ^ 2 by ring,
      show (11547/10000 * k + b + 1/1000000 * k) * (11547/10000 * k + b + 1/1000000 * k)
        = (11547/10000) ^ 2 * k ^ 2 + 2 * (11547/10000) * (b * k) + 2 * (11547/10000) * (1/1000000) * k ^ 2
          + (b + 1/1000000 * k) ^ 2 by ring]

end Granica
