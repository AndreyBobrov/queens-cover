import Granica.Ferzi
import Granica.Spisok00

/-!
# Большие доски, вид 00

* `net00`: при k >= 640 (n >= 2561) расстановки вида 00 нет.
* `net00_chetyre`: набор с четырьмя лишними суммами (или разностями) невозможен уже при k >= 587,
  то есть на всех досках больше 2345.
Поэтому при 587 <= k < 640 остаются только наборы с лишними ±t и ±u (`ostatok00`).
-/

namespace Granica

open Finset

/-- x²/k при |x| <= c + k/10⁶. -/
theorem popravka {k x c : ℚ} (hk : 1 ≤ k) (hx : |x| ≤ c + 1/1000000 * k) :
    x ^ 2 / k ≤ c ^ 2 / k + 2 * c / 1000000 + k / 1000000000000 := by
  have h0 : 0 < k := by linarith
  have h1 : x ^ 2 ≤ (c + 1/1000000 * k) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have h2 := div_le_div_of_nonneg_right h1 h0.le
  refine h2.trans (le_of_eq ?_)
  field_simp; ring

/-- Сумма весов всех клеток под ферзями вида 00 не больше числа ферзей. -/
theorem ves00 {k : ℕ} {Q : Finset Kletka} (hk : 1 ≤ k) (h : Rasstanovka k Q)
    (hc : StolbtsyChetnosti k Q 0) (hr : StrokiChetnosti k Q 0) (p : ℤ) :
    2 * ∑ x ∈ chet (k + 1), vO k x + ∑ q ∈ Q, vW k p (polD q) + ∑ q ∈ Q, vW k p (polS q)
      ≤ 2 * k + 1 := by
  have h1 : ∑ q ∈ Q, (vO k q.1 + vO k q.2 + vW k p (polD q) + vW k p (polS q)) ≤ ∑ q ∈ Q, (1 : ℚ) := by
    refine sum_le_sum fun q hq => ?_
    have hx := chet_x h hc hq
    have hy := chet_y h hr hq
    refine kletka_vW hk (h.doska q hq).1 (h.doska q hq).2 (by omega) ?_
    have : polD q % 2 = polS q % 2 := by unfold polD polS; omega
    rw [this]
  rw [sum_const, h.chislo, nsmul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h1
  have hX : Q.val.map Prod.fst = (chet (k + 1)).val + 0 := by rw [stolbtsy00 h hc, add_zero]
  have hY : Q.val.map Prod.snd = (chet (k + 1)).val + 0 := by rw [stroki00 h hr, add_zero]
  have e1 := sum_po_liniyam hX (vO k)
  have e2 := sum_po_liniyam hY (vO k)
  rw [Multiset.map_zero, Multiset.sum_zero, add_zero] at e1 e2
  rw [e1, e2] at h1
  push_cast at h1; linarith

/-- Суммы квадратов `obyaz a b` через число линий M и разность v двух классов. -/
theorem kvadraty_obyaz {a b : ℕ} {M v : ℚ} (h1 : 2 * (a : ℚ) - 1 + 2 * b = M)
    (h2 : 2 * (b : ℚ) - (2 * a - 1) = v ∨ (2 * (a : ℚ) - 1) - 2 * b = v) :
    ((∑ z ∈ obyaz a b, z ^ 2 : ℤ) : ℚ) = M ^ 3 / 12 + M * v ^ 2 / 4 - M / 3 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (sq_obyaz a b)
  push_cast at h ⊢
  rcases h2 with h2 | h2
  · have ea : (a : ℚ) = (M - v + 2) / 4 := by linarith
    have eb : (b : ℚ) = (M + v) / 4 := by linarith
    rw [ea, eb] at h; linarith
  · have ea : (a : ℚ) = (M + v + 2) / 4 := by linarith
    have eb : (b : ℚ) = (M - v) / 4 := by linarith
    rw [ea, eb] at h; linarith

/-- Какая чётность короткая. -/
theorem vybor (a b : ℕ) : ∃ p : ℤ, ∃ v : ℚ, 0 ≤ v ∧
    ((p = 0 ∧ 2 * (b : ℚ) - (2 * a - 1) = v) ∨ (p = 1 ∧ (2 * (a : ℚ) - 1) - 2 * b = v)) := by
  rcases le_total (0 : ℚ) (2 * (b : ℚ) - (2 * a - 1)) with h | h
  · exact ⟨0, _, h, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, _, by linarith, Or.inr ⟨rfl, rfl⟩⟩

theorem kvadrat_mo {E : Multiset ℤ} {k : ℕ} (hE : ∀ z ∈ E, |z| ≤ 2 * (k : ℤ)) :
    (E.map (fun z => z ^ 2)).sum ≤ Multiset.card E * (4 * (k : ℤ) ^ 2) := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := kvadrat_do (hE a (Multiset.mem_cons_self a E))
    have h2 := ih fun z hz => hE z (Multiset.mem_cons_of_mem hz)
    push_cast; linarith

/-- Отклонение разности классов в обоих случаях вида 00. -/
theorem otklon00 {k v N : ℚ} (hk : 587 ≤ k) (hv : 0 ≤ v) (hN : 0 ≤ N) (hN2 : N ≤ 16 * k ^ 2) {c : ℚ}
    (hc : |c| ≤ 6 * k)
    (h : (k - 1/2) * v ^ 2 = 4/3 * k ^ 3 + 6 * k ^ 2 + c - N) :
    |v - tau * k| ≤ 411/100 + 1/1000000 * k := by
  have hc' := abs_le.mp hc
  have h0 : 0 < k - 1/2 := by linarith
  have hk2 : 587 * k ≤ k * k := mul_le_mul_of_nonneg_right hk (by linarith)
  refine razbros (by linarith) hv (by norm_num) (by linarith) ?_ ?_
  · refine le_of_mul_le_mul_left ?_ h0
    rw [h]; nlinarith
  · refine le_of_mul_le_mul_left ?_ h0
    rw [h]; nlinarith

section
variable {k : ℕ} {Q : Finset Kletka}

/-- Неравенство для лишних ±t и ±u с их настоящими весами, k >= 587.
`v` это разность длинного и короткого классов, `p` короткая чётность. -/
theorem nerav00 (hk : 587 ≤ k) (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 0)
    (hr : StrokiChetnosti k Q 0) {a : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) {t u : ℤ}
    (ht : |t| ≤ 2 * (k : ℤ)) (hu : |u| ≤ 2 * (k : ℤ))
    (hD : Q.val.map polD = (obyaz a (k - a)).val + {t, -t})
    (hS : Q.val.map polS = (obyaz a (k - a)).val + {u, -u})
    (hq : 2 * t ^ 2 + 2 * u ^ 2 + 2 * ∑ z ∈ obyaz a (k - a), z ^ 2 = ∑ z ∈ chet (k + 1), z ^ 2)
    {p : ℤ} {v : ℚ} (hv : 0 ≤ v)
    (hpv : (p = 0 ∧ 2 * ((k - a : ℕ) : ℚ) - (2 * a - 1) = v) ∨
      (p = 1 ∧ (2 * (a : ℚ) - 1) - 2 * ((k - a : ℕ) : ℚ) = v)) :
    |v - tau * k| ≤ 411/100 + 1/1000000 * k ∧
    2 * (2 * (k : ℚ) * aO + lam - 65/100 / k)
      + 2 * (k * (aD + aK) + ves0 * -1 - 51/400 * (-1 - (v - tau * k)) ^ 2 / k - 5/10 / k)
      + 2 * vW k p t + 2 * vW k p u ≤ 2 * k + 1 := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  have hb : ((k - a : ℕ) : ℚ) = k - a := Nat.cast_sub hak
  have hM : 2 * (a : ℚ) - 1 + 2 * ((k - a : ℕ) : ℚ) = 2 * k + -1 := by rw [hb]; ring
  have q1 := kvadraty_obyaz hM (hpv.imp And.right And.right)
  have q2 := congrArg (Int.cast : ℤ → ℚ) hq
  have q3 := congrArg (Int.cast : ℤ → ℚ) (sq_chet (k + 1))
  have t2 : (t : ℚ) ^ 2 ≤ 4 * (k : ℚ) ^ 2 := by exact_mod_cast kvadrat_do ht
  have u2 : (u : ℚ) ^ 2 ≤ 4 * (k : ℚ) ^ 2 := by exact_mod_cast kvadrat_do hu
  have hδ : |v - tau * k| ≤ 411/100 + 1/1000000 * k := by
    refine otklon00 (N := 2 * ((t : ℚ) ^ 2 + (u : ℚ) ^ 2)) (c := 5/3 * k - 1/2) (by linarith) hv
      (by positivity) (by linarith) (by rw [abs_of_nonneg] <;> linarith) ?_
    push_cast at q1 q2 q3
    rw [q1] at q2
    linarith
  obtain ⟨d1, d2⟩ := abs_le.mp hδ
  have st := storona (k := k) hk ha (p := p) (r := -1) (δ := v - tau * k) hM
    (by rcases hpv with ⟨e, f⟩ | ⟨e, f⟩
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr ⟨e, by linarith⟩)
    (by rw [abs_neg, abs_one]; linarith)
  have w1 := ves00 (by omega) h hc hr p
  have w2 := sum_po_liniyam hD (vW k p)
  have w3 := sum_po_liniyam hS (vW k p)
  have chet_vW : ∀ z : ℤ, vW k p (-z) = vW k p z := fun z => by
    unfold vW vK vD; rw [mo_neg, show -z % 2 = z % 2 by omega]
  have pr : ∀ z : ℤ, (({z, -z} : Multiset ℤ).map (vW k p)).sum = 2 * vW k p z := fun z => by
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
      Multiset.sum_singleton, chet_vW]; ring
  rw [pr] at w2 w3
  have w6 := osi_chet (k := k) hk
  exact ⟨hδ, by linarith⟩

/-- **Лишние ±t и ±u** невозможны при k >= 640. -/
theorem net00_para (hk : 640 ≤ k) (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 0)
    (hr : StrokiChetnosti k Q 0) {a : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) {t u : ℤ}
    (ht : |t| ≤ 2 * (k : ℤ)) (hu : |u| ≤ 2 * (k : ℤ))
    (hD : Q.val.map polD = (obyaz a (k - a)).val + {t, -t})
    (hS : Q.val.map polS = (obyaz a (k - a)).val + {u, -u})
    (hq : 2 * t ^ 2 + 2 * u ^ 2 + 2 * ∑ z ∈ obyaz a (k - a), z ^ 2 = ∑ z ∈ chet (k + 1), z ^ 2) :
    False := by
  have hk' : (640 : ℚ) ≤ k := by exact_mod_cast hk
  obtain ⟨p, v, hv, hpv⟩ := vybor a (k - a)
  obtain ⟨hδ, st⟩ := nerav00 (by omega) h hc hr ha hak ht hu hD hS hq hv hpv
  obtain ⟨d1, d2⟩ := abs_le.mp hδ
  have pp := popravka (k := k) (x := -1 - (v - tau * k)) (c := 511/100) (by linarith)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  have w4 := vW_min (k := k) (by omega) ht p
  have w5 := vW_min (k := k) (by omega) hu p
  have j1 : 1 / (k : ℚ) ≤ 1/640 := one_div_le_one_div_of_le (by norm_num) hk'
  have j2 : 51/400 * (-1 - (v - tau * k)) ^ 2 / (k : ℚ)
      = 51/400 * ((-1 - (v - tau * k)) ^ 2 / k) := by ring
  have e2 : ∀ x : ℚ, x / (k : ℚ) = x * (1 / k) := fun x => by ring
  rw [j2, e2 (5/10), e2 (65/100)] at st
  rw [e2 ((511/100) ^ 2)] at pp
  unfold aD aK ves0 aO lam at st
  linarith

/-- Чётность лишней линии. -/
def chi (z : ℤ) : ℚ := if z % 2 = 0 then 1 else 0

theorem sum_chi {a b : ℕ} (ha : 1 ≤ a) : ∑ z ∈ obyaz a b, chi z = 2 * a - 1 := by
  have h1 : ∑ z ∈ chet a, chi z = ∑ z ∈ chet a, 1 :=
    sum_congr rfl fun z hz => ite_eq_left (mem_chet.mp hz).1
  have h2 : ∑ z ∈ nech b, chi z = 0 :=
    sum_eq_zero fun z hz => ite_eq_right (by have := (mem_nech.mp hz).1; omega)
  rw [obyaz, sum_disjUnion, h1, h2, sum_const, card_chet, nsmul_eq_mul, mul_one, add_zero,
    Nat.cast_sub (by omega)]
  push_cast; ring

/-- Лишние линии, если известно, сколько среди них чётных. -/
theorem lishnie_chi (hk : 1 ≤ k) {p : ℤ} (hp : p = 0 ∨ p = 1) {E : Multiset ℤ}
    (hE : ∀ z ∈ E, |z| ≤ 2 * (k : ℤ)) :
    (if p = 0 then 898/10000 * (Multiset.card E : ℚ) - 2426/10000 * (E.map chi).sum
      else -(1528/10000) * (Multiset.card E : ℚ) + 2426/10000 * (E.map chi).sum)
      ≤ (E.map (vW k p)).sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have h1 := vK_min hk (hE a (Multiset.mem_cons_self a E))
    have h2 := vD_min k a
    have h3 := ih fun z hz => hE z (Multiset.mem_cons_of_mem hz)
    push_cast
    have h4 : (if p = 0 then 898/10000 - 2426/10000 * chi a else -(1528/10000) + 2426/10000 * chi a)
        ≤ vW k p a := by
      unfold vW chi
      rcases hp with rfl | rfl
      · rcases Int.emod_two_eq_zero_or_one a with e | e <;> rw [e] <;> norm_num <;> linarith
      · rcases Int.emod_two_eq_zero_or_one a with e | e <;> rw [e] <;> norm_num <;> linarith
    split_ifs at h3 h4 ⊢ <;> linarith

/-- Счёт для четырёх лишних: A и B это суммы весов двух семейств. -/
theorem net00_schet (hk : 587 ≤ k) {a : ℕ} (ha : 1 ≤ a) (hak : a + 1 ≤ k) {G : Multiset ℤ}
    (hG : Multiset.card G = 4) (bG : ∀ z ∈ G, |z| ≤ 2 * (k : ℤ)) (hchi : (G.map chi).sum = 2)
    (hq : (G.map (· ^ 2)).sum + ∑ z ∈ obyaz (a + 1) (k - a), z ^ 2 + ∑ z ∈ obyaz a (k - (a + 1)), z ^ 2
            = ∑ z ∈ chet (k + 1), z ^ 2)
    (hw : ∀ p : ℤ, 2 * ∑ x ∈ chet (k + 1), vO k x + ∑ z ∈ obyaz (a + 1) (k - a), vW k p z
      + (∑ z ∈ obyaz a (k - (a + 1)), vW k p z + (G.map (vW k p)).sum) ≤ 2 * k + 1) : False := by
  have hk' : (587 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℚ) < k := by linarith
  obtain ⟨p, v, hv, hpv⟩ := vybor (a + 1) (k - a)
  have hb : ((k - a : ℕ) : ℚ) = k - a := Nat.cast_sub (by omega)
  have hb2 : ((k - (a + 1) : ℕ) : ℚ) = k - (a + 1) := by rw [Nat.cast_sub hak]; push_cast; ring
  have hM : 2 * ((a + 1 : ℕ) : ℚ) - 1 + 2 * ((k - a : ℕ) : ℚ) = 2 * k + 1 := by rw [hb]; push_cast; ring
  have hM2 : 2 * (a : ℚ) - 1 + 2 * ((k - (a + 1) : ℕ) : ℚ) = 2 * k + -3 := by rw [hb2]; ring
  have hpv2 : (p = 0 ∧ 2 * ((k - (a + 1) : ℕ) : ℚ) - (2 * a - 1) = v) ∨
      (p = 1 ∧ (2 * (a : ℚ) - 1) - 2 * ((k - (a + 1) : ℕ) : ℚ) = v) := by
    rw [hb] at hpv; rw [hb2]; push_cast at hpv
    rcases hpv with ⟨e, f⟩ | ⟨e, f⟩
    · exact Or.inl ⟨e, by linarith⟩
    · exact Or.inr ⟨e, by linarith⟩
  have q1 := kvadraty_obyaz hM (hpv.imp And.right And.right)
  have q1' := kvadraty_obyaz hM2 (hpv2.imp And.right And.right)
  have g1' := sum_sq_nonneg G
  have g2' := kvadrat_mo bG
  rw [hG] at g2'
  generalize (G.map (· ^ 2)).sum = g at hq g1' g2'
  have g1 : (0 : ℚ) ≤ (g : ℚ) := by exact_mod_cast g1'
  have g2 : (g : ℚ) ≤ 16 * (k : ℚ) ^ 2 := by
    have h2 : g ≤ 16 * (k : ℤ) ^ 2 := by push_cast at g2'; linarith
    exact_mod_cast h2
  have q2 := congrArg (Int.cast : ℤ → ℚ) hq
  have q3 := congrArg (Int.cast : ℤ → ℚ) (sq_chet (k + 1))
  have hδ : |v - tau * k| ≤ 411/100 + 1/1000000 * k := by
    refine otklon00 (N := (g : ℚ)) (c := -7/3 * k + 3/2) (by linarith) hv g1 g2
      (by rw [abs_of_nonpos] <;> linarith) ?_
    rw [Int.cast_add, Int.cast_add, q1, q1'] at q2
    push_cast at q2 q3
    linarith
  obtain ⟨d1, d2⟩ := abs_le.mp hδ
  have st1 := storona (k := k) hk (show 1 ≤ a + 1 by omega) (p := p) (r := 1) (δ := v - tau * k) hM
    (by rcases hpv with ⟨e, f⟩ | ⟨e, f⟩
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr ⟨e, by linarith⟩)
    (by rw [abs_one]; linarith)
  have st2 := storona (k := k) hk ha (p := p) (r := -3) (δ := v - tau * k) hM2
    (by rcases hpv2 with ⟨e, f⟩ | ⟨e, f⟩
        · exact Or.inl ⟨e, by linarith⟩
        · exact Or.inr ⟨e, by linarith⟩)
    (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 3)]; linarith)
  have pp1 := popravka (k := k) (x := 1 - (v - tau * k)) (c := 511/100) (by linarith)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  have pp2 := popravka (k := k) (x := -3 - (v - tau * k)) (c := 711/100) (by linarith)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  have w4 := lishnie_chi (k := k) (by omega) (hpv.imp And.left And.left) bG
  rw [hG, hchi] at w4
  have w4' : -(126/1000) ≤ (G.map (vW k p)).sum := by
    refine le_trans ?_ w4; split_ifs <;> norm_num
  have w6 := osi_chet (k := k) hk
  have w1 := hw p
  have j1 : 1 / (k : ℚ) ≤ 1/587 := one_div_le_one_div_of_le (by norm_num) hk'
  have e1 : ∀ x : ℚ, 51/400 * x ^ 2 / (k : ℚ) = 51/400 * (x ^ 2 / k) := fun x => by ring
  have e2 : ∀ x : ℚ, x / (k : ℚ) = x * (1 / k) := fun x => by ring
  rw [e1, e2 (5/10)] at st1 st2
  rw [e2 ((511/100) ^ 2)] at pp1
  rw [e2 ((711/100) ^ 2)] at pp2
  rw [e2 (65/100)] at w6
  unfold aD aK ves0 at st1 st2
  unfold aO lam at w6
  linarith

/-- **Четыре лишние суммы** (или разности) невозможны при k >= 587. -/
theorem net00_chetyre (hk : 587 ≤ k) (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 0)
    (hr : StrokiChetnosti k Q 0) {a : ℕ} (ha : 1 ≤ a) (hak : a + 1 ≤ k) {G : Multiset ℤ}
    (hG : Multiset.card G = 4) (bG : ∀ z ∈ G, |z| ≤ 2 * (k : ℤ))
    (hq : (G.map (· ^ 2)).sum + ∑ z ∈ obyaz (a + 1) (k - a), z ^ 2 + ∑ z ∈ obyaz a (k - (a + 1)), z ^ 2
            = ∑ z ∈ chet (k + 1), z ^ 2)
    (hDS : (Q.val.map polD = (obyaz (a + 1) (k - a)).val ∧ Q.val.map polS = (obyaz a (k - (a + 1))).val + G) ∨
      (Q.val.map polS = (obyaz (a + 1) (k - a)).val ∧ Q.val.map polD = (obyaz a (k - (a + 1))).val + G)) :
    False := by
  -- чётных разностей столько же, сколько чётных сумм
  have hchi : ∑ q ∈ Q, chi (polD q) = ∑ q ∈ Q, chi (polS q) := by
    refine sum_congr rfl fun q hq => ?_
    have hx := chet_x h hc hq
    have hy := chet_y h hr hq
    have : polD q % 2 = polS q % 2 := by unfold polD polS; omega
    unfold chi; rw [this]
  have c1 := sum_chi (a := a + 1) (b := k - a) (by omega)
  have c2 := sum_chi (a := a) (b := k - (a + 1)) ha
  push_cast at c1
  rcases hDS with ⟨hD, hS⟩ | ⟨hS, hD⟩
  · rw [← add_zero (obyaz (a + 1) (k - a)).val] at hD
    have s1 := sum_po_liniyam hD chi
    have s2 := sum_po_liniyam hS chi
    rw [Multiset.map_zero, Multiset.sum_zero] at s1
    refine net00_schet hk ha hak hG bG (by linarith) hq fun p => ?_
    have w1 := ves00 (by omega) h hc hr p
    have w2 := sum_po_liniyam hD (vW k p)
    have w3 := sum_po_liniyam hS (vW k p)
    rw [Multiset.map_zero, Multiset.sum_zero] at w2
    linarith
  · rw [← add_zero (obyaz (a + 1) (k - a)).val] at hS
    have s1 := sum_po_liniyam hD chi
    have s2 := sum_po_liniyam hS chi
    rw [Multiset.map_zero, Multiset.sum_zero] at s2
    refine net00_schet hk ha hak hG bG (by linarith) hq fun p => ?_
    have w1 := ves00 (by omega) h hc hr p
    have w2 := sum_po_liniyam hD (vW k p)
    have w3 := sum_po_liniyam hS (vW k p)
    rw [Multiset.map_zero, Multiset.sum_zero] at w3
    linarith

/-- **Что остаётся от вида 00 при k >= 587:** только лишние ±t и ±u. -/
theorem ostatok00 (hk : 587 ≤ k) (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 0)
    (hr : StrokiChetnosti k Q 0) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ k ∧ ∃ t u : ℤ, 0 ≤ t ∧ t ≤ 2 * k ∧ 0 ≤ u ∧ u ≤ 2 * k ∧
      Q.val.map polD = (obyaz a (k - a)).val + {t, -t} ∧
      Q.val.map polS = (obyaz a (k - a)).val + {u, -u} ∧
      2 * t ^ 2 + 2 * u ^ 2 + 2 * ∑ z ∈ obyaz a (k - a), z ^ 2 = ∑ z ∈ chet (k + 1), z ^ 2 := by
  obtain ⟨a, ha, hak, h1 | ⟨h1, G, hG, _, bG, hq, hDS⟩⟩ := spisok00_yavno (by omega) h hc hr
  · exact ⟨a, ha, hak, h1⟩
  · exact (net00_chetyre hk h hc hr ha h1 hG bG hq hDS).elim

/-- **Вид 00 невозможен при k >= 640.** -/
theorem net00 (hk : 640 ≤ k) (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 0)
    (hr : StrokiChetnosti k Q 0) : False := by
  obtain ⟨a, ha, hak, t, u, t0, t1, u0, u1, hD, hS, hq⟩ := ostatok00 (by omega) h hc hr
  exact net00_para hk h hc hr ha hak (by rwa [abs_of_nonneg t0]) (by rwa [abs_of_nonneg u0]) hD hS hq

end

end Granica
