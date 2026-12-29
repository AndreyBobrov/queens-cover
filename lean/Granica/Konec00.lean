import Granica.Perebor00A
import Granica.Perebor00B
import Granica.Perebor00V
import Granica.Tochno599

/-!
# Вид 00 невозможен при k >= 587

Перебор из `Hod00.lean` связан с настоящими весами, особый набор на доске 2397 разобран точной суммой.
-/

namespace Granica

open Finset

/-- `oc` не больше настоящего веса. -/
theorem oc_le {k : ℕ} (z : ℕ) (kor : Bool) :
    oc k z kor ≤ if kor = true then vK k (z : ℤ) else vD k (z : ℤ) := by
  unfold vK vD
  rw [mo_nat]
  have ht : 0 ≤ (z : ℚ) / k := by positivity
  unfold oc
  generalize (z : ℚ) / k = t at *
  dsimp only
  have es : lam / 2 * t ^ 2 = 1052/10000 * t ^ 2 := by unfold lam; ring
  rw [es]
  have q := sq_nonneg t
  cases kor with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    by_cases c1 : t < 3/5
    · rw [ite_eq_left c1]
      have : vesDl t = qi t := by unfold vesDl; rw [ite_eq_left c1]
      rw [this]; unfold qi; linarith
    rw [ite_eq_right c1]
    by_cases c4 : t < 1
    · have e : vesDl t = min (qi t) (min (qm t) (qo t)) := by
        unfold vesDl; rw [ite_eq_right c1, ite_eq_left c4]
      have c1' := not_lt.mp c1
      rw [e]
      by_cases c2 : t < 662172/1000000
      · rw [ite_eq_left c2]
        have : 3/10 ≤ min (qi t) (min (qm t) (qo t)) :=
          le_min (by unfold qi; nlinarith) (le_min (by unfold qm; nlinarith) (by unfold qo; nlinarith))
        linarith
      rw [ite_eq_right c2]
      have c2' := not_lt.mp c2
      by_cases c3 : t < 912/1000
      · rw [ite_eq_left c3]
        have : qm t - 1/1000 ≤ min (qi t) (min (qm t) (qo t)) :=
          le_min (by unfold qi qm; nlinarith) (le_min (by linarith) (by unfold qo qm; nlinarith))
        unfold qm at this ⊢; linarith
      · rw [ite_eq_right c3, ite_eq_left c4]
        have c3' := not_lt.mp c3
        have : 41/100 ≤ min (qi t) (min (qm t) (qo t)) :=
          le_min (by unfold qi; nlinarith) (le_min (by unfold qm; nlinarith) (by unfold qo; nlinarith))
        linarith
    · have c4' := not_lt.mp c4
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right c4]
      have : vesDl t = qo t := by unfold vesDl; rw [ite_eq_right c1, ite_eq_right c4]
      rw [this]; unfold qo; linarith
  | true =>
    simp only [ite_true]
    by_cases c1 : t < 10968/10000
    · rw [ite_eq_left c1]
      have : 0 ≤ vesKor t := by
        unfold vesKor; split_ifs
        · exact le_max_left _ _
        · exact le_rfl
      linarith
    · rw [ite_eq_right c1]
      have c1' := not_lt.mp c1
      have : vesKor t = g2 t := by
        unfold vesKor; rw [ite_eq_right (by linarith), ite_eq_right c1]
      rw [this]; unfold g2; linarith

/-- Связь `zapas` с неравенством для веса: p и v выбраны так же, как в программе. -/
theorem zapas_le {k a t u : ℕ} :
    ∃ p : ℤ, ∃ v : ℚ,
      ((2 * a ≤ 2 * (k - a) + 1 ∧ p = 0 ∧ v = 2 * (k : ℚ) - 4 * a + 1) ∨
        (¬2 * a ≤ 2 * (k - a) + 1 ∧ p = 1 ∧ v = 4 * (a : ℚ) - 1 - 2 * k)) ∧
      zapas k a t u ≤ 2 * (2 * (k : ℚ) * aO + lam - 65/100 / k)
        + 2 * (k * (aD + aK) + ves0 * -1 - 51/400 * (-1 - (v - tau * k)) ^ 2 / k - 5/10 / k)
        + 2 * vW k p t + 2 * vW k p u - (2 * k + 1) := by
  by_cases h : 2 * a ≤ 2 * (k - a) + 1
  · refine ⟨0, _, Or.inl ⟨h, rfl, rfl⟩, ?_⟩
    have w : ∀ z : ℕ, oc k z (z % 2 == 0) ≤ vW k 0 (z : ℤ) := fun z => by
      refine (oc_le z _).trans (le_of_eq ?_)
      unfold vW
      by_cases e : z % 2 = 0
      · rw [ite_eq_left (by simpa using e), ite_eq_left (by omega)]
      · rw [ite_eq_right (by simpa using e), ite_eq_right (by omega)]
    have w1 := w t
    have w2 := w u
    unfold zapas
    simp only [h, decide_true, ite_true]
    unfold aO aD aK ves0 lam tau
    linarith
  · refine ⟨1, _, Or.inr ⟨h, rfl, rfl⟩, ?_⟩
    have w : ∀ z : ℕ, oc k z (z % 2 == 1) ≤ vW k 1 (z : ℤ) := fun z => by
      refine (oc_le z _).trans (le_of_eq ?_)
      unfold vW
      by_cases e : z % 2 = 1
      · rw [ite_eq_left (by simpa using e), ite_eq_left (by omega)]
      · rw [ite_eq_right (by simpa using e), ite_eq_right (by omega)]
    have w1 := w t
    have w2 := w u
    unfold zapas
    simp only [h, decide_false, Bool.false_eq_true, ite_false]
    unfold aO aD aK ves0 lam tau
    linarith

/-! ## Особый набор на доске 2397 -/

theorem sum_chet_range (f : ℤ → ℚ) (hf : ∀ z, f (-z) = f z) (n : ℕ) :
    ∑ z ∈ chet (n + 1), f z = f 0 + 2 * ∑ i ∈ range n, f (2 * ((i : ℤ) + 1)) := by
  induction n with
  | zero => rw [chet_one, sum_singleton]; simp
  | succ n ih => rw [sum_chet_succ, ih, sum_range_succ, hf]; ring

theorem sum_nech_range (f : ℤ → ℚ) (hf : ∀ z, f (-z) = f z) (n : ℕ) :
    ∑ z ∈ nech n, f z = 2 * ∑ i ∈ range n, f (2 * (i : ℤ) + 1) := by
  induction n with
  | zero => rw [nech_zero]; simp
  | succ n ih => rw [sum_nech_succ, ih, sum_range_succ, hf]; ring

theorem net599 {Q : Finset Kletka} (h : Rasstanovka 599 Q) (hc : StolbtsyChetnosti 599 Q 0)
    (hr : StrokiChetnosti 599 Q 0) {t u : ℤ} (htu : (t = 734 ∧ u = 966) ∨ (t = 966 ∧ u = 734))
    (hD : Q.val.map polD = (obyaz 127 (599 - 127)).val + {t, -t})
    (hS : Q.val.map polS = (obyaz 127 (599 - 127)).val + {u, -u}) : False := by
  have w1 := ves00 (by norm_num) h hc hr 0
  have w2 := sum_po_liniyam hD (vW 599 0)
  have w3 := sum_po_liniyam hS (vW 599 0)
  have chet_vW : ∀ z : ℤ, vW 599 0 (-z) = vW 599 0 z := fun z => by
    unfold vW vK vD; rw [mo_neg, show -z % 2 = z % 2 by omega]
  have pr : ∀ z : ℤ, (({z, -z} : Multiset ℤ).map (vW 599 0)).sum = 2 * vW 599 0 z := fun z => by
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
      Multiset.sum_singleton, chet_vW]; ring
  rw [pr] at w2 w3
  have hM : (0 : ℚ) < M599 := by norm_num [M599]
  -- столбцы
  have c1 : ∑ x ∈ chet (599 + 1), vO 599 x
      = vO 599 0 + 2 * ∑ i ∈ range 599, vO 599 (2 * ((i : ℤ) + 1)) :=
    sum_chet_range _ (fun z => by unfold vO; rw [mo_neg]) 599
  have c2 : 0 ≤ vO 599 0 := by
    have : mo 0 = 0 := by simp [mo]
    norm_num [vO, this, vesOsi, p0]
  have c3 := nab_le (g := fun i => gO (i + 1)) (f := fun i => vO 599 (2 * ((i : ℤ) + 1))) 599
    (fun i _ => by have := gO_le (i + 1); push_cast at this; exact this)
  -- диагонали
  have d1 : ∑ z ∈ obyaz 127 (599 - 127), vW 599 0 z
      = vK 599 0 + 2 * ∑ i ∈ range 126, vK 599 (2 * ((i : ℤ) + 1)) + 2 * ∑ i ∈ range 472, vD 599 (2 * (i : ℤ) + 1) := by
    have e1 : ∑ z ∈ chet (126 + 1), vW 599 0 z = ∑ z ∈ chet (126 + 1), vK 599 z :=
      sum_congr rfl fun z hz => ite_eq_left (mem_chet.mp hz).1
    have e2 : ∑ z ∈ nech 472, vW 599 0 z = ∑ z ∈ nech 472, vD 599 z :=
      sum_congr rfl fun z hz => ite_eq_right (by have := (mem_nech.mp hz).1; omega)
    rw [obyaz, sum_disjUnion]
    rw [show (127 : ℕ) = 126 + 1 by norm_num, show 599 - (126 + 1) = 472 by norm_num, e1, e2,
      sum_chet_range _ (fun z => by unfold vK; rw [mo_neg]) 126,
      sum_nech_range _ (fun z => by unfold vD; rw [mo_neg]) 472]
  have d2 := gK_le 0
  have d3 := nab_le (g := fun i => gK (2 * i + 2)) (f := fun i => vK 599 (2 * ((i : ℤ) + 1))) 126
    (fun i _ => by
      have := gK_le (2 * i + 2)
      rwa [show ((2 * i + 2 : ℕ) : ℤ) = 2 * ((i : ℤ) + 1) by push_cast; ring] at this)
  have d4 := nab_le (g := fun i => gD (2 * i + 1)) (f := fun i => vD 599 (2 * (i : ℤ) + 1)) 472
    (fun i _ => by
      have := gD_le (2 * i + 1)
      rwa [show ((2 * i + 1 : ℕ) : ℤ) = 2 * (i : ℤ) + 1 by push_cast; ring] at this)
  -- лишние
  have m1 : mo 734 = 734 := by have := mo_nat 734; exact_mod_cast this
  have m2 : mo 966 = 966 := by have := mo_nat 966; exact_mod_cast this
  have l1 : (M599 : ℚ) * vW 599 0 734 = -(1052 * 200000000 * 734 ^ 2) + 12249 * (10000 * 734 - 6569832) ^ 2 := by
    rw [show vW 599 0 734 = vK 599 734 from ite_eq_left (by norm_num)]
    unfold vK; rw [m1]
    rw [show vesKor ((734 : ℚ) / ((599 : ℕ) : ℚ)) = g2 (734 / 599) by norm_num [vesKor]]
    norm_num [M599, g2, lam]
  have l2 : (M599 : ℚ) * vW 599 0 966 = -(1052 * 200000000 * 966 ^ 2) + 12249 * (10000 * 966 - 6569832) ^ 2 := by
    rw [show vW 599 0 966 = vK 599 966 from ite_eq_left (by norm_num)]
    unfold vK; rw [m2]
    rw [show vesKor ((966 : ℚ) / ((599 : ℕ) : ℚ)) = g2 (966 / 599) by norm_num [vesKor]]
    norm_num [M599, g2, lam]
  have s := schet599
  have s' : (1199 : ℚ) * M599 < 4 * nab (fun i => gO (i + 1)) 599
    + 2 * (gK 0 + 2 * nab (fun i => gK (2 * i + 2)) 126 + 2 * nab (fun i => gD (2 * i + 1)) 472)
    + 2 * (-(1052 * 200000000 * 734 ^ 2) + 12249 * (10000 * 734 - 6569832) ^ 2)
    + 2 * (-(1052 * 200000000 * 966 ^ 2) + 12249 * (10000 * 966 - 6569832) ^ 2) := by exact_mod_cast s
  have obshch : 4 * ∑ i ∈ range 599, vO 599 (2 * ((i : ℤ) + 1))
      + 2 * (vK 599 0 + 2 * ∑ i ∈ range 126, vK 599 (2 * ((i : ℤ) + 1)) + 2 * ∑ i ∈ range 472, vD 599 (2 * (i : ℤ) + 1))
      + 2 * vW 599 0 734 + 2 * vW 599 0 966 ≤ 1199 := by
    rcases htu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at w1 <;> linarith
  have f := mul_le_mul_of_nonneg_left obshch hM.le
  rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at d2
  linarith

/-! ## Итог -/

/-- Что говорит перебор про одну пару (k, a). -/
theorem prov00_verno {k a t u : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) (h : prov00 k a = true)
    (htu : t ≤ u) (hu : u ≤ 2 * k)
    (heq : 6 * (t * t + u * u) + 8 * (a - 1) * a * (2 * a - 1) + 4 * (k - a) * (4 * (k - a) * (k - a) - 1)
      = 4 * k * (k + 1) * (2 * k + 1)) : ch00 k a t u = true := by
  unfold prov00 at h
  dsimp only at h
  rw [← heq] at h
  have e : 6 * (t * t + u * u) + 8 * (a - 1) * a * (2 * a - 1) + 4 * (k - a) * (4 * (k - a) * (k - a) - 1)
      - (8 * (a - 1) * a * (2 * a - 1) + 4 * (k - a) * (4 * (k - a) * (k - a) - 1)) = 6 * (t * t + u * u) := by
    omega
  rw [e, ite_eq_right (by omega)] at h
  have b1 : u * u ≤ 2 * k * (2 * k) := Nat.mul_le_mul hu hu
  have b2 : t * t ≤ u * u := Nat.mul_le_mul htu htu
  rw [ite_eq_right (by nlinarith), ite_eq_left (by simp), Nat.mul_div_cancel_left _ (by norm_num)] at h
  exact hod_verno _ _ _ h t u (by omega) htu hu rfl

theorem perebor00 {k a : ℕ} (hk : 587 ≤ k) (hk2 : k < 640) (ha : 1 ≤ a) (hak : a ≤ k) :
    prov00 k a = true := by
  have h : prov00k k = true := by
    rcases (show k < 605 ∨ (605 ≤ k ∧ k < 623) ∨ 623 ≤ k by omega) with h | ⟨h, h'⟩ | h
    · have := List.all_eq_true.mp perebor00A (k - 587) (List.mem_range.mpr (by omega))
      rwa [show 587 + (k - 587) = k by omega] at this
    · have := List.all_eq_true.mp perebor00B (k - 605) (List.mem_range.mpr (by omega))
      rwa [show 605 + (k - 605) = k by omega] at this
    · have := List.all_eq_true.mp perebor00V (k - 623) (List.mem_range.mpr (by omega))
      rwa [show 623 + (k - 623) = k by omega] at this
  have := List.all_eq_true.mp h (a - 1) (List.mem_range.mpr (by omega))
  rwa [show a - 1 + 1 = a by omega] at this

/-- **Вид 00 невозможен при k >= 587**, то есть на всех досках больше 2345. -/
theorem net00_vse {k : ℕ} {Q : Finset Kletka} (hk : 587 ≤ k) (h : Rasstanovka k Q)
    (hc : StolbtsyChetnosti k Q 0) (hr : StrokiChetnosti k Q 0) : False := by
  rcases le_or_gt 640 k with hk2 | hk2
  · exact net00 hk2 h hc hr
  obtain ⟨a, ha, hak, t, u, t0, t1, u0, u1, hD, hS, hq⟩ := ostatok00 hk h hc hr
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le t0
  obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le u0
  have at' : |(t : ℤ)| ≤ 2 * (k : ℤ) := by rwa [abs_of_nonneg t0]
  have au' : |(u : ℤ)| ≤ 2 * (k : ℤ) := by rwa [abs_of_nonneg u0]
  -- уравнение в натуральных числах
  have heq : 6 * (t * t + u * u) + 8 * (a - 1) * a * (2 * a - 1) + 4 * (k - a) * (4 * (k - a) * (k - a) - 1)
      = 4 * k * (k + 1) * (2 * k + 1) := by
    have e1 := sq_obyaz a (k - a)
    have e2 := sq_chet (k + 1)
    obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, k = n + 1 + b := ⟨k - (n + 1), by omega⟩
    rw [show n + 1 + b - (n + 1) = b by omega] at *
    rw [show n + 1 - 1 = n by omega, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    push_cast at e1 e2
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · zify; push_cast at *; linarith
    · have hb2 : 1 ≤ 4 * b * b := by nlinarith
      zify [hb2]; linarith
  -- неравенство для этой пары
  have protiv : ∀ x y : ℕ, (x = t ∧ y = u) ∨ (x = u ∧ y = t) → ¬0 < zapas k a x y := by
    intro x y hxy hz
    obtain ⟨p, v, hpv, hle⟩ := zapas_le (k := k) (a := a) (t := x) (u := y)
    have hb : ((k - a : ℕ) : ℚ) = k - a := Nat.cast_sub hak
    have main := (nerav00 hk h hc hr ha hak at' au' hD hS hq (p := p) (v := v)
      (by
        rcases hpv with ⟨c, _, rfl⟩ | ⟨c, _, rfl⟩
        · have : 2 * (a : ℚ) ≤ 2 * ((k - a : ℕ) : ℚ) + 1 := by exact_mod_cast c
          rw [hb] at this; linarith
        · have : 2 * ((k - a : ℕ) : ℚ) + 1 ≤ 2 * (a : ℚ) := by exact_mod_cast (not_le.mp c).le
          rw [hb] at this; linarith)
      (by
        rw [hb]
        rcases hpv with ⟨_, e, rfl⟩ | ⟨_, e, rfl⟩
        · exact Or.inl ⟨e, by ring⟩
        · exact Or.inr ⟨e, by ring⟩)).2
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have itog : ∀ x y : ℕ, (x = t ∧ y = u) ∨ (x = u ∧ y = t) → x ≤ y → False := by
    intro x y hxy hle
    have hy : y ≤ 2 * k := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hch := prov00_verno ha hak (perebor00 hk hk2 ha hak) hle hy
      (by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact heq
          · rw [add_comm (x * x)]; exact heq)
    unfold ch00 at hch
    rw [Bool.or_eq_true] at hch
    rcases hch with hch | hch
    · exact protiv x y hxy (of_decide_eq_true hch)
    · simp only [Bool.and_eq_true, beq_iff_eq] at hch
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hch
      refine net599 h hc hr ?_ hD hS
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
  rcases le_total t u with htu | htu
  · exact itog t u (Or.inl ⟨rfl, rfl⟩) htu
  · exact itog u t (Or.inr ⟨rfl, rfl⟩) htu

end Granica
