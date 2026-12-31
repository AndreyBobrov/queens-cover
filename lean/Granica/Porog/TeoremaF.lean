import Granica.Porog.Osnova7
import Granica.Porog.FerziPoKlassam
import Granica.Porog.FurieKlassy
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.ZMod.Basic

/-!
# Теорема F: равномерность классов по модулю m до m = 0,0094·n (`RavnomernostDo 94`)

Подсчёт по ферзям в `FerziPoKlassam.lean`; в сумме асимметрий сохранён множитель «доля непустых классов».
Конечная часть: `svyortka_vosmaya` из `FurieKlassy.lean`, без преобразования Фурье.
На деле доказано до m = 0,0107·n (`ravnomernost_107`).
-/

namespace Granica.Porog.TeoremaF

open Finset FerziPoKlassam

/-! ## Счёт по остаткам -/

/-! ## Чётность -/

/-- Решения `y + y = 0`. -/
private lemma dvazhdy_nol (m : ℕ) [NeZero m] (y : ZMod m) (h : y + y = 0) :
    y = 0 ∨ 2 * y.val = m := by
  have h1 : ((y.val + y.val : ℕ) : ZMod m) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, h]
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h1
  have h2 := ZMod.val_lt y
  have h3 : q < 2 := by
    by_contra h4
    have : m * 2 ≤ m * q := Nat.mul_le_mul_left _ (not_lt.1 h4)
    omega
  interval_cases q
  · left
    rw [← ZMod.val_eq_zero]; omega
  · right; omega

/-- Число решений `y + y = e`. -/
private noncomputable def tau (m : ℕ) [NeZero m] (e : ℤ) : ℕ :=
  (univ.filter fun y : ZMod m => y + y = (e : ZMod m)).card

private lemma tau_nechet (m : ℕ) [NeZero m] (hm : m % 2 = 1) (e : ℤ) : tau m e = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, m = 2 * l + 1 := ⟨m / 2, by omega⟩
  have h0 : ((e * (l + 1) : ℤ) : ZMod m) + ((e * (l + 1) : ℤ) : ZMod m) = (e : ZMod m) := by
    rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-e, by rw [hl]; push_cast; ring⟩
  rw [tau, card_eq_one]
  refine ⟨((e * (l + 1) : ℤ) : ZMod m), ?_⟩
  ext y
  rw [mem_filter, mem_singleton]
  constructor
  · intro h
    have h1 : (y - ((e * (l + 1) : ℤ) : ZMod m)) + (y - ((e * (l + 1) : ℤ) : ZMod m)) = 0 := by
      rw [show ∀ a b : ZMod m, (a - b) + (a - b) = (a + a) - (b + b) from fun a b => by abel,
        h.2, h0, sub_self]
    rcases dvazhdy_nol m _ h1 with h2 | h2
    · exact sub_eq_zero.1 h2
    · omega
  · rintro rfl
    exact ⟨mem_univ _, h0⟩

private lemma tau_chet (m : ℕ) [NeZero m] (hm : m % 2 = 0) (e : ℤ) :
    tau m e = if e % 2 = 0 then 2 else 0 := by
  obtain ⟨l, hl⟩ : ∃ l, m = 2 * l := ⟨m / 2, by omega⟩
  have hm0 : m ≠ 0 := NeZero.ne m
  split_ifs with he
  · obtain ⟨u, hu⟩ : ∃ u, e = 2 * u := ⟨e / 2, by omega⟩
    have hll : (l : ZMod m) + l = 0 := by
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]; exact ⟨1, by omega⟩
    have hl0 : (l : ZMod m) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    have hue : (u : ZMod m) + u = (e : ZMod m) := by rw [hu]; push_cast; ring
    rw [tau, card_eq_two]
    refine ⟨(u : ZMod m), (u : ZMod m) + l, fun h => hl0 (by simpa using h.symm), ?_⟩
    ext y
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro h
      have h1 : (y - (u : ZMod m)) + (y - (u : ZMod m)) = 0 := by
        rw [show ∀ a b : ZMod m, (a - b) + (a - b) = (a + a) - (b + b) from fun a b => by abel,
          h.2, hue, sub_self]
      rcases dvazhdy_nol m _ h1 with h2 | h2
      · exact Or.inl (sub_eq_zero.1 h2)
      · right
        have h3 : (y - (u : ZMod m)).val = l := by omega
        have h4 := ZMod.natCast_zmod_val (y - (u : ZMod m))
        rw [h3] at h4
        rw [h4]; abel
    · rintro (rfl | rfl)
      · exact ⟨mem_univ _, hue⟩
      · refine ⟨mem_univ _, ?_⟩
        rw [show ∀ a b : ZMod m, (a + b) + (a + b) = (a + a) + (b + b) from fun a b => by abel,
          hue, hll, add_zero]
  · rw [tau, card_eq_zero, filter_eq_empty_iff]
    intro y _ h
    have h1 : (((y.val + y.val : ℕ) : ℤ) : ZMod m) = (e : ZMod m) := by
      rw [Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val, h]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    obtain ⟨q, hq⟩ := h1
    have hl' : (m : ℤ) = 2 * l := by exact_mod_cast hl
    rw [hl'] at hq
    push_cast at hq
    have : e = 2 * (l * q + y.val) := by linarith
    omega

/-- Если чётных и нечётных почти поровну, сумма по чётным сдвигам почти равна всей. -/
private lemma chet_sdvig (m : ℕ) [NeZero m] (X : Finset ℤ) (t : ℕ)
    (h0 : (X.filter (· % 2 = 0)).card ≤ (X.filter (· % 2 = 1)).card + t)
    (h1 : (X.filter (· % 2 = 1)).card ≤ (X.filter (· % 2 = 0)).card + t) (w : ZMod m) :
    |∑ y, chislo X m (w + (y + y)) - X.card| ≤ t := by
  have h2 : ∑ y, chislo X m (w + (y + y)) = ((∑ x ∈ X, tau m (x - w.val) : ℕ) : ℝ) := by
    simp only [chislo]
    rw [sum_comm, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [tau, sum_boole]
    congr 2
    refine filter_congr fun y _ => ?_
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, eq_sub_iff_add_eq', eq_comm]
  rw [h2]
  have h3 : (X.filter (· % 2 = 0)).card + (X.filter (· % 2 = 1)).card = X.card := by
    rw [← card_filter_add_card_filter_not (s := X) (· % 2 = 0)]
    congr 2
    exact filter_congr fun x _ => by omega
  have h4 : ∑ x ∈ X, tau m (x - w.val) ≤ X.card + t ∧ X.card ≤ ∑ x ∈ X, tau m (x - w.val) + t := by
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · simp only [tau_chet m hm]
      rw [← sum_filter, sum_const, smul_eq_mul]
      rcases Nat.mod_two_eq_zero_or_one w.val with hw | hw
      · rw [show X.filter (fun x => (x - (w.val : ℤ)) % 2 = 0) = X.filter (· % 2 = 0) from
          filter_congr fun x _ => by omega]
        omega
      · rw [show X.filter (fun x => (x - (w.val : ℤ)) % 2 = 0) = X.filter (· % 2 = 1) from
          filter_congr fun x _ => by omega]
        omega
    · simp only [tau_nechet m hm, sum_const, smul_eq_mul, mul_one]
      omega
  obtain ⟨h5, h6⟩ := h4
  have h5' : ((∑ x ∈ X, tau m (x - w.val) : ℕ) : ℝ) ≤ X.card + t := by exact_mod_cast h5
  have h6' : (X.card : ℝ) ≤ ((∑ x ∈ X, tau m (x - w.val) : ℕ) : ℝ) + t := by exact_mod_cast h6
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## Факт 2 по всем парам классов -/

variable {G κ : Type*} [AddCommGroup G] [Fintype G]

/-! ## Набор линий нарушителя -/

/-! ## Пустые классы почти симметричны относительно занятых столбцов -/

/-- Столбцы: пустых классов не больше одной восьмой. -/
private lemma stolbtsy (h1 : Svedenie2) {k : ℕ} {C : Finset (ℤ × ℤ)} (m : ℕ) [NeZero m]
    (hk : 15000 ≤ k) (hN : Narushitel k C) (hm : 10000 * m ≤ 107 * (4 * k + 1)) :
    8 * ∑ i, (1 - est (svobStolbtsy k C) m i) ≤ m := by
  have hL := h1 k C (by omega) hN.1 hN.2.1 hN.2.2
  have has := asimmetriya m hN.1 hL _ rfl
  have hch := svob_chet (by omega) hL
  have hzc := zan_chet hL.doskaA
  have hsv := dve_chetnosti (svobStolbtsy k C)
  have hra := hL.razA
  set A := svobStolbtsy k C with hAdef
  set X := Icc (-(2 * k : ℤ)) (2 * k) \ A with hXdef
  have hzs := dve_chetnosti X
  have hXc : 2 * k ≤ X.card + 11 ∧ X.card ≤ 2 * k + 1 := by omega
  have hsA := chet_sdvig m A 12 (by omega) (by omega)
  have hsX := chet_sdvig m X 13 (by omega) (by omega)
  have hXd : ∀ x ∈ X, -(2 * k : ℤ) ≤ x ∧ x ≤ 2 * k := fun x hx => mem_Icc.1 (mem_sdiff.1 hx).1
  have hXC : X ⊆ C.image fun c => c.1 - 2 * k := by
    intro x hx
    obtain ⟨h2, h3⟩ := mem_sdiff.1 hx
    by_contra h4
    exact h3 (mem_sdiff.2 ⟨h2, h4⟩)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hcard : (Fintype.card (ZMod m) : ℝ) = m := by rw [ZMod.card]
  have hkR : (15000 : ℝ) ≤ k := by exact_mod_cast hk
  have hmR : 10000 * (m : ℝ) ≤ 107 * (4 * k + 1) := by exact_mod_cast hm
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 4 * k + 1 := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; positivity
  have hX1 : (2 * k : ℝ) ≤ X.card + 11 := by exact_mod_cast hXc.1
  have hX2 : (X.card : ℝ) ≤ 2 * k + 1 := by exact_mod_cast hXc.2
  have hA2 : (2 * k : ℝ) ≤ A.card := by exact_mod_cast hra
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 * m / n := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hun : u * n = 2 * m := by rw [hu]; field_simp
  have hu1 : u ≤ 0.0214 := by rw [hu, div_le_iff₀ hn0]; linarith
  have hum : u * 60001 ≤ 2 * m := by
    rw [← hun]; exact mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have hsum : ∀ g : ZMod m → ℝ, ∑ i, chislo X m i * u * g i = u * ∑ x ∈ X, g x := by
    intro g
    rw [← chislo_summa X m g, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hV : ∑ i, chislo X m i * u = u * X.card := by
    rw [← sum_mul, chislo_vsego, mul_comm]
  have key := FurieKlassy.svyortka_vosmaya (fun i => chislo X m i * u) (fun i => 1 - est A m i)
    u hu0.le hu1 (fun i => mul_nonneg (chislo_neotr _ _ _) hu0.le) ?_
    (fun i => sub_nonneg.2 (est_gran _ _ _).2) (fun i => by linarith [(est_gran A m i).1])
    ?_ ?_ ?_ ?_ ?_
  · exact key
  · -- вес не больше 2 + u
    intro i
    have h2 := chislo_le k m X i hXd
    have h3 : (chislo X m i * u) * n ≤ (2 + u) * n := by
      have : chislo X m i * u * n = 2 * (m * chislo X m i) := by rw [mul_assoc, hun]; ring
      rw [this, add_mul, hun, hn]; linarith
    exact le_of_mul_le_mul_right h3 hn0
  · rw [hV]
    have h2 : u * (n - 23) ≤ u * (2 * X.card) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
    linarith
  · rw [hV]
    have h2 : u * (2 * X.card) ≤ u * (n + 1) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
    linarith
  · -- чётные сдвиги веса
    intro w
    rw [hV, ← sum_mul, mul_comm u, ← sub_mul, abs_mul, abs_of_pos hu0]
    have h2 := mul_le_mul_of_nonneg_right (hsX w) hu0.le
    push_cast at h2
    linarith
  · -- чётные сдвиги множества пустых классов
    intro w
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, mul_one]
    have h2 := (abs_le.1 (hsA w)).1
    push_cast at h2
    have h3 : (m : ℝ) * ∑ y, chislo A m (w + (y + y)) ≤ (n + m) * ∑ y, est A m (w + (y + y)) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun y _ => ?_
      have h4 := mul_le_mul_of_nonneg_left (chislo_le k m A (w + (y + y)) hL.doskaA)
        (est_gran A m (w + (y + y))).1
      have h5 := est_chislo A m (w + (y + y))
      rw [hn]
      calc _ = est A m (w + (y + y)) * (m * chislo A m (w + (y + y))) := by
            rw [mul_left_comm, h5]
        _ ≤ _ := h4
        _ = _ := by ring
    set E := ∑ y, est A m (w + (y + y))
    have hE : 0 ≤ E := sum_nonneg fun y _ => (est_gran _ _ _).1
    have h4 : (m : ℝ) * (2 * k - 12) ≤ m * ∑ y, chislo A m (w + (y + y)) :=
      mul_le_mul_of_nonneg_left (by linarith) hm0.le
    have h5 : (n + m) * E ≤ 1.0107 * n * E := mul_le_mul_of_nonneg_right (by linarith) hE
    have h6 : (m : ℝ) * (0.499497 * n) ≤ m * (2 * k - 12) :=
      mul_le_mul_of_nonneg_left (by rw [hn]; linarith) hm0.le
    have h9 : 0 ≤ (m : ℝ) * n := by positivity
    have h7 : n * (0.4942 * m) ≤ n * E := by linarith
    have h8 := le_of_mul_le_mul_left h7 hn0
    linarith
  · -- почти симметрия
    have h2 : ∀ i : ZMod m, ∑ a, (1 - est A m a) - ∑ a, (1 - est A m a) * (1 - est A m (i + i - a))
        = ∑ a, est A m a - ∑ a, est A m a * est A m (i + i - a) := by
      intro i
      rw [← Equiv.sum_comp (Equiv.subLeft (i + i)) (est A m), ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by simp only [Equiv.subLeft_apply]; ring
    have h3 : ∀ i : ZMod m, 0 ≤ ∑ a, est A m a - ∑ a, est A m a * est A m (i + i - a) := by
      intro i
      rw [← sum_sub_distrib]
      exact sum_nonneg fun a _ => sub_nonneg.2
        (mul_le_of_le_one_right (est_gran _ _ _).1 (est_gran _ _ _).2)
    simp only [h2]
    rw [hsum fun i => ∑ a, est A m a - ∑ a, est A m a * est A m (i + i - a)]
    have h4 := (sum_le_sum_of_subset_of_nonneg hXC fun x _ _ => h3 (x : ZMod m)).trans
      (sum_image_le_of_nonneg fun x _ => h3 (x : ZMod m))
    have h5 := mul_le_mul_of_nonneg_left (h4.trans has) hu0.le
    refine h5.trans ?_
    have h6 : ∑ a, (1 - est A m a) = m - ∑ a, est A m a := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, mul_one]
    have h7 := mul_le_mul_of_nonneg_right hum hm0.le
    have h8 : 0 ≤ (m : ℝ) ^ 2 := by positivity
    rw [h6]
    linarith

/-! ## Возврат к формулировке -/

/-- Число пустых классов через остатки. -/
private lemma pustyh_summa (A : Finset ℤ) (m : ℕ) [NeZero m] :
    ((pustyhKlassov A (m : ℤ) : ℕ) : ℝ) = ∑ i, (1 - est A m i) := by
  have h1 : ∀ i, 1 - est A m i
      = if (A.filter fun x : ℤ => (x : ZMod m) = i) = ∅ then (1 : ℝ) else 0 := by
    intro i
    unfold est
    by_cases h : (A.filter fun x : ℤ => (x : ZMod m) = i) = ∅
    · simp only [h, Finset.not_nonempty_empty, ite_true, ite_false, sub_zero]
    · simp only [h, ne_empty_iff_nonempty.1 h, ite_true, ite_false, sub_self]
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hkl : ∀ r ∈ Ico (0 : ℤ) m,
      klass A m r = A.filter fun x : ℤ => (x : ZMod m) = (r : ZMod m) := by
    intro r hr
    obtain ⟨h2, h3⟩ := mem_Ico.1 hr
    refine filter_congr fun x _ => ?_
    rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt h2 h3]
  simp only [h1]
  rw [sum_boole, pustyhKlassov]
  congr 1
  refine card_bij (fun r _ => (r : ZMod m)) ?_ ?_ ?_
  · intro r hr
    obtain ⟨h2, h3⟩ := mem_filter.1 hr
    exact mem_filter.2 ⟨mem_univ _, by rw [← hkl r h2]; exact h3⟩
  · intro r hr s hs h
    obtain ⟨h2, h3⟩ := mem_Ico.1 (mem_filter.1 hr).1
    obtain ⟨h4, h5⟩ := mem_Ico.1 (mem_filter.1 hs).1
    rwa [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt h2 h3, Int.emod_eq_of_lt h4 h5] at h
  · intro i hi
    have h2 : ((i.val : ℤ) : ZMod m) = i := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have h3 : (i.val : ℤ) ∈ Ico (0 : ℤ) m :=
      mem_Ico.2 ⟨by positivity, by exact_mod_cast ZMod.val_lt i⟩
    refine ⟨i.val, mem_filter.2 ⟨h3, ?_⟩, h2⟩
    rw [hkl _ h3, h2]
    exact (mem_filter.1 hi).2

end Granica.Porog.TeoremaF

namespace Granica.Porog

open TeoremaF FerziPoKlassam

/-- Пустых классов по модулю `m` не больше одной восьмой при m ≤ 0,0107·n. -/
theorem ravnomernost_107 (h1 : Svedenie2) : RavnomernostDo 107 := by
  intro k C m hk hN hm1 hm
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
  have : NeZero m := ⟨by omega⟩
  have hm' : 10000 * m ≤ 107 * (4 * k + 1) := by omega
  have h2 := stolbtsy h1 m hk hN hm'
  have h3 := stolbtsy h1 m hk (perestanovka hN) hm'
  rw [svob_perest, ← pustyh_summa] at h3
  rw [← pustyh_summa] at h2
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩

end Granica.Porog

#print axioms Granica.Porog.ravnomernost_107
