import Granica.Porog.Osnova12
import Granica.Porog.FerziPoKlassam
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.ZMod.Basic

/-!
# Нет пустых классов по малым модулям (`LemmaNetPustyh`)

Ход точный, без долей и без преобразования Фурье. Сумма асимметрий по ферзям не больше 2m + 2mP, где P число
непустых классов. Есть пустой класс, значит, P ≤ m - 1, и ферзей, чей столбец не центр симметрии
набора непустых классов, не больше 2m². У наименьшего модуля с пустым классом набор не переходит в себя
ни при каком сдвиге, поэтому все центры сравнимы по модулю l, где l = m (m нечётно) или l = m/2 (m чётно).
Занятых столбцов около 2k, а в одном таком классе их не больше k + 7 (l = 2) или (4k+4)/3 (l ≥ 3).
Выходит 3m² + 19 > k. Счёт по ферзям общий с `TeoremaF.lean`: `FerziPoKlassam.lean`.
-/

namespace Granica.Porog.NetPustyh

open Finset FerziPoKlassam

/-! ## Счёт по остаткам -/

/-! ## Набор линий нарушителя -/

/-! ## Пустые классы почти симметричны относительно занятых столбцов -/

/-! ## Симметрия набора непустых классов -/

/-- Класс числа `r` по модулю `m` непуст. -/
private def nep (A : Finset ℤ) (m r : ℤ) : Prop := ∃ x ∈ A, m ∣ x - r

/-- `i` центр симметрии набора непустых классов. -/
private def tsentr (A : Finset ℤ) (m i : ℤ) : Prop := ∀ r, nep A m r → nep A m (2 * i - r)

private lemma nep_sdvig {A : Finset ℤ} {m r s : ℤ} (h : m ∣ r - s) (hr : nep A m r) : nep A m s := by
  obtain ⟨x, hx, h1⟩ := hr
  exact ⟨x, hx, by have := dvd_add h1 h; rwa [sub_add_sub_cancel] at this⟩

private lemma est_nep (A : Finset ℤ) (m : ℕ) (r : ℤ) :
    (nep A m r → est A m (r : ZMod m) = 1) ∧ (¬ nep A m r → est A m (r : ZMod m) = 0) := by
  have h : nep A m r ↔ (A.filter fun x : ℤ => (x : ZMod m) = (r : ZMod m)).Nonempty := by
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, mem_filter.2 ⟨hx, ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h).symm⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨hx, h⟩ := mem_filter.1 hx
      exact ⟨x, hx, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm⟩
  unfold est
  exact ⟨fun h1 => ite_eq_left (h.1 h1), fun h1 => ite_eq_right fun h2 => h1 (h.2 h2)⟩

/-- Два центра дают сдвиг; если он не кратен `m`, пустой класс есть и по меньшему модулю. -/
private lemma sdvig_tsentrov {A : Finset ℤ} {m : ℕ} (hm : 0 < m) {r₀ i j : ℤ} (h0 : ¬ nep A m r₀)
    (hd : ∀ d : ℕ, 0 < d → d < m → ∀ r, nep A d r) (hi : tsentr A m i) (hj : tsentr A m j) :
    (m : ℤ) ∣ 2 * (i - j) := by
  by_contra hn
  obtain ⟨h, hh⟩ : ∃ h, h = 2 * (i - j) := ⟨_, rfl⟩
  rw [← hh] at hn
  have h1 : ∀ r, nep A m r → nep A m (r + h) := fun r hr => by
    have := hi _ (hj r hr)
    rwa [show 2 * i - (2 * j - r) = r + h by rw [hh]; ring] at this
  have h2 : ∀ (q : ℕ) r, nep A m r → nep A m (r + h * q) := by
    intro q
    induction q with
    | zero => intro r hr; simpa using hr
    | succ q ih =>
      intro r hr
      have := h1 _ (ih r hr)
      rwa [show r + h * q + h = r + h * ((q + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  -- наибольший общий делитель сдвига и модуля
  have hg0 : 0 < Int.gcd h m := Int.gcd_pos_of_ne_zero_right _ hm'
  have hgm : Int.gcd h m ∣ m := by exact_mod_cast Int.gcd_dvd_right h (m : ℤ)
  have hglt : Int.gcd h m < m := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hm hgm) fun he => hn ?_
    have := Int.gcd_dvd_left h (m : ℤ)
    rwa [he] at this
  obtain ⟨x, hx, w, hw⟩ := hd _ hg0 hglt r₀
  have hb := Int.gcd_eq_gcd_ab h m
  set u := Int.gcdA h m
  set v := Int.gcdB h m
  have hq := Int.emod_nonneg (-(u * w)) hm'
  have h3 := h2 (-(u * w) % (m : ℤ)).toNat x ⟨x, hx, by simp⟩
  rw [Int.toNat_of_nonneg hq] at h3
  refine h0 (nep_sdvig ?_ h3)
  have h4 := Int.emod_add_mul_ediv (-(u * w)) m
  set e := -(u * w) % (m : ℤ)
  set f := -(u * w) / (m : ℤ)
  refine ⟨v * w - h * f, ?_⟩
  have h5 : x = r₀ + (h * u + m * v) * w := by rw [← hb]; linarith
  have h6 : e = -(u * w) - m * f := by linarith
  rw [h5, h6]; ring

/-- Ферзей, чей столбец не центр симметрии, не больше 2m². -/
private lemma ploho {k : ℕ} {C : Finset (ℤ × ℤ)} (m : ℕ) [NeZero m] (hC : C.card = 2 * k + 1)
    (hL : Linii k (svobStolbtsy k C) (svobStroki k C) (zanSummy k C) (zanRaznosti C))
    {r₀ : ℤ} (h0 : ¬ nep (svobStolbtsy k C) m r₀)
    (X : Finset ℤ) (hX : X ⊆ C.image fun c => c.1 - 2 * k)
    (hXn : ∀ x ∈ X, ¬ tsentr (svobStolbtsy k C) m x) : X.card ≤ 2 * m ^ 2 := by
  have has := asimmetriya m hC hL _ rfl
  set A := svobStolbtsy k C with hA
  have hcard : (Fintype.card (ZMod m) : ℝ) = m := by rw [ZMod.card]
  have hP : ∑ i, est A m i ≤ m - 1 := by
    have h1 : 1 ≤ ∑ i, (1 - est A m i) := by
      have h2 := single_le_sum (f := fun i => 1 - est A m i)
        (fun i _ => sub_nonneg.2 (est_gran A m i).2) (mem_univ (r₀ : ZMod m))
      simp only [(est_nep A m r₀).2 h0, sub_zero] at h2
      exact h2
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, mul_one] at h1
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℤ → ℝ, t = fun x : ℤ => ∑ i, est A m i
      - ∑ i, est A m i * est A m ((x : ZMod m) + (x : ZMod m) - i) := ⟨_, rfl⟩
  have ht' : ∀ x, t x = ∑ i, est A m i * (1 - est A m ((x : ZMod m) + (x : ZMod m) - i)) := by
    intro x
    rw [ht]
    simp only [mul_sub, mul_one, sum_sub_distrib]
  have hneg : ∀ (x : ℤ) (i : ZMod m),
      0 ≤ est A m i * (1 - est A m ((x : ZMod m) + (x : ZMod m) - i)) := fun x i =>
    mul_nonneg (est_gran _ _ _).1 (sub_nonneg.2 (est_gran _ _ _).2)
  have ht0 : ∀ x, 0 ≤ t x := fun x => by rw [ht']; exact sum_nonneg fun i _ => hneg x i
  have ht1 : ∀ x ∈ X, 1 ≤ t x := by
    intro x hx
    have h1 := hXn x hx
    unfold tsentr at h1
    push Not at h1
    obtain ⟨r, hr, hr'⟩ := h1
    have h2 := single_le_sum (fun i _ => hneg x i) (mem_univ (r : ZMod m))
    rw [← ht', (est_nep A m r).1 hr,
      show (x : ZMod m) + (x : ZMod m) - (r : ZMod m) = ((2 * x - r : ℤ) : ZMod m) by
        push_cast; ring, (est_nep A m _).2 hr'] at h2
    linarith
  have h1 : (X.card : ℝ) ≤ ∑ x ∈ X, t x := by
    have := sum_le_sum ht1
    simpa using this
  have h2 : ∑ x ∈ X, t x ≤ ∑ c ∈ C, t (c.1 - 2 * k) :=
    (sum_le_sum_of_subset_of_nonneg hX fun x _ _ => ht0 x).trans
      (sum_image_le_of_nonneg fun x _ => ht0 x)
  have h3 : ∑ c ∈ C, t (c.1 - 2 * k) ≤ 2 * m + 2 * m * ∑ i, est A m i := by
    rw [ht]; exact has
  have h4 : (2 * m : ℝ) * ∑ i, est A m i ≤ 2 * m * (m - 1) :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  have h5 : (X.card : ℝ) ≤ 2 * m ^ 2 := by linarith
  exact_mod_cast h5

/-- Столбцы: пустых классов нет, если 3m² + 19 ≤ k. -/
private lemma stolbtsy (h1 : Svedenie2) {k : ℕ} {C : Finset (ℤ × ℤ)} (hN : Narushitel k C) :
    ∀ m : ℕ, 0 < m → 3 * m ^ 2 + 19 ≤ k → ∀ r, nep (svobStolbtsy k C) m r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm hk
  by_contra hcon
  push Not at hcon
  obtain ⟨r₀, h0⟩ := hcon
  have hL := h1 k C (by omega) hN.1 hN.2.1 hN.2.2
  have hch := svob_chet (by omega) hL
  have hzc := zan_chet hL.doskaA
  have hsv := dve_chetnosti (svobStolbtsy k C)
  have hra := hL.razA
  have : NeZero m := ⟨hm.ne'⟩
  have hpl := ploho m hN.1 hL h0
  set A := svobStolbtsy k C with hA
  set X := Icc (-(2 * k : ℤ)) (2 * k) \ A with hXdef
  have hzs := dve_chetnosti X
  have hXd : ∀ x ∈ X, -(2 * k : ℤ) ≤ x ∧ x ≤ 2 * k := fun x hx => mem_Icc.1 (mem_sdiff.1 hx).1
  have hXC : X ⊆ C.image fun c => c.1 - 2 * k := by
    intro x hx
    obtain ⟨h2, h3⟩ := mem_sdiff.1 hx
    by_contra h4
    exact h3 (mem_sdiff.2 ⟨h2, h4⟩)
  have hts : ∀ i j, tsentr A m i → tsentr A m j → (m : ℤ) ∣ 2 * (i - j) := fun i j hi hj =>
    sdvig_tsentrov hm h0 (fun d hd hdm => ih d hdm hd (by nlinarith)) hi hj
  -- модули 1 и 2
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hpar : ∀ s : ℤ, 0 < (A.filter (· % 2 = s)).card → ∃ x ∈ A, x % 2 = s := fun s hs => by
      obtain ⟨x, hx⟩ := card_pos.1 hs
      exact ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
    obtain ⟨x, hx, hx2⟩ := hpar 0 (by omega)
    obtain ⟨y, hy, hy2⟩ := hpar 1 (by omega)
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · exact h0 ⟨x, hx, by simp⟩
    · rcases Int.emod_two_eq_zero_or_one r₀ with h | h
      · exact h0 ⟨x, hx, by push_cast; omega⟩
      · exact h0 ⟨y, hy, by push_cast; omega⟩
  classical
  have hbad := hpl (X.filter fun x => ¬ tsentr A m x) ((filter_subset _ _).trans hXC)
    fun x hx => (mem_filter.1 hx).2
  have hsplit := card_filter_add_card_filter_not (s := X) (tsentr A m)
  rcases (X.filter (tsentr A m)).eq_empty_or_nonempty with he | ⟨j, hj⟩
  · rw [he, card_empty] at hsplit
    omega
  have hj := (mem_filter.1 hj).2
  -- все центры в одном классе по модулю l = m или m/2
  obtain ⟨l, hl2, hl⟩ : ∃ l : ℕ, 2 ≤ l ∧ ∀ x, tsentr A m x → (l : ℤ) ∣ x - j := by
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · refine ⟨m / 2, by omega, fun x hx => ?_⟩
      obtain ⟨q, hq⟩ := hts x j hx hj
      have h2 : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by omega
      rw [h2, mul_assoc] at hq
      exact ⟨q, by linarith⟩
    · refine ⟨m, by omega, fun x hx => ?_⟩
      have h3 : IsCoprime (m : ℤ) 2 := ⟨1, -((m : ℤ) / 2), by omega⟩
      exact h3.dvd_of_dvd_mul_left (hts x j hx hj)
  rcases hl2.eq_or_lt with rfl | hl3
  · -- одна чётность
    have hsub : X.filter (tsentr A m) ⊆ X.filter (· % 2 = j % 2) := by
      intro x hx
      obtain ⟨hx, hxt⟩ := mem_filter.1 hx
      have := hl x hxt
      push_cast at this
      exact mem_filter.2 ⟨hx, by omega⟩
    have h2 := card_le_card hsub
    rcases Int.emod_two_eq_zero_or_one j with h | h <;> rw [h] at h2 <;> omega
  · -- один класс по модулю не меньше трёх
    have : NeZero l := ⟨by omega⟩
    have hsub : X.filter (tsentr A m) ⊆ X.filter fun x : ℤ => (x : ZMod l) = (j : ZMod l) := by
      intro x hx
      obtain ⟨hx, hxt⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hx, ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (hl x hxt)).symm⟩
    have h2 := card_le_card hsub
    have h3 := chislo_le k l X (j : ZMod l) hXd
    rw [chislo_card] at h3
    have h4 : l * (X.filter fun x : ℤ => (x : ZMod l) = (j : ZMod l)).card ≤ 4 * k + 1 + l := by
      exact_mod_cast h3
    obtain ⟨y, hy⟩ : ∃ y, y = (X.filter fun x : ℤ => (x : ZMod l) = (j : ZMod l)).card := ⟨_, rfl⟩
    rw [← hy] at h2 h4
    have h5 : 3 * y ≤ 4 * k + 4 := by
      by_contra h6
      obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      have h8 : 3 * z ≤ l * z := Nat.mul_le_mul_right _ hl3
      have h9 : l * (z + 1) = l * z + l := by ring
      omega
    omega

/-! ## Возврат к формулировке -/

/-- Общий вид: у нарушителя нет пустых классов по модулю `m`, если 3m² + 19 ≤ k. -/
theorem net_pustyh_obshchee (h1 : Svedenie2) (k : ℕ) (C : Finset (ℤ × ℤ)) (m : ℤ)
    (hN : Narushitel k C) (hm : 1 ≤ m) (hk : 3 * m ^ 2 + 19 ≤ k) :
    pustyhKlassov (svobStolbtsy k C) m = 0 ∧ pustyhKlassov (svobStroki k C) m = 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
  have hm' : 0 < m := by omega
  have hk' : 3 * m ^ 2 + 19 ≤ k := by exact_mod_cast hk
  have hp : ∀ A : Finset ℤ, (∀ r, nep A m r) → pustyhKlassov A (m : ℤ) = 0 := by
    intro A h
    rw [pustyhKlassov, card_eq_zero, filter_eq_empty_iff]
    intro r hr he
    obtain ⟨h2, h3⟩ := mem_Ico.1 hr
    obtain ⟨x, hx, h4⟩ := h r
    have h5 : x ∈ klass A m r := mem_filter.2 ⟨hx, by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h4), Int.emod_eq_of_lt h2 h3]⟩
    rw [he] at h5
    exact notMem_empty _ h5
  have h2 := stolbtsy h1 (perestanovka hN) m hm' hk'
  rw [svob_perest] at h2
  exact ⟨hp _ (stolbtsy h1 hN m hm' hk'), hp _ h2⟩

end Granica.Porog.NetPustyh

namespace Granica.Porog

/-- Нет пустых классов по модулям от 2 до 5 при k ≥ 587. -/
theorem lemma_net_pustyh (h1 : Svedenie2) : LemmaNetPustyh := by
  intro k C m hk hN hm hm5
  exact NetPustyh.net_pustyh_obshchee h1 k C m hN (by omega) (by
    have : (587 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith)

end Granica.Porog

#print axioms Granica.Porog.lemma_net_pustyh
