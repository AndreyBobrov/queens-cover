import Granica.Porog.KrajBez4

/-!
# Тридцать пять линий через d и ещё один класс (`dokazatelstva/kraj-bez-progressij.md`, раздел 5, теорема 7а)

k ≥ 587, нарушитель, любой край, d ≥ 2. Линии с номерами 0, d, 2d, ..., 34d не бывают все свободны, если прочие свободные
линии между 0 и 34d лежат в одном классе по модулю d (`net_reshetki_i_klassa`). При d ≤ 4 это `net_cherez_d`, там прочие
линии любые, поэтому здесь доказан случай d ≥ 5.

Хвост, которому не отвечает ни решётка, ни второй класс, не длиннее 1 + 2λ, где λ его потери (`korotkij_hvost`), а всех
потерь не больше восьми. Остальные хвосты лежат в двух классах, в каждом по лемме К немного мест, и разностей не хватает.
-/

namespace Granica.Porog

open Finset

/-- Сколько строк с отступами 2dp-σ, 1 ≤ p ≤ 17, накрыто на столбце `a` разностями. -/
private def dyrSigma (V : Finset ℤ) (a c d σ : ℤ) : Finset ℤ := (Icc (1 : ℤ) 17).filter fun p => c - a + 2 * d * p - σ ∈ V

/-- **Короткий хвост.** n' = min(n, 18), где n длина хвоста σ. Тогда n' ≤ 1 + 2λ, где λ это потери строки `c` на классе
хвоста и число накрытых разностями строк с отступами 2dp-σ. -/
private theorem korotkij_hvost {k : ℕ} {E F U V : Finset ℤ} {a b c t d σ : ℤ} (R : Resh k E F U V a b c t d) (h0 : 0 ≤ σ)
    (h1 : σ < 2 * d) : min (hv V a b c d σ) 18 ≤
      1 + 2 * (potK E U V a b c (2 * d) (a + σ) + (dyrSigma V a c d σ).card) := by
  have hd := R.hd
  have hN := R.nar.nab.lin.nakryto
  have hc := R.nar.nab.kF.levyj
  have hd2 : (0 : ℤ) < 2 * d := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = min (hv V a b c d σ) 18 := ⟨_, rfl⟩
  rw [← hn]
  have inj : Function.Injective fun j : ℤ => a + σ + 2 * d * j := fun i j h => mul_left_cancel₀ hd2.ne' (add_left_cancel h)
  set S := (Icc a b).filter fun x => 2 * d ∣ x - (a + σ) with hS
  have zn : ∀ j, 0 ≤ j → j < n → a + σ + 2 * d * j ∈ S ∧ c - (a + σ + 2 * d * j) ∈ V := fun j j0 j1 => by
    have h := hv_zan (V := V) (a := a) (b := b) (f := c) (d := d) (σ := σ) (j := j) (by omega) h0 h1 j0 (by unfold hv at hn; omega)
    have := mul_nonneg hd2.le j0
    exact ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega, h.1⟩, ⟨j, by ring⟩⟩, h.2⟩
  have pot : potK E U V a b c (2 * d) (a + σ) = ∑ x ∈ S, otkl E U V c x := rfl
  rw [pot]
  have r0 : (0 : ℤ) ≤ (dyrSigma V a c d σ).card := Int.natCast_nonneg _
  by_cases hsv : ∃ j, 0 ≤ j ∧ j < n ∧ a + σ + 2 * d * j ∈ E
  · -- первый свободный столбец хвоста имеет номер u
    obtain ⟨j, j0, j1, j2⟩ := hsv
    obtain ⟨u, hu, hmin⟩ := exists_min_image ((Ico 0 n).filter fun j => a + σ + 2 * d * j ∈ E) id ⟨j, mem_filter.2 ⟨mem_Ico.2 ⟨j0, j1⟩, j2⟩⟩
    obtain ⟨u1, u2⟩ := mem_filter.1 hu
    have u1 := mem_Ico.1 u1
    have s := card_filter_add_card_filter_not (s := Icc 1 (n - 1 - 2 * u)) fun p => c - a + 2 * d * p - σ ∈ V
    rw [Int.card_Icc] at s
    have s1 : ((Icc 1 (n - 1 - 2 * u)).filter fun p => c - a + 2 * d * p - σ ∈ V).card ≤ (dyrSigma V a c d σ).card :=
      card_le_card fun p hp => by
        obtain ⟨p1, p2⟩ := mem_filter.1 hp
        have p1 := mem_Icc.1 p1
        exact mem_filter.2 ⟨mem_Icc.2 (by omega), p2⟩
    have e := dve_edinitsy hN (S := S) (X := (Ico 0 u).image fun j => a + σ + 2 * d * j)
      (Y := ((Icc 1 (n - 1 - 2 * u)).filter fun p => ¬ c - a + 2 * d * p - σ ∈ V).image fun p => a + σ + 2 * d * (2 * u + p)) hc
      (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        have hj := mem_Ico.1 hj
        exact (zn j hj.1 (by omega)).1) (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        have hp := mem_Icc.1 (mem_filter.1 hp).1
        exact (zn _ (by omega) (by omega)).1) (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        have hj := mem_Ico.1 hj
        refine ⟨fun hE => ?_, (zn j hj.1 (by omega)).2⟩
        have := hmin j (mem_filter.2 ⟨mem_Ico.2 (by omega), hE⟩)
        simp only [id] at this; omega) fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        obtain ⟨p1, p2⟩ := mem_filter.1 hp
        have p1 := mem_Icc.1 p1
        refine ⟨?_, (zn _ (by omega) (by omega)).2⟩
        rcases hN _ u2 _ (R.lin (2 * (u + p)) (by omega) (by omega)) with h | h
        · rwa [show a + σ + 2 * d * (2 * u + p) + c = a + σ + 2 * d * u + (c + 2 * (u + p) * d) by ring]
        · exact absurd (by rwa [show c + 2 * (u + p) * d - (a + σ + 2 * d * u) = c - a + 2 * d * p - σ by ring] at h) p2
    rw [card_image_of_injective _ inj, card_image_of_injective _ fun i j h => by have := inj h; omega, Int.card_Ico] at e
    omega
  · push Not at hsv
    have e := dve_edinitsy hN (S := S) (X := (Ico 0 n).image fun j => a + σ + 2 * d * j) (Y := ∅) hc
      (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        have hj := mem_Ico.1 hj
        exact (zn j hj.1 hj.2).1) (empty_subset _) (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        have hj := mem_Ico.1 hj
        exact ⟨hsv j hj.1 hj.2, (zn j hj.1 hj.2).2⟩) fun x hx => absurd hx (notMem_empty x)
    rw [card_image_of_injective _ inj, Int.card_Ico, card_empty] at e
    push_cast at e
    omega

/-- Потери строки по разным классам вместе не больше всех потерь строки. -/
private lemma potK_summa {E F U V : Finset ℤ} (hN : Nakryto E F U V) {y : ℤ} (hy : y ∈ F) (a b m r : ℤ) {S : Finset ℤ}
    (hS : S ⊆ Ico 0 m) : ∑ σ ∈ S, potK E U V a b y m (r + σ) ≤ potStr E U V a b y := by
  unfold potK potStr
  rw [← sum_biUnion fun σ hσ τ hτ hne => disjoint_left.2 fun x h1 h2 => hne (by
    have e := dvd_sub (mem_filter.1 h2).2 (mem_filter.1 h1).2
    rw [show x - (r + τ) - (x - (r + σ)) = σ - τ by ring] at e
    have := mem_Ico.1 (hS hσ)
    have := mem_Ico.1 (hS hτ)
    have := Int.eq_zero_of_abs_lt_dvd e (by rw [abs_lt]; omega)
    omega)]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 fun σ _ => filter_subset _ _) fun x _ _ => otkl_ge hN hy x

/-- Числа в конце. -/
private theorem chisla_7a {k d K₁ K₂ : ℤ} (hk : 587 ≤ k) (hd : 5 ≤ d) (hdk : 34 * d ≤ 4 * k) (h : 2 * k ≤ 77 + 6 * d + 2 * (K₁ + K₂))
    (m1 : d ≤ 13 → d * K₁ ≤ 2 * k + 2 + 10 * d) (m2 : d ≤ 13 → d * K₂ ≤ 2 * k + 2 + 10 * d) (n1 : d * K₁ ≤ 4 * k + d)
    (n2 : d * K₂ ≤ 4 * k + d) : False := by
  rcases le_or_gt d 13 with h1 | h1
  · have m1 := m1 h1
    have m2 := m2 h1
    clear n1 n2
    interval_cases d <;> omega
  · have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ d by omega)
    nlinarith [mul_nonneg (show 0 ≤ d - 14 by omega) (show 0 ≤ 2 * k - 17 * d by omega), sq_nonneg (d - 14)]

/-- **7а для строк**, d ≥ 5: строки c+jd, 0 ≤ j ≤ 34, свободны, остальные свободные строки до c+34d лежат в классе c+e. -/
theorem resh_i_klass {k : ℕ} {E F U V : Finset ℤ} {a b c t d e : ℤ} (R : Resh k E F U V a b c t d) (hd5 : 5 ≤ d)
    (he : ∀ y ∈ F, y ≤ c + 34 * d → d ∣ y - c ∨ d ∣ y - c - e) : False := by
  have hk := R.hk
  have N := R.nar.nab
  have hN := N.lin.nakryto
  have hc := N.kF.levyj
  have hab := (N.kE.mezhdu a N.kE.levyj).2
  have hd2 : (0 : ℤ) < 2 * d := by omega
  have b1 := N.lin.doskaA _ N.kE.levyj
  have b2 := N.lin.doskaA _ N.kE.pravyj
  have b3 := N.lin.doskaB _ N.kF.levyj
  have b4 := N.lin.doskaB _ N.kF.pravyj
  have ht := (N.kF.mezhdu _ (R.lin 34 (by norm_num) le_rfl)).2
  have hz := (zapas_linii N.lin (by omega)).2
  have hab' : a < b := by
    have h1 := card_le_card fun x hx => mem_Icc.2 (N.kE.mezhdu x hx)
    have h2 := N.lin.razA
    rw [Int.card_Icc] at h1; omega
  have i0 : F.filter (· < c) = ∅ := filter_eq_empty_iff.2 fun y hy => by have := N.kF.mezhdu y hy; omega
  have pot : ∀ D : Finset ℤ, DyryStolbtsa F U V a c t D → potStr E U V a b c + D.card ≤ 8 := fun D hD => by
    have h := poteri_stroki hN N.kE N.kF hab' hc (by omega) hD
      (fun y hy => absurd hy (notMem_empty y) : DyryStolbtsa F U V b c t ∅)
    have mi : 0 ≤ mimo U V a b c t := by unfold mimo; positivity
    rw [i0, card_empty] at h
    push_cast at h
    omega
  -- хвосты, которым не отвечает ни один из двух классов
  set S := (Ico 0 (2 * d)).filter fun σ => ¬ d ∣ σ ∧ ¬ d ∣ σ + e with hS
  have mS : ∀ σ ∈ S, 0 ≤ σ ∧ σ < 2 * d ∧ ¬ d ∣ σ ∧ ¬ d ∣ σ + e := fun σ hσ => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    have := mem_Ico.1 h1; exact ⟨this.1, this.2, h2⟩
  have cS : (S.card : ℤ) ≤ 2 * d - 2 := by
    have h : S ⊆ ((Ico 0 (2 * d)).erase 0).erase d := fun σ hσ => by
      obtain ⟨h1, h2, h3, _⟩ := mS σ hσ
      exact mem_erase.2 ⟨fun h => h3 (h ▸ dvd_rfl), mem_erase.2 ⟨fun h => h3 (h ▸ dvd_zero d), mem_Ico.2 ⟨h1, h2⟩⟩⟩
    have h1 := card_le_card h
    rw [card_erase_of_mem (mem_erase.2 ⟨by omega, mem_Ico.2 (by omega)⟩), card_erase_of_mem (mem_Ico.2 (by omega)), Int.card_Ico] at h1
    omega
  set D := S.biUnion fun σ => (dyrSigma V a c d σ).image fun p => c + 2 * d * p - σ with hD
  have cD : (D.card : ℤ) = ∑ σ ∈ S, ((dyrSigma V a c d σ).card : ℤ) := by
    rw [hD, card_biUnion fun σ hσ τ hτ hne => disjoint_left.2 fun y h1 h2 => hne ?_]
    · push_cast
      refine sum_congr rfl fun σ _ => ?_
      rw [card_image_of_injective _ fun p q h => mul_left_cancel₀ hd2.ne' (add_left_cancel (sub_left_injective h))]
    · obtain ⟨p, _, rfl⟩ := mem_image.1 h1
      obtain ⟨q, _, h3⟩ := mem_image.1 h2
      have h4 := mS σ hσ
      have h5 := mS τ hτ
      have h6 : 2 * d ∣ σ - τ := ⟨p - q, by linarith⟩
      have := Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; omega)
      omega
  have hDs : DyryStolbtsa F U V a c t D := fun y hy => by
    obtain ⟨σ, hσ, hy⟩ := mem_biUnion.1 hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    have h1 := mem_Icc.1 h1
    obtain ⟨h3, h4, h5, h6⟩ := mS σ hσ
    have h7 : σ ≠ 0 := fun h => h5 (h ▸ dvd_zero d)
    have h8 : 2 * d * 1 ≤ 2 * d * p := mul_le_mul_of_nonneg_left h1.1 hd2.le
    have h9 : 2 * d * p ≤ 2 * d * 17 := mul_le_mul_of_nonneg_left h1.2 hd2.le
    refine ⟨by omega, by omega, fun hF => ?_, Or.inr (by rwa [show c + 2 * d * p - σ - a = c - a + 2 * d * p - σ by ring])⟩
    have q0 : d ∣ 2 * d * p := ⟨2 * p, by ring⟩
    rcases he _ hF (by omega) with h | h
    · refine h5 ?_
      have := dvd_sub q0 h
      rwa [show 2 * d * p - (c + 2 * d * p - σ - c) = σ by ring] at this
    · refine h6 ?_
      have := dvd_sub q0 h
      rwa [show 2 * d * p - (c + 2 * d * p - σ - c - e) = σ + e by ring] at this
  have lam := pot D hDs
  have lam1 := potK_summa hN hc a b (2 * d) a (S := S) (filter_subset _ _)
  have g0 : ∀ σ ∈ S, 0 ≤ potK E U V a b c (2 * d) (a + σ) + (dyrSigma V a c d σ).card := fun σ _ =>
    add_nonneg (potK_ge hN hc _ _ _ _) (Int.natCast_nonneg _)
  have lam2 : ∑ σ ∈ S, (potK E U V a b c (2 * d) (a + σ) + ((dyrSigma V a c d σ).card : ℤ)) ≤ 8 := by
    rw [sum_add_distrib, ← cD]; omega
  have sS : ∑ σ ∈ S, hv V a b c d σ ≤ 2 * d - 2 + 16 := by
    have h : ∀ σ ∈ S, hv V a b c d σ ≤ 1 + 2 * (potK E U V a b c (2 * d) (a + σ) + ((dyrSigma V a c d σ).card : ℤ)) := fun σ hσ => by
      obtain ⟨h1, h2, _⟩ := mS σ hσ
      have h3 := korotkij_hvost R h1 h2
      have h4 := (single_le_sum g0 hσ).trans lam2
      omega
    have h1 := sum_le_sum h
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at h1
    omega
  -- остальные хвосты лежат в двух классах
  have dva : ∀ u : ℤ, ∑ σ ∈ (Ico 0 (2 * d)).filter fun σ => d ∣ σ - u, hv V a b c d σ ≤ (mestaK V a b c d (a + u)).card := fun u =>
    summa_hv (filter_subset _ _) fun σ hσ x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨(mem_sdiff.1 h1).1, ?_⟩
      have := dvd_add ((dvd_mul_left d 2).trans h2) (mem_filter.1 hσ).2
      rwa [show x - (a + σ) + (σ - u) = x - (a + u) by ring] at this
  have hv0 : ∀ σ, 0 ≤ hv V a b c d σ := fun σ => Int.natCast_nonneg _
  have s0 := sum_filter_add_sum_filter_not (Ico 0 (2 * d)) (fun σ => ¬ d ∣ σ ∧ ¬ d ∣ σ + e) (hv V a b c d)
  rw [← hS] at s0
  have s1 : ∑ σ ∈ (Ico 0 (2 * d)).filter (fun σ => ¬ (¬ d ∣ σ ∧ ¬ d ∣ σ + e)), hv V a b c d σ ≤
      ∑ σ ∈ (Ico 0 (2 * d)).filter (fun σ => d ∣ σ - 0), hv V a b c d σ + ∑ σ ∈ (Ico 0 (2 * d)).filter (fun σ => d ∣ σ - -e), hv V a b c d σ := by
    rw [← sum_union_inter]
    refine (sum_le_sum_of_subset_of_nonneg (fun σ hσ => ?_) fun σ _ _ => hv0 σ).trans (le_add_of_nonneg_right (sum_nonneg fun σ _ => hv0 σ))
    obtain ⟨h1, h2⟩ := mem_filter.1 hσ
    rw [mem_union, mem_filter, mem_filter, sub_zero, sub_neg_eq_add]
    tauto
  have d0 := dva 0
  have d1 := dva (-e)
  -- между c и c+d не больше одной свободной строки
  have hm : (F.filter (· < c + d)).card ≤ 2 := by
    have h : F.filter (· < c + d) ⊆ insert c ((F.filter (· < c + d)).filter fun y => d ∣ y - c - e) := fun y hy => by
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      have y3 := N.kF.mezhdu y y1
      rcases he y y1 (by omega) with h | h
      · have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
        exact mem_insert.2 (Or.inl (by omega))
      · exact mem_insert_of_mem (mem_filter.2 ⟨hy, h⟩)
    have h1 : ((F.filter (· < c + d)).filter fun y => d ∣ y - c - e).card ≤ 1 := card_le_one.2 fun y hy z hz => by
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      obtain ⟨z1, z2⟩ := mem_filter.1 hz
      obtain ⟨y3, y4⟩ := mem_filter.1 y1
      obtain ⟨z3, z4⟩ := mem_filter.1 z1
      have := N.kF.mezhdu y y3
      have := N.kF.mezhdu z z3
      have h2 := dvd_sub y2 z2
      rw [show y - c - e - (z - c - e) = y - z by ring] at h2
      have := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; omega)
      omega
    exact (card_le_card h).trans ((card_insert_le _ _).trans (by omega))
  have vs := vsego_hvostov R hm (by norm_num)
  push_cast at vs
  -- лемма К
  have p8 := pot ∅ fun y hy => absurd hy (notMem_empty y)
  rw [card_empty] at p8
  have K1 : ∀ r, d ≤ 13 → d * ((mestaK V a b c d r).card : ℤ) ≤ 2 * k + 2 + 10 * d := fun r h13 => by
    have h1 := lemma_K_stolbtsy (a := a) (b := b) (q := d) (r := r) hN hc
    have h2 := (razmery_klassov N.lin (by omega) (R.nar.nep d (by omega) (by nlinarith))).verhE r
    have h3 := potK_le hN hc a b d r
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right (h3.trans (show potStr E U V a b c ≤ 8 by push_cast at p8; omega)) _))
      (show 0 ≤ d by omega)
    linarith
  have K2 : ∀ r, d * ((mestaK V a b c d r).card : ℤ) ≤ 4 * k + d := fun r => lemma_K_doska V (by omega) hab (by omega)
  exact chisla_7a (k := k) (d := d) (by exact_mod_cast hk) hd5 (by omega) (by omega) (K1 (a + 0)) (K1 (a + -e)) (K2 _) (K2 _)

/-- **7а для доски.** n = 4k+1 ≥ 2349, нарушитель, любой край, d ≥ 2 любое. Линии с номерами 0, d, 2d, ..., 34d (считая от
крайней свободной) не бывают все свободны, если номера прочих свободных линий от 0 до 34d лежат в одном классе по модулю d.
English: for n = 4k+1 ≥ 2349, if 2k+1 queens dominate the board without the parity condition, then at no edge are the 35 lines
0, d, 2d, ..., 34d all empty when the other empty lines between 0 and 34d lie in a single residue class modulo d; here d ≥ 2
is arbitrary. No unproved hypotheses. -/
theorem net_reshetki_i_klassa (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (A : Finset ℤ)
    (hA : A = svobStroki k C ∨ A = svobStolbtsy k C) (σ a : ℤ) (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ A)
    (ha' : ∀ x ∈ A, 0 ≤ σ * (x - a)) (d e : ℤ) (hd : 2 ≤ d) (h : ∀ j : ℤ, 0 ≤ j → j ≤ 34 → a + σ * (j * d) ∈ A)
    (he : ∀ y : ℤ, 0 ≤ y → y ≤ 34 * d → a + σ * y ∈ A → d ∣ y ∨ d ∣ y - e) : False := by
  rcases le_or_gt d 4 with h4 | h4
  · exact net_cherez_d k C hk hC A hA σ a hσ ha ha' d hd h4 h
  obtain ⟨E, F, U, V, a', b, c, t, N, h1, _⟩ := kraj_est hk hC hA hσ ha ha'
  refine resh_i_klass (e := e) ⟨N, hk, hd, fun j h2 h3 => (h1 _).2 (h j h2 h3)⟩ h4 fun y hy h2 => ?_
  have h3 := (N.nab.kF.mezhdu y hy).1
  exact he (y - c) (by omega) (by omega) ((h1 _).1 (by rwa [add_sub_cancel]))

end Granica.Porog
