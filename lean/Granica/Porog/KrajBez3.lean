import Granica.Porog.KrajBez2

/-!
# Сплошной кусок у края невозможен (`dokazatelstva/kraj-bez-progressij.md`, раздел 4, теорема 6)

k ≥ 587, нарушитель, любой из четырёх краёв. Линии нумеруем от крайней свободной (номер 0) вглубь доски.

* `devyat_zanyatyh` (6а): среди линий 0, ..., 125 занято не меньше девяти; `storony_ne_korotkie`: обе стороны не короче 2k+17;
* `net_12_podryad` (6б): линии 0, ..., 11 не бывают все свободны;
* `net_kuska` (6в): нет 21+4i подряд свободных линий, перед которыми ровно i свободных, при i ≤ 25.

Ход: у свободной строки `f` два хвоста разностей, по одному на чётность. Потери строк `f` и `f+1` делятся между хвостами,
поэтому оба длинные (`hvosty_dlinnye`). Значит, у левого края заняты все разности подряд, и занятых столбцов там не больше
восьми. То же рассуждение для столбцов даёт разности по другую сторону от угла, а сплошной угол запрещён теоремой 3.
Таблицы худших рисунков из текста не понадобились: вместо них `baza_est`.
-/

namespace Granica.Porog

open Finset

/-- Оба хвоста длинные. Ниже свободной строки `f` ровно i свободных, строка `f+1` свободна, ρ = p годится при потерях 18+4i. -/
theorem hvosty_dlinnye {k : ℕ} {E F U V : Finset ℤ} {a b c t f p : ℤ} (N : Nar k E F U V a b c t) (hk : 31 ≤ k) (hf : f ∈ F)
    (hf1 : f + 1 ∈ F) (hft : f + 1 < t) (hp : 1 ≤ p) (hρ : CenaDo F f 1 p 1 (18 + 4 * (F.filter (· < f)).card)) (r : ℤ) :
    (k : ℤ) - 37 - 6 * (F.filter (· < f)).card - 2 * (p * (18 + 4 * (F.filter (· < f)).card)) ≤
      2 * (hvK V a b f 1 r).card := by
  have hN := N.nab.lin.nakryto
  have hz := (zapas_linii N.nab.lin (by omega)).2
  have hab : a < b := by
    have h1 := card_le_card fun x hx => mem_Icc.2 (N.nab.kE.mezhdu x hx)
    have h2 := N.nab.lin.razA
    rw [Int.card_Icc] at h1; omega
  have po := poteri_dvuh_strok hN N.nab.kE N.nab.kF hab le_rfl hf hf1 hft
    (fun y hy => absurd hy (notMem_empty y) : DyryStolbtsa F U V a (f + 1) t ∅)
    (fun y hy => absurd hy (notMem_empty y) : DyryStolbtsa F U V b (f + 1) t ∅)
  have mi : 0 ≤ mimo U V a b f t := by unfold mimo; positivity
  have sl1 : (F.filter (· < f + 1)).card ≤ (F.filter (· < f)).card + 1 := by
    refine (card_le_card (t := insert f (F.filter (· < f))) fun x hx => ?_).trans (card_insert_le _ _)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    rcases eq_or_ne x f with r | r
    · exact mem_insert.2 (Or.inl r)
    · exact mem_insert_of_mem (mem_filter.2 ⟨h1, by omega⟩)
  rw [card_empty] at po
  -- потери по классам
  have s1 := potK_dve E U V a b f r
  have s2 := potK_le hN hf1 a b 2 (r + 1)
  have g1 := potK_ge hN hf a b 2 (r + 1)
  -- всего мест много, в другом классе не больше половины, внутренних мало
  have m0 := (mest_ne_menshe hN N.nab.kE N.nab.kF hf N.nab.lin.razA N.nab.lin.razB N.nab.lin.razS N.nab.lin.razD).1
  have m1 : (mestaRaz V a b f).card = (mestaK V a b f 2 r).card + (mestaK V a b f 2 (r + 1)).card := by
    unfold mestaK
    rw [← card_filter_add_card_filter_not (s := mestaRaz V a b f) fun x => (2 : ℤ) ∣ x - r]
    congr 2
    ext x; simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  have m2 := lemma_K_polovina N.nab hf le_rfl (N.nep 2 le_rfl (by omega)) (a := a) (b := b) (r + 1)
  have m3 := mesta_hv_vn V a b f 1 r
  have m4 := kuski_klass (a := a) (b := b) (r := r) hN le_rfl hf hf1 (by norm_num) (by omega) le_rfl
    (hρ.mono (by rw [mul_one]; push_cast at po; omega))
  rw [mul_one] at m3 m4
  norm_num at m2 m4
  have m5 : p * (potK E U V a b f 2 r + potK E U V a b (f + 1) 2 (r + 1)) + potK E U V a b f 2 (r + 1) ≤
      p * (18 + 4 * (F.filter (· < f)).card) := by
    have h1 : potK E U V a b f 2 (r + 1) * 1 ≤ potK E U V a b f 2 (r + 1) * p := mul_le_mul_of_nonneg_left hp g1
    have h2 : p * (potK E U V a b f 2 r + potK E U V a b (f + 1) 2 (r + 1) + potK E U V a b f 2 (r + 1)) ≤
        p * (18 + 4 * (F.filter (· < f)).card) := mul_le_mul_of_nonneg_left (by push_cast at po; omega) (by omega)
    linarith
  omega

/-- Если оба хвоста не короче n, заняты все разности с места `a` подряд: f-a, f-a-1, ..., f-a-(2n-1). -/
private lemma podryad {V : Finset ℤ} {a b f n : ℤ} (h : ∀ r, n ≤ 2 * (hvK V a b f 1 r).card) {δ : ℤ} (h0 : 0 ≤ δ) (h1 : δ + 1 ≤ n) :
    f - a - δ ∈ V := by
  have h2 := h (a + δ % 2)
  have h3 := (hv_zan (V := V) (a := a) (b := b) (f := f) (d := 1) (σ := δ % 2) (j := δ / 2) le_rfl (by omega) (by omega) (by omega)
    (by omega)).2
  rwa [show f - (a + δ % 2 + 2 * 1 * (δ / 2)) = f - a - δ by omega] at h3

/-- Крайняя строка платит не больше восьми. -/
private lemma pot_c {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nar k E F U V a b c t) (hk : 31 ≤ k) :
    a < b ∧ c < t ∧ 2 * (k : ℤ) ≤ b - a + 1 ∧ 2 * (k : ℤ) ≤ t - c + 1 ∧ potStr E U V a b c ≤ 8 ∧ potStolb F U V c t a ≤ 8 := by
  have hz := (zapas_linii N.nab.lin (by omega)).2
  have w1 := card_le_card fun x hx => mem_Icc.2 (N.nab.kE.mezhdu x hx)
  have w2 := card_le_card fun x hx => mem_Icc.2 (N.nab.kF.mezhdu x hx)
  have r1 := N.nab.lin.razA
  have r2 := N.nab.lin.razB
  rw [Int.card_Icc] at w1 w2
  have h1 := potStr_niz lemma_poteri_kraya N.nab.lin.nakryto N.nab.kE N.nab.kF (by omega) (by omega)
  have h2 := (lemma_poteri_kraya E F U V a b c t N.nab.lin.nakryto N.nab.kE N.nab.kF (by omega) (by omega)).2
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## 6а -/

/-- Среди строк 0, ..., 125 занято не больше восьми: тогда заняты все разности с отступами от -125 до 0. -/
private theorem raznosti_vniz {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nar k E F U V a b c t) (hk : 587 ≤ k)
    (h : dyrOt F c 125 ≤ 8) {j : ℤ} (hj : -125 ≤ j) (hj0 : j ≤ 0) : c - a + j ∈ V := by
  obtain ⟨_, _, _, w2, _, _⟩ := pot_c N (by omega)
  obtain ⟨j₀, j0, j1, hx, htr⟩ := baza_est (A := F) (a := c) (M := 125) 8 0 h (by norm_num)
  have n0 := hx 2 (by norm_num) (by omega)
  have sv : ∀ x, 0 ≤ x → x ≤ 2 → c + (j₀ + x) ∈ F := fun x x0 x1 => by
    by_contra hc
    have : 0 < ((Icc j₀ (j₀ + 2)).filter fun j => c + j ∉ F).card := card_pos.2 ⟨j₀ + x, mem_filter.2 ⟨mem_Icc.2 (by omega), hc⟩⟩
    omega
  have f0 := sv 0 le_rfl (by norm_num)
  have f1 := sv 1 (by norm_num) (by norm_num)
  have f2 := sv 2 (by norm_num) le_rfl
  -- дыры до и после, свободные до
  set H₀ := (Ico 0 j₀).filter fun j => c + j ∉ F with hH₀
  set H₁ := (Icc j₀ 125).filter fun j => c + j ∉ F with hH₁
  have v1 : H₀.card + H₁.card ≤ 8 := by
    refine le_trans ?_ h
    rw [← card_union_of_disjoint (disjoint_left.2 fun j p q => by
      have := mem_Ico.1 (mem_filter.1 p).1; have := mem_Icc.1 (mem_filter.1 q).1; omega)]
    refine card_le_card (union_subset (fun j hj => ?_) fun j hj => ?_) <;> obtain ⟨h1, h2⟩ := mem_filter.1 hj
    · have := mem_Ico.1 h1; exact mem_filter.2 ⟨mem_Icc.2 (by omega), h2⟩
    · have := mem_Icc.1 h1; exact mem_filter.2 ⟨mem_Icc.2 (by omega), h2⟩
  have v2 := card_filter_add_card_filter_not (s := Ico 0 j₀) fun j => c + j ∈ F
  rw [Int.card_Ico, ← hH₀] at v2
  have v3 : (F.filter (· < c + j₀)).card ≤ ((Ico 0 j₀).filter fun j => c + j ∈ F).card := by
    refine card_le_card_of_injOn (fun y => y - c) (fun y hy => ?_) fun _ _ _ _ h => sub_left_injective h
    obtain ⟨y1, y2⟩ := mem_filter.1 (mem_coe.1 hy)
    have := N.nab.kF.mezhdu y y1
    exact mem_coe.2 (mem_filter.2 ⟨mem_Ico.2 (by dsimp only; omega), by rwa [add_sub_cancel]⟩)
  rw [show c + (j₀ + 0) = c + j₀ by ring] at f0
  rw [show c + (j₀ + 1) = c + j₀ + 1 by ring] at f1
  have itog : ∀ r, j₀ + 126 ≤ 2 * ((hvK V a b (c + j₀) 1 r).card : ℤ) := fun r => by
    rcases Nat.eq_zero_or_pos H₁.card with h1 | h1
    · -- дыр дальше нет: ρ = 1
      have hρ : CenaDo F (c + j₀) 1 (1 + (0 : ℕ)) 1 (18 + 4 * (F.filter (· < c + j₀)).card) :=
        cena_iz_dyr (M := 125 - j₀) (by rwa [show c + j₀ + 2 * 1 = c + (j₀ + 2) by ring]) (by
          refine le_trans (card_le_card_of_injOn (fun j => j₀ + j) (fun j hj => ?_) fun _ _ _ _ h => add_right_injective j₀ h) h1.le
          obtain ⟨j1, j2⟩ := mem_filter.1 (mem_coe.1 hj)
          have j1 := mem_Icc.1 j1
          exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), by rwa [show c + (j₀ + j) = c + j₀ + j * 1 by ring]⟩)) (by
          push_cast; omega)
      have := hvosty_dlinnye N (by omega) f0 f1 (by omega) (by norm_num) hρ r
      push_cast at this
      omega
    · have hρ : CenaDo F (c + j₀) 1 2 1 (18 + 4 * (F.filter (· < c + j₀)).card) := cena_dva hx (by rw [← hH₁]; omega)
      have := hvosty_dlinnye N (by omega) f0 f1 (by omega) (by norm_num) hρ r
      omega
  have := podryad itog (δ := j₀ - j) (by omega) (by omega)
  rwa [show c + j₀ - a - (j₀ - j) = c - a + j by ring] at this

/-- Если эти разности заняты, то каждый занятый столбец с отступом до 125 платит строке `c`, и их не больше восьми. -/
private theorem dyr_ne_bolshe_8 {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nar k E F U V a b c t) (hk : 587 ≤ k)
    (h : ∀ j, -125 ≤ j → j ≤ 0 → c - a + j ∈ V) : dyrOt E a 125 ≤ 8 := by
  obtain ⟨_, _, w1, _, p1, _⟩ := pot_c N (by omega)
  have h1 := mesta_potK (a := a) (b := b) (m := 1) (r := 0) (X := ((Icc (0 : ℤ) 125).filter fun j => a + j ∉ E).image fun j => a + j)
    N.nab.lin.nakryto N.nab.kF.levyj (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      have := mem_Icc.1 (mem_filter.1 hj).1
      exact ⟨by omega, by omega, one_dvd _⟩) fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      have h1 := mem_Icc.1 h1
      exact ⟨h2, Or.inr (by rw [show c - (a + j) = c - a + -j by ring]; exact h _ (by omega) (by omega))⟩
  have h2 := potK_le N.nab.lin.nakryto N.nab.kF.levyj a b 1 0
  rw [card_image_of_injective _ (add_right_injective a)] at h1
  unfold dyrOt
  omega

/-- **6а.** Среди строк с отступами 0, ..., 125 занято не меньше девяти. -/
theorem malo_dyr_net {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nar k E F U V a b c t) (hk : 587 ≤ k)
    (h : dyrOt F c 125 ≤ 8) : False := by
  have h1 := fun j => raznosti_vniz N hk h (j := j)
  have h2 := fun j => raznosti_vniz N.obmen hk (dyr_ne_bolshe_8 N hk fun j => h1 j) (j := j)
  refine N.net (Or.inl fun j hj => ?_)
  have hj := abs_le.1 hj
  rcases le_total j 0 with r | r
  · exact h1 j hj.1 r
  · have := otr_mem.1 (h2 (-j) (by omega) (by omega))
    rwa [show -(a - c + -j) = c - a + j by ring] at this

/-- **Половина угла.** У нарушителя ни у какого угла не бывают заняты все разности с отступами от -125 до 0. -/
theorem polovina_ugla {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nar k E F U V a b c t) (hk : 587 ≤ k)
    (h : ∀ j, -125 ≤ j → j ≤ 0 → c - a + j ∈ V) : False := malo_dyr_net N.obmen hk (dyr_ne_bolshe_8 N hk h)

/-- **Высота.** Между крайними свободными строками не меньше 2k+17. -/
theorem vysota {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nar k E F U V a b c t) (hk : 587 ≤ k) : 2 * (k : ℤ) + 17 ≤ t - c := by
  by_contra hc
  obtain ⟨_, _, _, w2, _, _⟩ := pot_c N (by omega)
  have h1 : 9 ≤ dyrOt F c 125 := by by_contra h; exact malo_dyr_net N hk (by omega)
  have h2 : 9 ≤ dyrOt (otr F) (-t) 125 := by by_contra h; exact malo_dyr_net N.otr_y hk (by omega)
  unfold dyrOt at h1 h2
  rw [← card_image_of_injective _ (add_right_injective c)] at h1
  rw [← card_image_of_injective _ (sub_right_injective (b := t))] at h2
  have h3 : ((((Icc (0 : ℤ) 125).filter fun j => c + j ∉ F).image fun j => c + j) ∪
      (((Icc (0 : ℤ) 125).filter fun j => -t + j ∉ otr F).image fun j => t - j)).card ≤ (Icc c t \ F).card := by
    refine card_le_card (union_subset (fun y hy => ?_) fun y hy => ?_) <;> obtain ⟨j, hj, rfl⟩ := mem_image.1 hy <;>
      obtain ⟨j1, j2⟩ := mem_filter.1 hj <;> have j1 := mem_Icc.1 j1
    · exact mem_sdiff.2 ⟨mem_Icc.2 (by omega), j2⟩
    · refine mem_sdiff.2 ⟨mem_Icc.2 (by omega), fun h => j2 (otr_mem.2 ?_)⟩
      rwa [show -(-t + j) = t - j by ring]
  rw [card_union_of_disjoint (disjoint_left.2 fun y p q => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 p
    obtain ⟨j, hj, e⟩ := mem_image.1 q
    have := mem_Icc.1 (mem_filter.1 hi).1
    have := mem_Icc.1 (mem_filter.1 hj).1
    omega), card_sdiff_of_subset fun y hy => mem_Icc.2 (N.nab.kF.mezhdu y hy), Int.card_Icc] at h3
  have := N.nab.lin.razB
  omega

/-! ## 6б -/

/-- **6б.** Строки c, ..., c+11 не бывают все свободны. -/
theorem dvenadtsat_net {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nar k E F U V a b c t) (hk : 587 ≤ k)
    (h : ∀ j, 0 ≤ j → j ≤ 11 → c + j ∈ F) : False := by
  obtain ⟨hab, hct, w1, w2, p1, _⟩ := pot_c N (by omega)
  have hN := N.nab.lin.nakryto
  have hz := (zapas_linii N.nab.lin (by omega)).2
  have hc := N.nab.kF.levyj
  have hc1 := h 1 (by norm_num) (by norm_num)
  have i0 : F.filter (· < c) = ∅ := filter_eq_empty_iff.2 fun y hy => by have := N.nab.kF.mezhdu y hy; omega
  have i1 : (F.filter (· < c + 1)).card ≤ 1 := (card_le_card (t := {c}) fun y hy => by
    obtain ⟨y1, y2⟩ := mem_filter.1 hy
    have := N.nab.kF.mezhdu y y1
    rw [mem_singleton]; omega).trans (card_singleton _).le
  have po := poteri_dvuh_strok hN N.nab.kE N.nab.kF hab le_rfl hc hc1 (by omega)
    (fun y hy => absurd hy (notMem_empty y) : DyryStolbtsa F U V a (c + 1) t ∅)
    (fun y hy => absurd hy (notMem_empty y) : DyryStolbtsa F U V b (c + 1) t ∅)
  have mi : 0 ≤ mimo U V a b c t := by unfold mimo; positivity
  rw [i0, card_empty] at po
  push_cast at po
  -- цена: N мест стоят N, пока N ≤ 9
  have hρ : CenaDo F c 1 1 1 9 := by
    have := cena_iz_dyr (F := F) (f := c) (d := 1) (ℓ := 9) (M := 11) (h := 0) (h (2 * 1) (by norm_num) (by norm_num)) (by
      rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro j hj hj'
      have := mem_Icc.1 hj
      exact hj' (h (j * 1) (by omega) (by omega))) (by norm_num)
    simpa using this
  have m0 := (mest_ne_menshe hN N.nab.kE N.nab.kF hc N.nab.lin.razA N.nab.lin.razB N.nab.lin.razS N.nab.lin.razD).1
  rw [i0, card_empty] at m0
  -- если класс r вместе с соседним на строке c+1 платит не больше 9, его хвост длинный
  have dl : ∀ r, potK E U V a b c 2 r + potK E U V a b (c + 1) 2 (r + 1) ≤ 9 → 516 ≤ 2 * (hvK V a b c 1 r).card := fun r hr => by
    have m1 : (mestaRaz V a b c).card = (mestaK V a b c 2 r).card + (mestaK V a b c 2 (r + 1)).card := by
      unfold mestaK
      rw [← card_filter_add_card_filter_not (s := mestaRaz V a b c) fun x => (2 : ℤ) ∣ x - r]
      congr 2
      ext x; simp only [mem_filter]
      exact and_congr_right fun _ => by omega
    have m2 := lemma_K_polovina N.nab hc le_rfl (N.nep 2 le_rfl (by omega)) (a := a) (b := b) (r + 1)
    have m3 := mesta_hv_vn V a b c 1 r
    have m4 := kuski_klass (a := a) (b := b) (r := r) (ℓ := 9) hN le_rfl hc hc1 (by norm_num) (by norm_num) (by rw [mul_one]; exact hr) hρ
    have m5 := potK_le hN hc a b 2 (r + 1)
    rw [i0, card_empty] at m2
    rw [mul_one] at m3
    norm_num at m2 m4
    omega
  have s1 := potK_dve E U V a b c a
  have s2 := potK_dve E U V a b (c + 1) a
  have e2 : potK E U V a b (c + 1) 2 (a + 1 + 1) = potK E U V a b (c + 1) 2 a := by
    unfold potK
    refine sum_congr ?_ fun _ _ => rfl
    ext x; simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  -- класс, у которого не больше 8, закрывает все занятые столбцы у края
  have zakr : ∀ σ, 0 ≤ σ → σ ≤ 1 → potK E U V a b c 2 (a + σ) + potK E U V a b (c + 1) 2 (a + σ + 1) ≤ 8 → False := fun σ h0 h1 h8 => by
    have hv := dl (a + σ) (by omega)
    have zn : ∀ ξ, 0 ≤ ξ → ξ ≤ 125 → (ξ - σ) % 2 = 0 → c - (a + ξ) ∈ V := fun ξ x0 x1 x2 => by
      have := (hv_zan (V := V) (a := a) (b := b) (f := c) (d := 1) (σ := σ) (j := (ξ - σ) / 2) le_rfl h0 (by omega) (by omega) (by omega)).2
      rwa [show a + σ + 2 * 1 * ((ξ - σ) / 2) = a + ξ by omega] at this
    refine malo_dyr_net N.obmen hk ?_
    set H := (Icc (0 : ℤ) 125).filter fun j => a + j ∉ E with hH
    have nol : ∀ j ∈ H, 1 ≤ j ∧ j ≤ 125 ∧ a + j ∉ E := fun j hj => by
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      have j1 := mem_Icc.1 j1
      have : j ≠ 0 := fun h => j2 (by rw [h, add_zero]; exact N.nab.kE.levyj)
      exact ⟨by omega, j1.2, j2⟩
    have t0 := card_filter_add_card_filter_not (s := H) fun j => (j - σ) % 2 = 0
    have t1 := mesta_potK (a := a) (b := b) (m := 2) (r := a + σ) (X := (H.filter fun j => (j - σ) % 2 = 0).image fun j => a + j)
      hN hc (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        obtain ⟨j1, j2⟩ := mem_filter.1 hj
        have := nol j j1
        exact ⟨by omega, by omega, by omega⟩) fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        obtain ⟨j1, j2⟩ := mem_filter.1 hj
        obtain ⟨j3, j4, j5⟩ := nol j j1
        exact ⟨j5, Or.inr (zn j (by omega) j4 j2)⟩
    have t2 := mesta_potK (a := a) (b := b) (m := 2) (r := a + σ + 1) (X := (H.filter fun j => ¬ (j - σ) % 2 = 0).image fun j => a + j)
      hN hc1 (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        obtain ⟨j1, j2⟩ := mem_filter.1 hj
        have := nol j j1
        exact ⟨by omega, by omega, by omega⟩) fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        obtain ⟨j1, j2⟩ := mem_filter.1 hj
        obtain ⟨j3, j4, j5⟩ := nol j j1
        refine ⟨j5, Or.inr ?_⟩
        have := zn (j - 1) (by omega) (by omega) (by omega)
        rwa [show c - (a + (j - 1)) = c + 1 - (a + j) by ring] at this
    rw [card_image_of_injective _ (add_right_injective a)] at t1 t2
    change H.card ≤ 8
    omega
  by_cases u0 : potK E U V a b c 2 a + potK E U V a b (c + 1) 2 (a + 1) ≤ 8
  · exact zakr 0 le_rfl (by norm_num) (by rwa [add_zero])
  by_cases u1 : potK E U V a b c 2 (a + 1) + potK E U V a b (c + 1) 2 (a + 1 + 1) ≤ 8
  · exact zakr 1 (by norm_num) le_rfl u1
  -- оба класса платят по 9: оба хвоста длинные
  have l0 := dl a (by omega)
  have l1 := dl (a + 1) (by omega)
  refine polovina_ugla N hk fun j hj hj0 => ?_
  have h2 : (516 : ℤ) ≤ 2 * (hvK V a b c 1 (a + (-j) % 2)).card := by
    rcases Int.emod_two_eq_zero_or_one (-j) with e | e <;> rw [e]
    · rw [add_zero]; exact_mod_cast l0
    · exact_mod_cast l1
  have h3 := (hv_zan (V := V) (a := a) (b := b) (f := c) (d := 1) (σ := (-j) % 2) (j := (-j) / 2) le_rfl (by omega) (by omega) (by omega)
    (by omega)).2
  rwa [show c - (a + (-j) % 2 + 2 * 1 * ((-j) / 2)) = c - a + j by omega] at h3

/-! ## 6в -/

/-- **6в.** Нет 21+4i подряд свободных строк f, ..., f+20+4i, ниже которых ровно i свободных, если i ≤ 25. -/
theorem kuska_net {k : ℕ} {E F U V : Finset ℤ} {a b c t f : ℤ} (N : Nar k E F U V a b c t) (hk : 587 ≤ k)
    (hi : (F.filter (· < f)).card ≤ 25) (h : ∀ j, 0 ≤ j → j ≤ 20 + 4 * ((F.filter (· < f)).card : ℤ) → f + j ∈ F) : False := by
  obtain ⟨hab, hct, w1, w2, _, p2⟩ := pot_c N (by omega)
  have hN := N.nab.lin.nakryto
  have hf : f ∈ F := by simpa using h 0 le_rfl (by omega)
  have hft := (N.nab.kF.mezhdu _ (h (20 + 4 * (F.filter (· < f)).card) (by omega) le_rfl)).2
  have hfc := (N.nab.kF.mezhdu f hf).1
  have hρ : CenaDo F f 1 1 1 (18 + 4 * (F.filter (· < f)).card) := by
    have := cena_iz_dyr (F := F) (f := f) (d := 1) (ℓ := 18 + 4 * (F.filter (· < f)).card) (M := 20 + 4 * (F.filter (· < f)).card) (h := 0)
      (h (2 * 1) (by norm_num) (by omega)) (by
        rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro j hj hj'
        have := mem_Icc.1 hj
        exact hj' (h (j * 1) (by omega) (by omega))) (by push_cast; omega)
    simpa using this
  have hv := hvosty_dlinnye N (by omega) hf (h 1 (by norm_num) (by omega)) (by omega) le_rfl hρ
  have pod := fun δ => podryad (δ := δ) hv
  -- строки между c и f: разность на столбце a занята, поэтому занятых не больше восьми
  have y8 : f - c ≤ (F.filter (· < f)).card + 8 := by
    by_contra hc
    set y := min (f - c) ((F.filter (· < f)).card + 9) with hy
    have s := card_filter_add_card_filter_not (s := Icc (f - y) (f - 1)) fun z => z ∈ F
    rw [Int.card_Icc] at s
    have s1 : ((Icc (f - y) (f - 1)).filter fun z => z ∈ F).card ≤ (F.filter (· < f)).card := card_le_card fun z hz => by
      obtain ⟨z1, z2⟩ := mem_filter.1 hz
      have := mem_Icc.1 z1
      exact mem_filter.2 ⟨z2, by omega⟩
    have s2 : (((Icc (f - y) (f - 1)).filter fun z => z ∉ F).card : ℤ) ≤ potStolb F U V c t a := by
      rw [← potStr_obmen]
      refine le_trans (mesta_potK (m := 1) (r := 0) (nakryto_obmen hN) N.nab.kE.levyj (fun z hz => ?_) fun z hz => ?_)
        (potK_le (nakryto_obmen hN) N.nab.kE.levyj c t 1 0) <;> obtain ⟨z1, z2⟩ := mem_filter.1 hz <;> have z1 := mem_Icc.1 z1
      · exact ⟨by omega, by omega, one_dvd _⟩
      · refine ⟨z2, Or.inr (otr_mem.2 ?_)⟩
        have := pod (f - z) (by omega) (by omega)
        rwa [show f - a - (f - z) = -(a - z) by ring] at this
    omega
  refine polovina_ugla N hk fun j hj hj0 => ?_
  have := pod (f - c - j) (by omega) (by omega)
  rwa [show f - a - (f - c - j) = c - a + j by ring] at this

/-! ## Доска: любой из четырёх краёв -/

/-- **Любой край становится нижним.** `A` свободные столбцы или свободные строки, `a` крайняя из них, знак σ показывает, с
какой стороны. Есть отражённый набор линий нарушителя, у которого строки это `A`, отсчитанные от `a` внутрь доски. -/
theorem kraj_est {k : ℕ} {C : Finset (ℤ × ℤ)} (hk : 587 ≤ k) (hC : Narushitel k C) {A : Finset ℤ}
    (hA : A = svobStroki k C ∨ A = svobStolbtsy k C) {σ a : ℤ} (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ A)
    (ha' : ∀ x ∈ A, 0 ≤ σ * (x - a)) :
    ∃ E F U V a' b c t, Nar k E F U V a' b c t ∧ (∀ j, c + j ∈ F ↔ a + σ * j ∈ A) ∧
      ∀ n, (F.filter (· < c + n)).card = (A.filter fun x => σ * (x - a) < n).card := by
  have hL := svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2
  have kE := kraya_est (card_pos.1 (by have := hL.razA; omega : 0 < (svobStolbtsy k C).card))
  have kF := kraya_est (card_pos.1 (by have := hL.razB; omega : 0 < (svobStroki k C).card))
  have N := nar_doski hk hC kE kF
  have obsch : ∀ {E F U V : Finset ℤ} {a₀ b c t : ℤ}, Nar k E F U V a₀ b c t → F = A → ∃ E F U V a' b c t, Nar k E F U V a' b c t ∧
      (∀ j, c + j ∈ F ↔ a + σ * j ∈ A) ∧ ∀ n, (F.filter (· < c + n)).card = (A.filter fun x => σ * (x - a) < n).card :=
    fun {E F U V a₀ b c t} N hF => by
      subst hF
      have h1 := N.nab.kF.mezhdu a ha
      rcases hσ with rfl | rfl
      · obtain rfl : a = c := by have := ha' c N.nab.kF.levyj; omega
        refine ⟨E, F, U, V, a₀, b, a, t, N, fun j => by rw [one_mul], fun n => ?_⟩
        congr 1; ext x; simp only [mem_filter]
        exact and_congr_right fun _ => by omega
      · obtain rfl : a = t := by have := ha' t N.nab.kF.pravyj; omega
        refine ⟨E, otr F, otr V, otr U, a₀, b, -a, -c, N.otr_y, fun j => ?_, fun n => ?_⟩
        · rw [otr_mem, show -(-a + j) = a + -1 * j by ring]
        · rw [← otr_card (F.filter fun x => -1 * (x - a) < n)]
          congr 1; ext x; simp only [mem_filter, otr_mem]
          exact and_congr_right fun _ => by omega
  rcases hA with h | h
  · exact obsch N h.symm
  · exact obsch N.obmen h.symm

/-- **6а для доски.** У любого края среди линий с номерами 0, ..., 125 занято не меньше девяти.
English: for n = 4k+1 ≥ 2349 and 2k+1 queens dominating the board without the parity condition, among the 126 lines starting
from the outermost empty one at any edge, at least nine are occupied. No unproved hypotheses. -/
theorem devyat_zanyatyh (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (A : Finset ℤ)
    (hA : A = svobStroki k C ∨ A = svobStolbtsy k C) (σ a : ℤ) (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ A)
    (ha' : ∀ x ∈ A, 0 ≤ σ * (x - a)) : 9 ≤ ((Icc (0 : ℤ) 125).filter fun j => a + σ * j ∉ A).card := by
  obtain ⟨E, F, U, V, a', b, c, t, N, h, _⟩ := kraj_est hk hC hA hσ ha ha'
  by_contra hc
  refine malo_dyr_net N hk ?_
  unfold dyrOt
  simp only [h]
  omega

/-- **Форма.** Расстояния между крайними свободными столбцами и между крайними свободными строками не меньше 2k+17. -/
theorem storony_ne_korotkie (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (a b c t : ℤ)
    (hA : Kraya (svobStolbtsy k C) a b) (hB : Kraya (svobStroki k C) c t) :
    2 * (k : ℤ) + 17 ≤ b - a ∧ 2 * (k : ℤ) + 17 ≤ t - c :=
  ⟨vysota (nar_doski hk hC hA hB).obmen hk, vysota (nar_doski hk hC hA hB) hk⟩

/-- **6б для доски.** Ни у какого края линии с номерами 0, ..., 11 не бывают все свободны.
English: at no edge are the twelve outermost lines, counted from the first empty one, all empty. -/
theorem net_12_podryad (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (A : Finset ℤ)
    (hA : A = svobStroki k C ∨ A = svobStolbtsy k C) (σ a : ℤ) (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ A)
    (ha' : ∀ x ∈ A, 0 ≤ σ * (x - a)) (h : ∀ j : ℤ, 0 ≤ j → j ≤ 11 → a + σ * j ∈ A) : False := by
  obtain ⟨E, F, U, V, a', b, c, t, N, h1, _⟩ := kraj_est hk hC hA hσ ha ha'
  exact dvenadtsat_net N hk fun j h2 h3 => (h1 j).2 (h j h2 h3)

/-- **6в для доски.** Ни у какого края нет 21+4i свободных линий подряд (номера y, ..., y+20+4i), перед которыми ровно i
свободных, если i ≤ 25.
English: at no edge are there 21+4i consecutive empty lines preceded by exactly i empty lines, for i ≤ 25. -/
theorem net_kuska (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (A : Finset ℤ)
    (hA : A = svobStroki k C ∨ A = svobStolbtsy k C) (σ a : ℤ) (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ A)
    (ha' : ∀ x ∈ A, 0 ≤ σ * (x - a)) (y : ℤ) (i : ℕ) (hi : i ≤ 25) (h0 : (A.filter fun x => σ * (x - a) < y).card = i)
    (h : ∀ j : ℤ, 0 ≤ j → j ≤ 20 + 4 * i → a + σ * (y + j) ∈ A) : False := by
  obtain ⟨E, F, U, V, a', b, c, t, N, h1, h2⟩ := kraj_est hk hC hA hσ ha ha'
  have e := (h2 y).trans h0
  refine kuska_net N hk (f := c + y) (by omega) fun j h3 h4 => ?_
  rw [e] at h4
  rw [add_assoc]
  exact (h1 _).2 (h j h3 h4)

end Granica.Porog

#print axioms Granica.Porog.devyat_zanyatyh
#print axioms Granica.Porog.storony_ne_korotkie
#print axioms Granica.Porog.net_12_podryad
#print axioms Granica.Porog.net_kuska
