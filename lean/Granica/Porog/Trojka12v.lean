import Granica.Porog.Trojka12b

/-!
# Усиления: 73 вместо 134 и две строки рядом

* `malo_dyr` (сильнее 6а): при s ≤ 8 среди линий 0, ..., 20+11s у любого края занято больше s (`zanyato_bolshe`);
* `net_ugla_73`: p > min((N-24)/9, (N-73)/2) для любого угла нарушителя (`poisk16-usileniya/ugol/ITOG3.md`, раздел 5);
* `lemma14`, `lemma14_summy` (рецензент, `recenzent4/ITOG2.md`): две свободные строки на расстоянии u, накрытые у крайнего
  столбца одинаково, дают свободные столбцы 0, u, 2u, ... от самого края, пока на одной из строк нет потерь;
* `para_strok`: поэтому две такие строки на расстоянии от 1 до 4 стоят потери.
-/

namespace Granica.Porog

open Finset

/-! ## Мало дыр у края -/

private lemma vysota0 {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nar k E F U V a b c t) : 2 * (k : ℤ) ≤ t - c + 1 := by
  have h1 := card_le_card fun x hx => mem_Icc.2 (N.nab.kF.mezhdu x hx)
  have h2 := N.nab.lin.razB
  have h3 := (N.nab.kF.mezhdu c N.nab.kF.levyj).2
  rw [Int.card_Icc] at h1; omega

/-- **Сильнее 6а.** При s ≤ 8 среди строк с отступами 0, ..., 20+11s занято больше s. При s = 8 это девять занятых среди 109
строк, при s = 4 пять среди 65. -/
theorem malo_dyr {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} {s : ℕ} (N : Nar k E F U V a b c t) (hk : 587 ≤ k) (hs : s ≤ 8)
    (h : dyrOt F c (20 + 11 * s) ≤ s) : False := by
  have w2 := vysota0 N
  obtain ⟨j₀, j0, j1, hx, htr⟩ := baza_est (A := F) (a := c) (M := 20 + 11 * s) s 0 h (by omega)
  have n0 := hx 2 (by norm_num) (by omega)
  have sv : ∀ x, 0 ≤ x → x ≤ 2 → c + (j₀ + x) ∈ F := fun x x0 x1 => by
    by_contra hc
    have : 0 < ((Icc j₀ (j₀ + 2)).filter fun j => c + j ∉ F).card := card_pos.2 ⟨j₀ + x, mem_filter.2 ⟨mem_Icc.2 (by omega), hc⟩⟩
    omega
  have f0 := sv 0 le_rfl (by norm_num)
  have f1 := sv 1 (by norm_num) (by norm_num)
  have f2 := sv 2 (by norm_num) le_rfl
  set H₀ := (Ico 0 j₀).filter fun j => c + j ∉ F with hH₀
  set H₁ := (Icc j₀ (20 + 11 * (s : ℤ))).filter fun j => c + j ∉ F with hH₁
  have v1 : H₀.card + H₁.card ≤ s := by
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
    · have hρ : CenaDo F (c + j₀) 1 (1 + (0 : ℕ)) 1 (18 + 4 * (F.filter (· < c + j₀)).card) :=
        cena_iz_dyr (M := 20 + 11 * s - j₀) (by rwa [show c + j₀ + 2 * 1 = c + (j₀ + 2) by ring]) (by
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
  -- оба хвоста длинные: заняты все разности подряд
  refine polovina_ugla N hk fun j hj hj0 => ?_
  have h2 := itog (a + (j₀ - j) % 2)
  have h3 := (hv_zan (V := V) (a := a) (b := b) (f := c + j₀) (d := 1) (σ := (j₀ - j) % 2) (j := (j₀ - j) / 2) le_rfl (by omega)
    (by omega) (by omega) (by omega)).2
  rwa [show c + j₀ - (a + (j₀ - j) % 2 + 2 * 1 * ((j₀ - j) / 2)) = c - a + j by omega] at h3

/-- **Сильнее 6а, для доски.** Нарушитель, k ≥ 587, любой край, s ≤ 8. Среди линий с номерами 0, ..., 20+11s (от крайней
свободной) занято больше s: среди 109 линий не меньше девяти, среди 65 не меньше пяти, среди 32 не меньше двух. -/
theorem zanyato_bolshe (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (A : Finset ℤ)
    (hA : A = svobStroki k C ∨ A = svobStolbtsy k C) (σ a : ℤ) (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ A)
    (ha' : ∀ x ∈ A, 0 ≤ σ * (x - a)) (s : ℕ) (hs : s ≤ 8) :
    s < ((Icc (0 : ℤ) (20 + 11 * s)).filter fun j => a + σ * j ∉ A).card := by
  obtain ⟨E, F, U, V, a', b, c, t, N, h, _⟩ := kraj_est hk hC hA hσ ha ha'
  by_contra hc
  refine malo_dyr N hk hs ?_
  unfold dyrOt
  simp only [h]
  omega

/-! ## 73 вместо 134 -/

/-- **Угол с потерями, 73 вместо 134.** n = 4k+1 ≥ 2349, нарушитель, любой из четырёх углов, любое m не больше расстояний
между крайними свободными столбцами и между крайними свободными строками. Среди отступов 0..m больше N свободных столбцов и
больше N свободных строк, p занятых диагоналей поперёк угла с отступами 0..2m-1. Тогда неверно, что сразу N ≥ 24 + 9p и
N ≥ 73 + 2p, то есть p > min((N-24)/9, (N-73)/2).
English: same as `net_ugla_s_poteryami` with 134 improved to 73. No unproved hypotheses. -/
theorem net_ugla_73 (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (σ τ a c m : ℤ) (N : ℕ)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (ha : a ∈ svobStolbtsy k C) (ha' : ∀ x ∈ svobStolbtsy k C, 0 ≤ σ * (x - a))
    (hc : c ∈ svobStroki k C) (hc' : ∀ y ∈ svobStroki k C, 0 ≤ τ * (y - c))
    (hW : ∃ x ∈ svobStolbtsy k C, m ≤ σ * (x - a)) (hH : ∃ y ∈ svobStroki k C, m ≤ τ * (y - c))
    (cS : N + 1 ≤ ((svobStolbtsy k C).filter fun x => σ * (x - a) ≤ m).card)
    (cT : N + 1 ≤ ((svobStroki k C).filter fun y => τ * (y - c) ≤ m).card)
    (hp : 24 + 9 * summ (poperyok k C σ τ a c) 0 (2 * m) ≤ N) (hp' : 73 + 2 * summ (poperyok k C σ τ a c) 0 (2 * m) ≤ N) :
    False := by
  obtain ⟨l, d, L, l0, lm, n1, n2, R, hJ⟩ := ugol_reshetka k C hC.1 hC.2.1 σ τ a c m N hσ hτ ha ha' hc hc' hW hH cS cT hp
  have h1 : summ (poperyok k C σ τ a c) l l ≤ summ (poperyok k C σ τ a c) 0 (2 * m) :=
    Int.ofNat_le.2 (card_le_card fun u hu => by have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, by omega⟩)
  obtain ⟨x, hx, hxm⟩ := hW
  obtain ⟨y, hy, hym⟩ := hH
  obtain rfl := shag_raven_odnomu k C hk hC σ τ a c hσ hτ ha ha' hc hc' ⟨x, hx, by omega⟩ ⟨y, hy, by omega⟩ R (by omega)
  -- дыр у обеих сторон на 65 местах вместе не больше восьми, значит, у одной не больше четырёх
  have h2 := R.schet
  have h3 : 0 ≤ summ (poperyok k C σ τ a c) 0 (yadro (otstupy σ a (svobStolbtsy k C)) (otstupy τ c (svobStroki k C))
    (poperyok k C σ τ a c) l 1 L * 1 + 1) := Int.natCast_nonneg _
  have mem : ∀ {ρ e : ℤ} {A : Finset ℤ}, ρ = 1 ∨ ρ = -1 → ∀ j, j ∈ otstupy ρ e A ↔ e + ρ * j ∈ A := fun {ρ e A} hρ j => by
    unfold otstupy; rw [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hρ with rfl | rfl
      · rwa [show e + 1 * (1 * (z - e)) = z by ring]
      · rwa [show e + -1 * (-1 * (z - e)) = z by ring]
    · intro h
      refine ⟨_, h, ?_⟩
      rcases hρ with rfl | rfl <;> ring
  have dy : ∀ {ρ e : ℤ} {A : Finset ℤ} {n : ℤ}, ρ = 1 ∨ ρ = -1 → 64 ≤ n →
      (((Icc (0 : ℤ) 64).filter fun j => e + ρ * j ∉ A).card : ℤ) ≤ dyry (otstupy ρ e A) 1 (n + 1) := fun {ρ e A n} hρ hn =>
    Int.ofNat_le.2 (card_le_card fun j hj => by
      obtain ⟨h4, h5⟩ := mem_filter.1 hj
      have := mem_Icc.1 h4
      exact mem_filter.2 ⟨mem_Ico.2 (by omega), by rwa [mul_one, mem hρ]⟩)
  have e1 := dy (e := a) (A := svobStolbtsy k C) hσ (show 64 ≤ yadro (otstupy σ a (svobStolbtsy k C)) (otstupy τ c (svobStroki k C))
    (poperyok k C σ τ a c) l 1 L by omega)
  have e2 := dy (e := c) (A := svobStroki k C) hτ (show 64 ≤ yadro (otstupy σ a (svobStolbtsy k C)) (otstupy τ c (svobStroki k C))
    (poperyok k C σ τ a c) l 1 L by omega)
  have g1 := zanyato_bolshe k C hk hC _ (Or.inr rfl) σ a hσ ha ha' 4 (by norm_num)
  have g2 := zanyato_bolshe k C hk hC _ (Or.inl rfl) τ c hτ hc hc' 4 (by norm_num)
  norm_num at g1 g2
  omega

/-- **Сумм у каждого угла много.** Если на отступах 0..m больше 105 свободных столбцов и больше 105 свободных строк, то
диагоналей поперёк угла с отступами 0..2m-1 не меньше десяти. -/
theorem desyat_summ (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (σ τ a c m : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (ha : a ∈ svobStolbtsy k C) (ha' : ∀ x ∈ svobStolbtsy k C, 0 ≤ σ * (x - a))
    (hc : c ∈ svobStroki k C) (hc' : ∀ y ∈ svobStroki k C, 0 ≤ τ * (y - c))
    (hW : ∃ x ∈ svobStolbtsy k C, m ≤ σ * (x - a)) (hH : ∃ y ∈ svobStroki k C, m ≤ τ * (y - c))
    (cS : 106 ≤ ((svobStolbtsy k C).filter fun x => σ * (x - a) ≤ m).card)
    (cT : 106 ≤ ((svobStroki k C).filter fun y => τ * (y - c) ≤ m).card) : 10 ≤ summ (poperyok k C σ τ a c) 0 (2 * m) := by
  by_contra h
  exact net_ugla_73 k C hk hC σ τ a c m 105 hσ hτ ha ha' hc hc' hW hH cS cT (by push_cast; omega) (by push_cast; omega)

/-! ## Лемма 14: две строки рядом -/

/-- Потери двух строк f < f' в столбцах x и x-(f'-f) связаны. -/
private lemma svyaz (E U V : Finset ℤ) (f f' x : ℤ) :
    (ind V (f - x) - ind U (x + f')) - (ind V (f - (x - (f' - f))) - ind U (x - (f' - f) + f')) = otkl E U V f x - otkl E U V f' x := by
  unfold otkl
  rw [show f - (x - (f' - f)) = f' - x by ring, show x - (f' - f) + f' = x + f by ring]
  ring

/-- **Лемма 14, разности.** Свободные строки f < f' обе накрыты у крайнего столбца `a` разностями, и f' не накрыта там суммой.
Пусть u = f'-f. Если на строке f' нет потерь в столбцах a+u, ..., a+Ju, то столбцы a, a+u, ..., a+Ju свободны и накрыты на
строке f разностями. Прогрессия начинается с самого края. -/
theorem lemma14 {E F U V : Finset ℤ} {a f f' : ℤ} (hN : Nakryto E F U V) (ha : a ∈ E) (hf : f ∈ F) (h1 : f - a ∈ V)
    (h2 : a + f' ∉ U) (J : ℕ) (h3 : ∀ i : ℕ, 1 ≤ i → i ≤ J → otkl E U V f' (a + i * (f' - f)) = 0) :
    ∀ i : ℕ, i ≤ J → a + i * (f' - f) ∈ E ∧ f - (a + i * (f' - f)) ∈ V ∧ a + i * (f' - f) + f' ∉ U := by
  intro i
  induction i with
  | zero => intro _; simpa using ⟨ha, h1, h2⟩
  | succ i ih =>
    intro hi
    obtain ⟨_, i2, i3⟩ := ih (by omega)
    have h4 := h3 (i + 1) (by omega) hi
    obtain ⟨x, hx⟩ : ∃ x, x = a + ((i + 1 : ℕ) : ℤ) * (f' - f) := ⟨_, rfl⟩
    have e : x - (f' - f) = a + i * (f' - f) := by rw [hx]; push_cast; ring
    rw [← hx] at h4 ⊢
    have h5 := svyaz E U V f f' x
    have h6 := otkl_ge hN hf x
    rw [e, h4, show ind V (f - (a + i * (f' - f))) = 1 from ite_eq_left i2, show ind U (a + i * (f' - f) + f') = 0 from ite_eq_right i3] at h5
    have g1 : f - x ∈ V ∧ x + f' ∉ U := by
      unfold ind at h5
      by_cases e1 : f - x ∈ V <;> by_cases e2 : x + f' ∈ U <;> simp only [e1, e2, ite_true, ite_false] at h5 <;>
        first | exact ⟨e1, e2⟩ | (exfalso; omega)
    refine ⟨?_, g1⟩
    by_contra hE
    have g2 : f' - x ∈ V := by rw [show f' - x = f - (x - (f' - f)) by ring, e]; exact i2
    unfold otkl ind at h4
    simp only [g2, g1.2, hE, ite_true, ite_false] at h4
    omega

/-- **Лемма 14, суммы.** То же, если обе строки накрыты у столбца `a` суммами, f не накрыта разностью, и потерь нет на строке f. -/
theorem lemma14_summy {E F U V : Finset ℤ} {a f f' : ℤ} (hN : Nakryto E F U V) (ha : a ∈ E) (hf' : f' ∈ F) (h1 : f - a ∉ V)
    (h2 : a + f' ∈ U) (J : ℕ) (h3 : ∀ i : ℕ, 1 ≤ i → i ≤ J → otkl E U V f (a + i * (f' - f)) = 0) :
    ∀ i : ℕ, i ≤ J → a + i * (f' - f) ∈ E ∧ f - (a + i * (f' - f)) ∉ V ∧ a + i * (f' - f) + f' ∈ U := by
  intro i
  induction i with
  | zero => intro _; simpa using ⟨ha, h1, h2⟩
  | succ i ih =>
    intro hi
    obtain ⟨_, i2, i3⟩ := ih (by omega)
    have h4 := h3 (i + 1) (by omega) hi
    obtain ⟨x, hx⟩ : ∃ x, x = a + ((i + 1 : ℕ) : ℤ) * (f' - f) := ⟨_, rfl⟩
    have e : x - (f' - f) = a + i * (f' - f) := by rw [hx]; push_cast; ring
    rw [← hx] at h4 ⊢
    have h5 := svyaz E U V f f' x
    have h6 := otkl_ge hN hf' x
    rw [e, h4, show ind V (f - (a + i * (f' - f))) = 0 from ite_eq_right i2, show ind U (a + i * (f' - f) + f') = 1 from ite_eq_left i3] at h5
    have g1 : f - x ∉ V ∧ x + f' ∈ U := by
      unfold ind at h5
      by_cases e1 : f - x ∈ V <;> by_cases e2 : x + f' ∈ U <;> simp only [e1, e2, ite_true, ite_false] at h5 <;>
        first | exact ⟨e1, e2⟩ | (exfalso; omega)
    refine ⟨?_, g1⟩
    by_contra hE
    have g2 : x + f ∈ U := by rw [show x + f = x - (f' - f) + f' by ring, e]; exact i3
    unfold otkl ind at h4
    simp only [g2, g1.1, hE, ite_true, ite_false] at h4
    omega

/-- **Две строки рядом стоят потери.** Нарушитель, свободные строки f и f+g, 1 ≤ g ≤ 4, обе накрыты у крайнего столбца
разностями, и f+g не накрыта там суммой. Тогда на строке f+g есть потеря в одном из столбцов a+g, a+2g, ..., a+34g. То же верно
для двух строк, накрытых суммами, тогда потеря на строке f. Иначе столбцы a, a+g, ..., a+34g свободны, а это запрещают 6б и 7г. -/
theorem para_strok {k : ℕ} {E F U V : Finset ℤ} {a b c t f g : ℤ} (N : Nar k E F U V a b c t) (hk : 587 ≤ k) (hg : 1 ≤ g)
    (hg4 : g ≤ 4) (hf : f ∈ F) (hf' : f + g ∈ F) :
    (f - a ∈ V → a + (f + g) ∉ U → ∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ 1 ≤ otkl E U V (f + g) (a + i * g)) ∧
    (f - a ∉ V → a + (f + g) ∈ U → ∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ 1 ≤ otkl E U V f (a + i * g)) := by
  have hN := N.nab.lin.nakryto
  have ha := N.nab.kE.levyj
  have eg : f + g - f = g := by ring
  have net : (∀ i : ℕ, i ≤ 34 → a + i * g ∈ E) → False := fun h => by
    have h' : ∀ j : ℤ, 0 ≤ j → j ≤ 34 → a + j * g ∈ E := fun j j0 j1 => by
      have := h j.toNat (by omega)
      rwa [Int.toNat_of_nonneg j0] at this
    rcases eq_or_lt_of_le hg with r | r
    · exact dvenadtsat_net N.obmen hk fun j j0 j1 => by
        have := h' j j0 (by omega); rwa [← r, mul_one] at this
    · exact resh_234 ⟨N.obmen, hk, by omega, h'⟩ hg4
  constructor
  · intro h1 h2
    by_contra hc
    push Not at hc
    refine net fun i hi => ?_
    have := (lemma14 hN ha hf h1 h2 34 (fun j j1 j2 => by
      rw [eg]; have := hc j j1 j2; have := otkl_ge hN hf' (a + j * g); omega) i hi).1
    rwa [eg] at this
  · intro h1 h2
    by_contra hc
    push Not at hc
    refine net fun i hi => ?_
    have := (lemma14_summy hN ha hf' h1 h2 34 (fun j j1 j2 => by
      rw [eg]; have := hc j j1 j2; have := otkl_ge hN hf (a + j * g); omega) i hi).1
    rwa [eg] at this

end Granica.Porog
