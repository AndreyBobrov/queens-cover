import Granica.Porog.UgolSploshnoj1
import Granica.Porog.Kvadrat

/-!
# Сплошной угол невозможен, часть 2: соседний угол (`dokazatelstva/ugol-poteri.md`, раздел 7, шаги 1-4)

`sosed_verh`: если угол (a, c) сплошной с размахом M и дыр у него немного, то угол (a, t) сплошной с размахом 70.
`sosed_vpravo`: то же для угла (b, c), обмен осей.

Таблицы из текста не нужны: лишних разностей не больше (1+h₁)(18+4i₀-2h₁)+1, где i₀ ≤ 2h₀-q, и этого хватает при k ≥ 587
(`chisla_sosed`), потому что в `konec_ryada` входят только нижние лишние.
-/

namespace Granica.Porog

open Finset

/-! ## Потери, на которые хватает мест -/

/-- Занятые столбцы, на которых строка `y` накрыта, это потери строки. -/
private lemma mesta_stroki {E F U V X : Finset ℤ} (hN : Nakryto E F U V) {a b y : ℤ} (hy : y ∈ F) (hX : X ⊆ Icc a b)
    (h : ∀ x ∈ X, x ∉ E ∧ (x + y ∈ U ∨ y - x ∈ V)) : (X.card : ℤ) ≤ potStr E U V a b y := by
  unfold potStr
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine (sum_le_sum fun x hx => ?_).trans
    (sum_le_sum_of_subset_of_nonneg hX fun x _ _ => by rw [← poterya_stroka hy]; exact poterya_neotr hN _)
  obtain ⟨h1, h2⟩ := h x hx
  unfold otkl ind
  rcases h2 with h2 | h2 <;> simp only [h1, h2, ite_true, ite_false] <;> split_ifs <;> simp

/-- Занятые строки, на которых столбец `x` накрыт, это потери столбца. -/
private lemma mesta_stolbtsa {E F U V Y : Finset ℤ} (hN : Nakryto E F U V) {c t x : ℤ} (hx : x ∈ E) (hY : Y ⊆ Icc c t)
    (h : ∀ y ∈ Y, y ∉ F ∧ (x + y ∈ U ∨ y - x ∈ V)) : (Y.card : ℤ) ≤ potStolb F U V c t x := by
  rw [← potStr_obmen]
  exact mesta_stroki (nakryto_obmen hN) hx hY fun y hy => ⟨(h y hy).1, by
    rw [otr_mem, neg_sub, add_comm]; exact (h y hy).2⟩

private lemma sdvig_card (A : Finset ℤ) (a : ℤ) : (A.image fun j => a + j).card = A.card :=
  card_image_of_injective _ (add_right_injective a)

private lemma shirina {A : Finset ℤ} {a b k : ℤ} (h : Kraya A a b) (hk : 2 * k ≤ A.card) : 2 * k ≤ b - a + 1 := by
  have h1 := card_le_card fun x hx => mem_Icc.2 (h.mezhdu x hx)
  have h2 := (h.mezhdu a h.levyj).2
  rw [Int.card_Icc] at h1; omega

/-! ## Шаг 1: лишних мало -/

/-- **Столбец e = a+j₀.** Лишних верхних разностей и внутренних сумм не больше (1+h₁)(18+4i₀-2h₁)+1. -/
theorem lishnie_stolb {k : ℕ} {E F U V : Finset ℤ} {a b c t M j₀ i₀ h₀ h₁ q : ℤ} (N : Nabor k E F U V a b c t)
    (hk : 100 ≤ k) (hM : M ≤ 125) (R : Ryad V (c - a) M) (T : Trojka E a M j₀ i₀ h₀ h₁ q)
    (hs : 20 + 11 * (h₀ + h₁) ≤ M) :
    ((verhnie V (c - a)).card : ℤ) ≤ (1 + h₁) * (18 + 4 * i₀ - 2 * h₁) + 1 ∧
    ((vnutrStolbSum U c t (a + j₀) 1).card : ℤ) ≤ (1 + h₁) * (18 + 4 * i₀ - 2 * h₁) + 1 := by
  have hN := N.lin.nakryto
  have hz := (zapas_linii N.lin (by omega)).2
  have w1 := shirina N.kE (k := k) (by exact_mod_cast N.lin.razA)
  have w2 := shirina N.kF (k := k) (by exact_mod_cast N.lin.razB)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, e0, e1, e2, -, sl, sp, -⟩ := T
  set H := (Icc (j₀ + 3) M).filter fun j => a + j ∉ E with hH
  set e := a + j₀ with he
  have hDc : DyryStroki E U V c (e + 1) b (H.image fun j => a + j) := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    have h1 := mem_Icc.1 h1
    have h3 := R (-j) (abs_le.2 (by omega))
    exact ⟨by omega, by omega, h2, Or.inr (by rwa [show c - (a + j) = c - a + -j by ring])⟩
  have hDt : DyryStroki E U V t (e + 1) b ∅ := fun x hx => absurd hx (notMem_empty x)
  have p := poteri_dvuh_stolbtsov hN N.kE N.kF (by omega) le_rfl e0 e1 (by omega) hDc hDt
  rw [sdvig_card, card_empty] at p
  have sl1 : (E.filter (· < e + 1)).card ≤ (E.filter (· < e)).card + 1 := by
    refine (card_le_card (t := insert e (E.filter (· < e))) fun x hx => ?_).trans (card_insert_le _ _)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    rcases eq_or_ne x e with r | r
    · exact mem_insert.2 (Or.inl r)
    · exact mem_insert_of_mem (mem_filter.2 ⟨h1, by omega⟩)
  have mi : 0 ≤ mimo U V e b c t := by unfold mimo; positivity
  have hC : CenaDo E e 1 (1 + H.card) 1 (18 + 4 * i₀ - 2 * h₁) := by
    refine cena_iz_dyr (M := M - j₀) (by rwa [mul_one]) ?_ (by omega)
    refine card_le_card_of_injOn (fun j => j + j₀) (fun j hj => ?_) fun _ _ _ _ h => add_left_injective j₀ h
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hj)
    have h1 := mem_Icc.1 h1
    exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), by rwa [show a + (j + j₀) = e + j * 1 by rw [he]; ring]⟩)
  push_cast at p
  have k1 := kuski_stolb_raz (c := c) (t := t) hN le_rfl e0 e1 mi (by norm_num) (by omega) (by linarith) hC
  have k2 := kuski_stolb_sum (c := c) (t := t) hN le_rfl e0 e1 mi (by norm_num) (by omega) (by linarith) hC
  rw [sp, one_mul, one_mul] at k1 k2
  refine ⟨le_trans ?_ k1, by linarith⟩
  -- верхняя лишняя разность видна со столбца e или идёт мимо
  have v0 := card_filter_add_card_filter_not (s := verhnie V (c - a)) fun v => v ≤ t - e
  have v1 : ((verhnie V (c - a)).filter fun v => v ≤ t - e).card ≤ (vnutrStolbRaz V c t e 1).card :=
    card_le_card_of_injOn (fun v => v + e) (fun v hv => by
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hv)
      obtain ⟨h3, w, h4, h5, h6⟩ := mem_filter.1 h1
      have h4 := mem_Icc.1 h4
      exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), by rwa [add_sub_cancel_right], w + e,
        mem_Icc.2 (by dsimp only; omega), by dsimp only; omega, by rwa [add_sub_cancel_right]⟩)) fun _ _ _ _ h => add_left_injective e h
  have v2 : (((verhnie V (c - a)).filter fun v => ¬ v ≤ t - e).card : ℤ) ≤ mimo U V e b c t := by
    have : ((verhnie V (c - a)).filter fun v => ¬ v ≤ t - e).card ≤ (V.filter fun v => v < c - b ∨ t - e < v).card :=
      card_le_card fun v hv => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨(mem_filter.1 h1).1, Or.inr (by omega)⟩
    unfold mimo; omega
  omega

/-- **Строка f = c+j₀.** Нижних лишних разностей и внутренних разностей не больше (1+h₁)(18+4i₀-2h₁)+1. -/
theorem lishnie_str {k : ℕ} {E F U V : Finset ℤ} {a b c t M j₀ i₀ h₀ h₁ q : ℤ} (N : Nabor k E F U V a b c t)
    (hk : 100 ≤ k) (hM : M ≤ 125) (R : Ryad V (c - a) M) (T : Trojka F c M j₀ i₀ h₀ h₁ q)
    (hs : 20 + 11 * (h₀ + h₁) ≤ M) :
    ((nizhnie V (c - a)).card : ℤ) ≤ (1 + h₁) * (18 + 4 * i₀ - 2 * h₁) + 1 ∧
    ((vnutr V a b (c + j₀) 1).card : ℤ) ≤ (1 + h₁) * (18 + 4 * i₀ - 2 * h₁) + 1 := by
  have hN := N.lin.nakryto
  have hz := (zapas_linii N.lin (by omega)).2
  have w1 := shirina N.kE (k := k) (by exact_mod_cast N.lin.razA)
  have w2 := shirina N.kF (k := k) (by exact_mod_cast N.lin.razB)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, e0, e1, e2, -, sl, sp, -⟩ := T
  set H := (Icc (j₀ + 3) M).filter fun j => c + j ∉ F with hH
  set f := c + j₀ with hf
  have hDa : DyryStolbtsa F U V a (f + 1) t (H.image fun j => c + j) := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    have h1 := mem_Icc.1 h1
    have h3 := R j (abs_le.2 (by omega))
    exact ⟨by omega, by omega, h2, Or.inr (by rwa [show c + j - a = c - a + j by ring])⟩
  have hDb : DyryStolbtsa F U V b (f + 1) t ∅ := fun x hx => absurd hx (notMem_empty x)
  have p := poteri_dvuh_strok hN N.kE N.kF (by omega) le_rfl e0 e1 (by omega) hDa hDb
  rw [sdvig_card, card_empty] at p
  have sl1 : (F.filter (· < f + 1)).card ≤ (F.filter (· < f)).card + 1 := by
    refine (card_le_card (t := insert f (F.filter (· < f))) fun x hx => ?_).trans (card_insert_le _ _)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    rcases eq_or_ne x f with r | r
    · exact mem_insert.2 (Or.inl r)
    · exact mem_insert_of_mem (mem_filter.2 ⟨h1, by omega⟩)
  have mi : 0 ≤ mimo U V a b f t := by unfold mimo; positivity
  have hC : CenaDo F f 1 (1 + H.card) 1 (18 + 4 * i₀ - 2 * h₁) := by
    refine cena_iz_dyr (M := M - j₀) (by rwa [mul_one]) ?_ (by omega)
    refine card_le_card_of_injOn (fun j => j + j₀) (fun j hj => ?_) fun _ _ _ _ h => add_left_injective j₀ h
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hj)
    have h1 := mem_Icc.1 h1
    exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), by rwa [show c + (j + j₀) = f + j * 1 by rw [hf]; ring]⟩)
  push_cast at p
  have k1 := kuski (a := a) (b := b) hN le_rfl e0 e1 mi (by norm_num) (by omega) (by linarith) hC
  rw [sp, one_mul, one_mul] at k1
  refine ⟨le_trans ?_ k1, by linarith⟩
  have v0 := card_filter_add_card_filter_not (s := nizhnie V (c - a)) fun v => f - b ≤ v
  have v1 : ((nizhnie V (c - a)).filter fun v => f - b ≤ v).card ≤ (vnutr V a b f 1).card :=
    card_le_card_of_injOn (fun v => f - v) (fun v hv => by
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hv)
      obtain ⟨h3, w, h4, h5, h6⟩ := mem_filter.1 h1
      have h4 := mem_Icc.1 h4
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), by rwa [sub_sub_cancel]⟩, f - w,
        mem_Icc.2 (by dsimp only; omega), by dsimp only; omega, by rwa [sub_sub_cancel]⟩)) fun _ _ _ _ h => sub_right_injective h
  have v2 : (((nizhnie V (c - a)).filter fun v => ¬ f - b ≤ v).card : ℤ) ≤ mimo U V a b f t := by
    have : ((nizhnie V (c - a)).filter fun v => ¬ f - b ≤ v).card ≤ (V.filter fun v => v < f - b ∨ t - a < v).card :=
      card_le_card fun v hv => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨(mem_filter.1 h1).1, Or.inl (by omega)⟩
    unfold mimo; omega
  omega

/-! ## Шаг 3: соседние края почти сплошные -/

/-- Хвост через 2 глубины D, сдвинутый на j₀ и на j₀-r с нечётным r, накрывает все глубины от 1 до D-j₀. -/
private lemma pokrytie {P : ℤ → Prop} {D j₀ r δ : ℤ} (h : ∀ n, 0 ≤ n → n ≤ D → (D - n) % 2 = 0 → P n) (hr : r % 2 = 1)
    (r0 : 0 < r) (hrj : r ≤ j₀ + 1) (h1 : 1 ≤ δ) (h2 : δ + j₀ ≤ D) : P (δ + j₀) ∨ P (δ + j₀ - r) := by
  by_cases h3 : (D - (δ + j₀)) % 2 = 0
  · exact Or.inl (h _ (by omega) h2 h3)
  · exact Or.inr (h _ (by omega) (by omega) (by omega))

/-- **Строки у верхнего края.** Хвост сумм на столбце e = a+j₀ доходит до глубины D. Тогда на глубине от 1 до G ≤ D-j₀
занятых строк не больше 18 + 3q - 2s - 2u: каждая стоит потери столбца `a` или `a+r`. -/
theorem dyry_verha {k : ℕ} {E F U V : Finset ℤ} {a b c t M D G j₀ i₀ h₀ h₁ q : ℤ} (N : Nabor k E F U V a b c t)
    (hk : 300 ≤ k) (hM : M ≤ 125) (R : Ryad V (c - a) M) (T : Trojka E a M j₀ i₀ h₀ h₁ q)
    (hD : ∀ n, 0 ≤ n → n ≤ D → (D - n) % 2 = 0 → a + j₀ + t - n ∈ U) (hG : G + j₀ ≤ D) (hG' : G ≤ 400) :
    (((Icc 1 G).filter fun δ => t - δ ∉ F).card : ℤ) ≤ 18 + 3 * q - 2 * (h₀ + h₁) - 2 * dyrOt F c M := by
  have hN := N.lin.nakryto
  have hz := (zapas_linii N.lin (by omega)).2
  have w1 := shirina N.kE (k := k) (by exact_mod_cast N.lin.razA)
  have w2 := shirina N.kF (k := k) (by exact_mod_cast N.lin.razB)
  set Hu := (Icc (0 : ℤ) M).filter fun j => c + j ∉ F with hHu
  have hu : dyrOt F c M = Hu.card := rfl
  set TA := (Icc 1 G).filter fun δ => t - δ ∉ F ∧ a + (t - δ) ∈ U with hTA
  set TR := (Icc 1 G).filter fun δ => t - δ ∉ F ∧ a + (2 * q + 1) + (t - δ) ∈ U with hTR
  have h0 : (((Icc 1 G).filter fun δ => t - δ ∉ F).card : ℤ) ≤ TA.card + TR.card := by
    have : ((Icc 1 G).filter fun δ => t - δ ∉ F) ⊆ TA ∪ TR := fun δ hδ => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hδ
      have h3 := mem_Icc.1 h1
      have h4 := pokrytie (P := fun n => a + j₀ + t - n ∈ U) (r := 2 * q + 1) (j₀ := j₀) hD (by omega) (by have := T.q0; omega)
        (by have := T.rj; omega) h3.1 (by omega)
      rcases h4 with h4 | h4
      · exact mem_union_left _ (mem_filter.2 ⟨h1, h2, by rwa [show a + (t - δ) = a + j₀ + t - (δ + j₀) by ring]⟩)
      · refine mem_union_right _ (mem_filter.2 ⟨h1, h2, ?_⟩)
        rwa [show a + (2 * q + 1) + (t - δ) = a + j₀ + t - (δ + j₀ - (2 * q + 1)) by ring]
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have q0 := T.q0
  have rj := T.rj
  have vn := T.vnutri
  -- потери столбца x = a+ρ: дыры строк у обоих концов
  have stolb : ∀ ρ, 0 ≤ ρ → ρ ≤ M → a + ρ ∈ E → (((Icc 1 G).filter fun δ => t - δ ∉ F ∧ a + ρ + (t - δ) ∈ U).card : ℤ) + Hu.card
      ≤ potStolb F U V c t (a + ρ) := fun ρ r0 r1 hρ => by
    set TT := (Icc 1 G).filter fun δ => t - δ ∉ F ∧ a + ρ + (t - δ) ∈ U
    have hd : Disjoint (TT.image fun δ => t - δ) (Hu.image fun j => c + j) := disjoint_left.2 fun y h1 h2 => by
      obtain ⟨δ, h3, rfl⟩ := mem_image.1 h1
      obtain ⟨j, h4, h5⟩ := mem_image.1 h2
      have := mem_Icc.1 (mem_filter.1 h3).1
      have := mem_Icc.1 (mem_filter.1 h4).1
      omega
    have h1 := mesta_stolbtsa (c := c) (t := t) (Y := (TT.image fun δ => t - δ) ∪ Hu.image fun j => c + j) hN hρ (fun y hy => by
      rcases mem_union.1 hy with h | h
      · obtain ⟨δ, h3, rfl⟩ := mem_image.1 h
        have := mem_Icc.1 (mem_filter.1 h3).1
        exact mem_Icc.2 (by omega)
      · obtain ⟨j, h3, rfl⟩ := mem_image.1 h
        have := mem_Icc.1 (mem_filter.1 h3).1
        exact mem_Icc.2 (by omega)) fun y hy => by
      rcases mem_union.1 hy with h | h
      · obtain ⟨δ, h3, rfl⟩ := mem_image.1 h
        exact ⟨(mem_filter.1 h3).2.1, Or.inl (mem_filter.1 h3).2.2⟩
      · obtain ⟨j, h3, rfl⟩ := mem_image.1 h
        obtain ⟨h4, h5⟩ := mem_filter.1 h3
        have h4 := mem_Icc.1 h4
        have h6 := R (j - ρ) (abs_le.2 (by omega))
        exact ⟨h5, Or.inr (by rwa [show c + j - (a + ρ) = c - a + (j - ρ) by ring])⟩
    rw [card_union_of_disjoint hd, card_image_of_injective _ sub_right_injective, sdvig_card] at h1
    exact_mod_cast h1
  have dyr : ∀ n, 0 ≤ n → DyryStroki E U V c (a + n) b (((Icc (n + 1) M).filter fun j => a + j ∉ E).image fun j => a + j) :=
    fun n hn x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      have h1 := mem_Icc.1 h1
      have h3 := R (-j) (abs_le.2 (by omega))
      exact ⟨by omega, by omega, h2, Or.inr (by rwa [show c - (a + j) = c - a + -j by ring])⟩
  have hDt : ∀ y n, DyryStroki E U V y n b ∅ := fun y n x hx => absurd hx (notMem_empty x)
  have mi : ∀ n, 0 ≤ mimo U V n b c t := fun n => by unfold mimo; positivity
  -- столбец a
  have a1 := poteri_stolbtsa hN N.kE N.kF (by omega) (e := a + 0) (by rw [add_zero]; exact N.kE.levyj) (by omega) (dyr 0 le_rfl) (hDt t _)
  have a2 := stolb 0 le_rfl (by omega) (by rw [add_zero]; exact N.kE.levyj)
  have a3 : E.filter (· < a + 0) = ∅ := filter_eq_empty_iff.2 fun x hx => by have := N.kE.mezhdu x hx; omega
  have a4 : ((Icc (0 + 1) M).filter fun j => a + j ∉ E).card = dyrOt E a M := by
    unfold dyrOt; congr 1; ext j; simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      have : j ≠ 0 := fun h => h2 (by rw [h, add_zero]; exact N.kE.levyj)
      exact ⟨by omega, h2⟩
  rw [a3, sdvig_card, a4, card_empty] at a1
  have a5 := mi (a + 0)
  have a6 := T.vsego
  have a7 : ((Icc 1 G).filter fun δ => t - δ ∉ F ∧ a + 0 + (t - δ) ∈ U) = TA := by rw [add_zero]
  rw [a7] at a2
  -- столбец a+r
  have b1 := poteri_stolbtsa hN N.kE N.kF (by omega) T.er (by omega) (dyr (2 * q + 1) (by omega)) (hDt t _)
  have b2 := stolb (2 * q + 1) (by omega) (by omega) T.er
  rw [← hTR] at b2
  rw [sdvig_card, card_empty, show 2 * q + 1 + 1 = 2 * q + 2 by ring] at b1
  have b5 := mi (a + (2 * q + 1))
  have b6 := T.slevaR
  push_cast at a1 b1
  rw [hu]
  omega

/-- **Столбцы у левого края.** Хвост разностей на строке f = c+j₀ доходит до глубины D. Тогда среди столбцов с отступами от
0 до G ≤ D-j₀ занято не больше s + (18 + 3q - 2s - 2u), где s дыр столбцов и u дыр строк на [0, M]. -/
theorem dyry_leva {k : ℕ} {E F U V : Finset ℤ} {a b c t M D G j₀ i₀ h₀ h₁ q : ℤ} (N : Nabor k E F U V a b c t)
    (hk : 300 ≤ k) (hM : M ≤ 125) (R : Ryad V (c - a) M) (T : Trojka F c M j₀ i₀ h₀ h₁ q)
    (hD : ∀ n, 0 ≤ n → n ≤ D → (D - n) % 2 = 0 → c + j₀ - a - n ∈ V) (hG : G + j₀ ≤ D) (hG' : G ≤ 400) :
    (((Icc 0 G).filter fun ξ => a + ξ ∉ E).card : ℤ) ≤
      dyrOt E a M + (18 + 3 * q - 2 * dyrOt E a M - 2 * (h₀ + h₁)) := by
  have hN := N.lin.nakryto
  have hz := (zapas_linii N.lin (by omega)).2
  have w1 := shirina N.kE (k := k) (by exact_mod_cast N.lin.razA)
  have w2 := shirina N.kF (k := k) (by exact_mod_cast N.lin.razB)
  have q0 := T.q0
  have rj := T.rj
  have vn := T.vnutri
  set Hs := (Icc (0 : ℤ) M).filter fun j => a + j ∉ E with hHs
  have hu : dyrOt E a M = Hs.card := rfl
  set TA := (Icc (M + 1) G).filter fun ξ => a + ξ ∉ E ∧ c - (a + ξ) ∈ V with hTA
  set TR := (Icc (M + 1) G).filter fun ξ => a + ξ ∉ E ∧ c + (2 * q + 1) - (a + ξ) ∈ V with hTR
  have h0 : (((Icc 0 G).filter fun ξ => a + ξ ∉ E).card : ℤ) ≤ Hs.card + (TA.card + TR.card) := by
    have : ((Icc 0 G).filter fun ξ => a + ξ ∉ E) ⊆ Hs ∪ (TA ∪ TR) := fun δ hδ => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hδ
      have h3 := mem_Icc.1 h1
      rcases le_or_gt δ M with r | r
      · exact mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 ⟨h3.1, r⟩, h2⟩)
      have h5 : δ ∈ Icc (M + 1) G := mem_Icc.2 (by omega)
      have h4 := pokrytie (P := fun n => c + j₀ - a - n ∈ V) (r := 2 * q + 1) (j₀ := j₀) hD (by omega) (by omega)
        (by omega) (δ := δ) (by omega) (by omega)
      rcases h4 with h4 | h4
      · refine mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨h5, h2, ?_⟩))
        rwa [show c - (a + δ) = c + j₀ - a - (δ + j₀) by ring]
      · refine mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨h5, h2, ?_⟩))
        rwa [show c + (2 * q + 1) - (a + δ) = c + j₀ - a - (δ + j₀ - (2 * q + 1)) by ring]
    have h1 := (card_le_card this).trans (card_union_le _ _)
    have h2 := card_union_le TA TR
    omega
  -- потери строки y = c+ρ: дыры столбцов у левого края
  have stroka : ∀ ρ, 0 ≤ ρ → ρ ≤ M → c + ρ ∈ F → (((Icc (M + 1) G).filter fun ξ => a + ξ ∉ E ∧ c + ρ - (a + ξ) ∈ V).card : ℤ) + Hs.card
      ≤ potStr E U V a b (c + ρ) := fun ρ r0 r1 hρ => by
    set TT := (Icc (M + 1) G).filter fun ξ => a + ξ ∉ E ∧ c + ρ - (a + ξ) ∈ V
    have hd : Disjoint TT Hs := disjoint_left.2 fun y h1 h2 => by
      have := mem_Icc.1 (mem_filter.1 h1).1
      have := mem_Icc.1 (mem_filter.1 h2).1
      omega
    have h1 := mesta_stroki (a := a) (b := b) (X := (TT ∪ Hs).image fun ξ => a + ξ) hN hρ (fun x hx => by
      obtain ⟨ξ, h3, rfl⟩ := mem_image.1 hx
      rcases mem_union.1 h3 with h | h <;> have := mem_Icc.1 (mem_filter.1 h).1 <;> exact mem_Icc.2 (by omega)) fun x hx => by
      obtain ⟨ξ, h3, rfl⟩ := mem_image.1 hx
      rcases mem_union.1 h3 with h | h
      · exact ⟨(mem_filter.1 h).2.1, Or.inr (mem_filter.1 h).2.2⟩
      · obtain ⟨h4, h5⟩ := mem_filter.1 h
        have h4 := mem_Icc.1 h4
        have h6 := R (ρ - ξ) (abs_le.2 (by omega))
        exact ⟨h5, Or.inr (by rwa [show c + ρ - (a + ξ) = c - a + (ρ - ξ) by ring])⟩
    rw [sdvig_card, card_union_of_disjoint hd] at h1
    exact_mod_cast h1
  have dyr : ∀ n, 0 ≤ n → DyryStolbtsa F U V a (c + n) t (((Icc (n + 1) M).filter fun j => c + j ∉ F).image fun j => c + j) :=
    fun n hn x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      have h1 := mem_Icc.1 h1
      have h3 := R j (abs_le.2 (by omega))
      exact ⟨by omega, by omega, h2, Or.inr (by rwa [show c + j - a = c - a + j by ring])⟩
  have hDt : ∀ n, DyryStolbtsa F U V b n t ∅ := fun n x hx => absurd hx (notMem_empty x)
  have mi : ∀ n, 0 ≤ mimo U V a b n t := fun n => by unfold mimo; positivity
  -- строка c
  have a1 := poteri_stroki hN N.kE N.kF (by omega) (f := c + 0) (by rw [add_zero]; exact N.kF.levyj) (by omega) (dyr 0 le_rfl) (hDt _)
  have a2 := stroka 0 le_rfl (by omega) (by rw [add_zero]; exact N.kF.levyj)
  have a3 : F.filter (· < c + 0) = ∅ := filter_eq_empty_iff.2 fun x hx => by have := N.kF.mezhdu x hx; omega
  have a4 : ((Icc (0 + 1) M).filter fun j => c + j ∉ F).card = dyrOt F c M := by
    unfold dyrOt; congr 1; ext j; simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      have : j ≠ 0 := fun h => h2 (by rw [h, add_zero]; exact N.kF.levyj)
      exact ⟨by omega, h2⟩
  rw [a3, sdvig_card, a4, card_empty] at a1
  have a5 := mi (c + 0)
  have a6 := T.vsego
  have a7 : ((Icc (M + 1) G).filter fun ξ => a + ξ ∉ E ∧ c + 0 - (a + ξ) ∈ V) = TA := by rw [add_zero]
  rw [a7] at a2
  -- строка c+r
  have b1 := poteri_stroki hN N.kE N.kF (by omega) T.er (by omega) (dyr (2 * q + 1) (by omega)) (hDt _)
  have b2 := stroka (2 * q + 1) (by omega) (by omega) T.er
  rw [← hTR] at b2
  rw [sdvig_card, card_empty, show 2 * q + 1 + 1 = 2 * q + 2 by ring] at b1
  have b5 := mi (c + (2 * q + 1))
  have b6 := T.slevaR
  push_cast at a1 b1
  rw [hu]
  omega

/-! ## Шаг 4: соседний угол сплошной -/

/-- Дыр у сплошного угла на [0, M] вместе не больше 8: каждый занятый столбец стоит потери строки `c`, каждая занятая
строка потери столбца `a`. -/
theorem dyr_ne_bolshe {k : ℕ} {E F U V : Finset ℤ} {a b c t M : ℤ} (N : Nabor k E F U V a b c t) (hk : 100 ≤ k)
    (hM : M ≤ 125) (R : Ryad V (c - a) M) : dyrOt E a M + dyrOt F c M ≤ 8 := by
  have hN := N.lin.nakryto
  have hz := (zapas_linii N.lin (by omega)).2
  have w1 := shirina N.kE (k := k) (by exact_mod_cast N.lin.razA)
  have w2 := shirina N.kF (k := k) (by exact_mod_cast N.lin.razB)
  have hDa : DyryStolbtsa F U V a c t (((Icc 0 M).filter fun j => c + j ∉ F).image fun j => c + j) := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    have h1 := mem_Icc.1 h1
    have h0 : j ≠ 0 := fun h => h2 (by rw [h, add_zero]; exact N.kF.levyj)
    have h3 := R j (abs_le.2 (by omega))
    exact ⟨by omega, by omega, h2, Or.inr (by rwa [show c + j - a = c - a + j by ring])⟩
  have p := poteri_stroki hN N.kE N.kF (by omega) N.kF.levyj (by omega) hDa (fun x hx => absurd hx (notMem_empty x) :
    DyryStolbtsa F U V b c t ∅)
  have h1 := mesta_stroki (a := a) (b := b) (X := ((Icc 0 M).filter fun j => a + j ∉ E).image fun j => a + j) hN N.kF.levyj
    (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      have := mem_Icc.1 (mem_filter.1 hj).1
      exact mem_Icc.2 (by omega)) fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      have h1 := mem_Icc.1 h1
      have h3 := R (-j) (abs_le.2 (by omega))
      exact ⟨h2, Or.inr (by rwa [show c - (a + j) = c - a + -j by ring])⟩
  have h2 : F.filter (· < c) = ∅ := filter_eq_empty_iff.2 fun x hx => by have := N.kF.mezhdu x hx; omega
  have h3 : 0 ≤ mimo U V a b c t := by unfold mimo; positivity
  rw [sdvig_card] at p h1
  rw [h2, card_empty] at p
  unfold dyrOt
  push_cast at p
  omega

/-- Числа одной стороны: h₀+h₁ ≤ 8 дыр, X это граница лишних. -/
private theorem chisla_storony {k h₀ h₁ q i₀ X : ℤ} (hk : 587 ≤ k) (h10 : 0 ≤ h₁) (i00 : 0 ≤ i₀) (q0 : 0 ≤ q)
    (qh : q ≤ h₀) (m : i₀ ≤ 2 * h₀ - q) (hs : h₀ + h₁ ≤ 8) (hX : X = (1 + h₁) * (18 + 4 * i₀ - 2 * h₁) + 1) :
    2 * (300 + (i₀ + h₀)) ≤ 2 * k - 11 - 3 * i₀ - 2 * X ∧
      10 * (X + 3 * q) ≤ 190 + 126 * (h₀ + h₁) + 15 * ((h₀ + h₁) * (h₀ + h₁)) := by
  have h8 : h₁ ≤ 8 := by omega
  obtain ⟨s, rfl⟩ : ∃ s, h₀ = s - h₁ := ⟨h₀ + h₁, by ring⟩
  have h9 : s ≤ 8 := by omega
  have h11 : 0 ≤ s := by omega
  subst hX
  constructor
  · interval_cases h₁ <;> omega
  · rw [sub_add_cancel]
    interval_cases s <;> interval_cases h₁ <;> omega

/-- Числа шага 4: s, u дыр столбцов и строк, X, Y границы лишних со столбца и со строки. -/
private theorem chisla_sosed {k s u q q' X Y B B' : ℤ} (hk : 587 ≤ k) (s0 : 0 ≤ s) (u0 : 0 ≤ u) (hsu : s + u ≤ 8)
    (hX : 10 * (X + 3 * q) ≤ 190 + 126 * s + 15 * (s * s)) (hY : 10 * (Y + 3 * q') ≤ 190 + 126 * u + 15 * (u * u))
    (hqu : q' ≤ u) (hB : B ≤ 18 + 3 * q - 2 * s - 2 * u) (hB' : B' ≤ s + (18 + 3 * q' - 2 * s - 2 * u)) :
    70 + 2 * (B' + B + X) < k - 14 - 2 * Y ∧ 70 + (B' + B + X) ≤ 300 := by
  have h1 : s ≤ 8 := by omega
  have h2 : u ≤ 8 := by omega
  constructor <;> interval_cases s <;> interval_cases u <;> omega

/-- **Соседний угол.** k ≥ 587, угол (a, c) сплошной с размахом M от 70 до 125, дыр s и u на его сторонах столько, что
20 + 11s ≤ M и 20 + 11u ≤ M (при M = 125 это верно всегда, при M = 75 для s, u ≤ 5). Тогда угол (a, t) сплошной с
размахом 70: заняты все суммы a+t+j, |j| ≤ 70. -/
theorem sosed_verh {k : ℕ} {E F U V : Finset ℤ} {a b c t M : ℤ} (N : Nabor k E F U V a b c t) (hk : 587 ≤ k)
    (hM0 : 70 ≤ M) (hM : M ≤ 125) (R : Ryad V (c - a) M) (hs : 20 + 11 * (dyrOt E a M : ℤ) ≤ M)
    (hu : 20 + 11 * (dyrOt F c M : ℤ) ≤ M) : Ryad U (a + t) 70 := by
  have hsu := dyr_ne_bolshe N (by omega) hM R
  obtain ⟨j₀, i₀, h₀, h₁, q, T⟩ := trojka_est N.kE (M := M) (by omega)
  obtain ⟨j₀', i₀', h₀', h₁', q', T'⟩ := trojka_est N.kF (M := M) (by omega)
  have vs := T.vsego
  have vs' := T'.vsego
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + h₁) * (18 + 4 * i₀ - 2 * h₁) + 1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + h₁') * (18 + 4 * i₀' - 2 * h₁') + 1 := ⟨_, rfl⟩
  have l1 := lishnie_stolb N (by omega) hM R T (by omega)
  have l2 := lishnie_str N (by omega) hM R T' (by omega)
  rw [← hX] at l1
  rw [← hY] at l2
  have c1 := chisla_storony (k := k) (by exact_mod_cast hk) T.h10 T.i00 T.q0 T.qh T.malo (by omega) hX
  have c2 := chisla_storony (k := k) (by exact_mod_cast hk) T'.h10 T'.i00 T'.q0 T'.qh T'.malo (by omega) hY
  have dl := T.dlina
  have dl' := T'.dlina
  have j00 : 0 ≤ j₀ := by have := T.q0; have := T.rj; omega
  have j00' : 0 ≤ j₀' := by have := T'.q0; have := T'.rj; omega
  have sl := T.sleva
  have sl' := T'.sleva
  -- хвосты
  obtain ⟨D, d1, d2⟩ := hvost_summ N T.e0 l1.2 (by omega)
  obtain ⟨D', d1', d2'⟩ := hvost_raznostej N T'.e0 l2.2 (by omega)
  have b1 := dyry_verha (G := 300) N (by omega) hM R T d2 (by omega) (by norm_num)
  have b2 := dyry_leva (G := 300) N (by omega) hM R T' d2' (by omega) (by norm_num)
  set Top := (Icc (1 : ℤ) 300).filter fun δ => t - δ ∉ F with hTop
  set Lev := (Icc (0 : ℤ) 300).filter fun ξ => a + ξ ∉ E with hLev
  have qh' := T'.qh
  have h10' := T'.h10
  obtain ⟨c3, c4⟩ := chisla_sosed (k := k) (s := dyrOt E a M) (u := dyrOt F c M) (q := q) (q' := q') (X := X) (Y := Y)
    (B := Top.card) (B' := Lev.card) (by exact_mod_cast hk) (by omega) (by omega) (by omega) (by rw [vs]; exact c1.2)
    (by rw [vs']; exact c2.2) (by omega) (by omega) (by omega)
  intro j hj
  have hj := abs_le.1 hj
  by_contra hU
  -- клетки (a+i, t-i+j) на незанятой сумме a+t+j
  set n := Lev.card + Top.card + (verhnie V (c - a)).card with hn
  have hn' : 70 + 2 * (n : ℤ) < k - 14 - 2 * Y := by rw [hn]; push_cast; omega
  have hn2 : 70 + (n : ℤ) ≤ 300 := by rw [hn]; push_cast; omega
  have w2 := shirina N.kF (k := k) (by exact_mod_cast N.lin.razB)
  set i : ℕ → ℤ := fun m => max 0 j + m with hi
  have s1 := card_filter_add_card_filter_not (s := range (n + 1)) fun m => a + i m ∉ E
  have s2 := card_filter_add_card_filter_not (s := (range (n + 1)).filter fun m => ¬ a + i m ∉ E) fun m => t - (i m - j) ∉ F
  have u1 : ((range (n + 1)).filter fun m => a + i m ∉ E).card ≤ Lev.card := card_le_card_of_injOn i (fun m hm => by
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hm)
    have h1 := mem_range.1 h1
    exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by simp only [hi]; omega), h2⟩)) fun x _ y _ h => by simp only [hi] at h; omega
  have u2 : (((range (n + 1)).filter fun m => ¬ a + i m ∉ E).filter fun m => t - (i m - j) ∉ F).card ≤ Top.card :=
    card_le_card_of_injOn (fun m => i m - j) (fun m hm => by
      obtain ⟨h0, h2⟩ := mem_filter.1 (mem_coe.1 hm)
      have h1 := mem_range.1 (mem_filter.1 h0).1
      have h3 : i m - j ≠ 0 := fun h => h2 (by rw [h, sub_zero]; exact N.kF.pravyj)
      exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by simp only [hi] at h3 ⊢; omega), h2⟩)) fun x _ y _ h => by
        simp only [hi] at h; omega
  have u3 : (((range (n + 1)).filter fun m => ¬ a + i m ∉ E).filter fun m => ¬ t - (i m - j) ∉ F).card ≤ (verhnie V (c - a)).card :=
    card_le_card_of_injOn (fun m => t - a + j - 2 * i m) (fun m hm => by
      obtain ⟨h0, h2⟩ := mem_filter.1 (mem_coe.1 hm)
      obtain ⟨h1, h3⟩ := mem_filter.1 h0
      have h1 := mem_range.1 h1
      rw [not_not] at h2 h3
      have h4 : t - a + j - 2 * i m ∈ V := by
        rcases N.lin.nakryto _ h3 _ h2 with h | h
        · exact absurd (by rwa [show a + i m + (t - (i m - j)) = a + t + j by ring] at h) hU
        · rwa [show t - (i m - j) - (a + i m) = t - a + j - 2 * i m by ring] at h
      refine mem_coe.2 (mem_filter.2 ⟨h4, ?_⟩)
      have hm0 : 2 * i m - j ≤ 70 + 2 * n := by simp only [hi]; omega
      by_contra h5
      have h6 := konec_ryada N (by omega) hM0 R (v := t - a + j - 2 * i m) (by omega) fun w w1 w2 w3 => by
        by_contra h7
        exact h5 ⟨w, mem_Icc.2 ⟨w1, w2⟩, w3, h7⟩
      omega) fun x _ y _ h => by simp only [hi] at h; omega
  rw [card_range] at s1
  omega

/-- Обмен осей. -/
lemma Nabor.obmen {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nabor k E F U V a b c t) :
    Nabor k F E U (otr V) c t a b := ⟨linii_perestanovka N.lin, N.kF, N.kE⟩

lemma Ryad.obmen {V : Finset ℤ} {v₀ v₁ M : ℤ} (h : Ryad V v₀ M) (hv : v₁ = -v₀) : Ryad (otr V) v₁ M := fun j hj => by
  rw [otr_mem, hv, show -(-v₀ + j) = v₀ + -j by ring]
  exact h _ (by rwa [abs_neg])

/-- То же для угла (b, c): заняты все суммы b+c+j, |j| ≤ 70. -/
theorem sosed_vpravo {k : ℕ} {E F U V : Finset ℤ} {a b c t M : ℤ} (N : Nabor k E F U V a b c t) (hk : 587 ≤ k)
    (hM0 : 70 ≤ M) (hM : M ≤ 125) (R : Ryad V (c - a) M) (hs : 20 + 11 * (dyrOt E a M : ℤ) ≤ M)
    (hu : 20 + 11 * (dyrOt F c M : ℤ) ≤ M) : Ryad U (b + c) 70 := by
  have := sosed_verh N.obmen hk hM0 hM (R.obmen (by ring)) hu hs
  rwa [add_comm c b] at this


end Granica.Porog
