import Granica.Porog.KuskiDyry
import Granica.Porog.PochtiFinish

/-!
# Сплошной угол невозможен, часть 1: ряды и хвосты (`dokazatelstva/ugol-poteri.md`, раздел 7, шаги 1-3)

*Сплошной угол* с размахом M: все диагонали, выходящие из угла, с отступами от -M до M заняты (`Ryad`).

* `konec_ryada`: ряд занятых разностей через 2, идущий от угла (a, c) вверх, не подходит к углу (a, t) ближе, чем на
  k - 14 - 2(лишние). Лишние здесь только *нижние* (`nizhnie`): в тексте вычтены все, и запаса тогда не хватает.
* `hvost_summ`, `hvost_raznostej`: на столбце `e` суммы, а на строке `f` разности стоят длинным рядом через 2 от края.
* `Trojka`, `trojka_est`: первая тройка свободных линий вместе с числом q занятых мест 1, 3, ..., 2q-1 подряд.
-/

namespace Granica.Porog

open Finset

/-- Набор линий нарушителя вместе с краями: `a`, `b` крайние свободные столбцы, `c`, `t` крайние свободные строки. -/
structure Nabor (k : ℕ) (E F U V : Finset ℤ) (a b c t : ℤ) : Prop where
  lin : Linii k E F U V
  kE : Kraya E a b
  kF : Kraya F c t

/-- Числа v₀ + j заняты при всех |j| ≤ M. Для v₀ = c - a и разностей это сплошной угол (a, c) с размахом M. -/
def Ryad (W : Finset ℤ) (v₀ M : ℤ) : Prop := ∀ j : ℤ, |j| ≤ M → v₀ + j ∈ W

/-- Занятые числа ниже v₀, между которыми и v₀ есть пропуск той же чётности. -/
def nizhnie (V : Finset ℤ) (v₀ : ℤ) : Finset ℤ := V.filter fun v => ∃ w ∈ Icc v v₀, (w - v) % 2 = 0 ∧ w ∉ V

/-- Занятые числа выше v₀, между которыми и v₀ есть пропуск той же чётности. -/
def verhnie (V : Finset ℤ) (v₀ : ℤ) : Finset ℤ := V.filter fun v => ∃ w ∈ Icc v₀ v, (v - w) % 2 = 0 ∧ w ∉ V

/-! ## Счёт через 2 -/

/-- Чисел одной чётности на [p, q] не больше (q-p)/2 + 1. -/
lemma cherez_dva_verh {A : Finset ℤ} {p q r : ℤ} (h : ∀ x ∈ A, p ≤ x ∧ x ≤ q ∧ x % 2 = r) :
    2 * (A.card : ℤ) ≤ max 0 (q - p + 2) := by
  rcases A.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · rw [h0]; simp
  have h1 := h x₀ hx₀
  have : A.card ≤ (Icc 0 ((q - p) / 2)).card := card_le_card_of_injOn (fun x => (x - p) / 2) (fun x hx => by
    have := h x hx; exact mem_coe.2 (mem_Icc.2 (by dsimp only; omega))) fun x hx y hy e => by
    have h2 := h x hx; have h3 := h y hy; dsimp only at e; omega
  rw [Int.card_Icc] at this
  omega

/-- Если в `A` есть все p, p+2, ..., q, их не меньше (q-p)/2 + 1. -/
lemma cherez_dva_niz {A : Finset ℤ} {p q : ℤ} (hpq : p ≤ q) (hp : (q - p) % 2 = 0)
    (h : ∀ x, p ≤ x → x ≤ q → (q - x) % 2 = 0 → x ∈ A) : q - p + 2 ≤ 2 * (A.card : ℤ) := by
  have : (Icc 0 ((q - p) / 2)).card ≤ A.card := card_le_card_of_injOn (fun i => p + 2 * i) (fun i hi => by
    have := mem_Icc.1 (mem_coe.1 hi); exact h _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega))
    fun x _ y _ e => by dsimp only at e; omega
  rw [Int.card_Icc] at this
  omega

/-- Свободных линий каждой чётности не меньше k-3. -/
lemma chet_ne_menshe {k : ℕ} {E F U V : Finset ℤ} (L : Linii k E F U V) (hk : 4 ≤ k) (r : ℤ) (hr : r = 0 ∨ r = 1) :
    (k : ℤ) - 3 ≤ (E.filter fun x => x % 2 = r).card ∧ (k : ℤ) - 3 ≤ (F.filter fun y => y % 2 = r).card := by
  have h := chetnost_stolbtsov L hk
  have hE := abs_le.1 h.1
  have hF := abs_le.1 h.2
  have dve : ∀ A : Finset ℤ, (A.filter fun x => x % 2 = 0).card + (A.filter fun x => x % 2 = 1).card = A.card := fun A => by
    rw [← card_filter_add_card_filter_not (s := A) fun u => u % 2 = 0]
    congr 2
    ext u; simp only [mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have e1 := dve E
  have e2 := dve F
  have r1 := L.razA
  have r2 := L.razB
  rcases hr with rfl | rfl <;> constructor <;> omega

/-! ## Шаг 2: ряд не доходит до соседнего угла -/

/-- **Конец ряда.** Угол (a, c) сплошной. Если разности v, v-2, ... до угла заняты все, то до разности t-a, идущей через
угол (a, t), остаётся не меньше k - 14 - 2(нижние лишние). Считаем клетки строки `c` и столбца `b`, чьи разности той же
чётности лежат ниже ряда: их накрывают только суммы и нижние лишние разности. -/
theorem konec_ryada {k : ℕ} {E F U V : Finset ℤ} {a b c t M v : ℤ} (N : Nabor k E F U V a b c t) (hk : 20 ≤ k)
    (hM : 70 ≤ M) (R : Ryad V (c - a) M) (hv : c - a ≤ v)
    (h : ∀ w, c - a ≤ w → w ≤ v → (v - w) % 2 = 0 → w ∈ V) :
    (k : ℤ) - 14 - 2 * (nizhnie V (c - a)).card ≤ t - a - v := by
  have L := N.lin
  have cV := L.chetD (v % 2)
  have cU := L.chetS (v % 2)
  -- наибольший пропуск g той же чётности ниже угла
  obtain ⟨g, hg, hgm⟩ : ∃ g, (g ≤ c - a ∧ (v - g) % 2 = 0 ∧ g ∉ V) ∧ ∀ w, g < w → w ≤ c - a → (v - w) % 2 = 0 → w ∈ V := by
    obtain ⟨x, hx, hmax⟩ := exists_max_image ((Icc (c - a - 2 * k - 8) (c - a)).filter fun w => (v - w) % 2 = 0 ∧ w ∉ V) id (by
      by_contra hc
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hc
      have := cherez_dva_niz (A := V.filter fun u => u % 2 = v % 2) (p := c - a - 2 * k - 8 + (v - (c - a)) % 2)
        (q := c - a - (v - (c - a)) % 2) (by omega) (by omega) fun x h1 h2 h3 => by
          have h4 := hc (mem_Icc.2 ⟨by omega, by omega⟩ : x ∈ _)
          refine mem_filter.2 ⟨?_, by omega⟩
          by_contra h5
          exact h4 ⟨by omega, h5⟩
      omega)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    have h1 := mem_Icc.1 h1
    refine ⟨x, ⟨h1.2, h2⟩, fun w h3 h4 h5 => ?_⟩
    by_contra h6
    have := hmax w (mem_filter.2 ⟨mem_Icc.2 (by omega), h5, h6⟩)
    simp only [id] at this; omega
  have hgM : g < c - a - M := by
    by_contra hc
    have := R (g - (c - a)) (abs_le.2 (by omega))
    rw [add_sub_cancel] at this
    exact hg.2.2 this
  -- в ряду от g+2 до v не больше k+2 чисел
  have c1 := cherez_dva_niz (A := V.filter fun u => u % 2 = v % 2) (p := g + 2) (q := v) (by omega) (by omega)
    fun x h1 h2 h3 => mem_filter.2 ⟨by
      rcases le_total (c - a) x with r | r
      · exact h x r h2 h3
      · exact hgm x (by omega) r h3, by omega⟩
  -- клетки ниже ряда
  set X := E.filter fun x => x % 2 = (c - v) % 2 ∧ c - x ≤ g with hX
  set Y := F.filter fun y => y % 2 = (b + v) % 2 ∧ y - b ≤ g with hY
  have niz : ∀ u ∈ V, u ≤ g → (g - u) % 2 = 0 → u ∈ nizhnie V (c - a) := fun u hu h1 h2 =>
    mem_filter.2 ⟨hu, g, mem_Icc.2 ⟨h1, hg.1⟩, h2, hg.2.2⟩
  have c2 : (X.card : ℤ) + Y.card ≤ (U.filter fun u => u % 2 = v % 2).card + 1 + 2 * (nizhnie V (c - a)).card := by
    have sX := card_filter_add_card_filter_not (s := X) fun x => x + c ∈ U
    have sY := card_filter_add_card_filter_not (s := Y) fun y => b + y ∈ U
    have nX : (X.filter fun x => ¬ x + c ∈ U).card ≤ (nizhnie V (c - a)).card :=
      card_le_card_of_injOn (fun x => c - x) (fun x hx => by
        obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
        obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
        exact niz _ ((L.nakryto x h3 c N.kF.levyj).resolve_left h2) h5 (by dsimp only; omega)) fun _ _ _ _ e =>
        sub_right_injective e
    have nY : (Y.filter fun y => ¬ b + y ∈ U).card ≤ (nizhnie V (c - a)).card :=
      card_le_card_of_injOn (fun y => y - b) (fun y hy => by
        obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hy)
        obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
        exact niz _ ((L.nakryto b N.kE.pravyj y h3).resolve_left h2) h5 (by dsimp only; omega)) fun _ _ _ _ e =>
        sub_left_injective e
    -- суммы строки c и столбца b разные, кроме b+c
    have hs : ((X.filter fun x => x + c ∈ U).image fun x => x + c) ∪ (((Y.filter fun y => b + y ∈ U).image fun y => b + y).erase (b + c))
        ⊆ U.filter fun u => u % 2 = v % 2 := fun u hu => by
      rcases mem_union.1 hu with h1 | h1
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
        obtain ⟨h2, h3⟩ := mem_filter.1 hx
        have := (mem_filter.1 h2).2
        exact mem_filter.2 ⟨h3, by omega⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_of_mem_erase h1)
        obtain ⟨h2, h3⟩ := mem_filter.1 hy
        have := (mem_filter.1 h2).2
        exact mem_filter.2 ⟨h3, by omega⟩
    have hd : Disjoint ((X.filter fun x => x + c ∈ U).image fun x => x + c)
        (((Y.filter fun y => b + y ∈ U).image fun y => b + y).erase (b + c)) := disjoint_left.2 fun u h1 h2 => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
      obtain ⟨h3, h4⟩ := mem_erase.1 h2
      obtain ⟨y, hy, h5⟩ := mem_image.1 h4
      have h6 := N.kE.mezhdu x (mem_filter.1 (mem_filter.1 hx).1).1
      have h7 := N.kF.mezhdu y (mem_filter.1 (mem_filter.1 hy).1).1
      omega
    have h1 := card_le_card hs
    rw [card_union_of_disjoint hd, card_image_of_injective _ (add_left_injective c)] at h1
    have h2 : ((Y.filter fun y => b + y ∈ U).image fun y => b + y).card = (Y.filter fun y => b + y ∈ U).card :=
      card_image_of_injective _ (add_right_injective b)
    have h3 := pred_card_le_card_erase (s := (Y.filter fun y => b + y ∈ U).image fun y => b + y) (a := b + c)
    omega
  -- сколько столбцов и строк не вошло
  have hE := (chet_ne_menshe L (by omega) ((c - v) % 2) (by omega)).1
  have hF := (chet_ne_menshe L (by omega) ((b + v) % 2) (by omega)).2
  have mE : 2 * (((E.filter fun x => x % 2 = (c - v) % 2).filter fun x => ¬ c - x ≤ g).card : ℤ) ≤ max 0 (c - g - 2 - a + 2) :=
    cherez_dva_verh (r := (c - v) % 2) fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      have := N.kE.mezhdu x h3; omega
  have mF : 2 * (((F.filter fun y => y % 2 = (b + v) % 2).filter fun y => ¬ y - b ≤ g).card : ℤ) ≤ max 0 (t - (b + g + 2) + 2) :=
    cherez_dva_verh (r := (b + v) % 2) fun y hy => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      have := N.kF.mezhdu y h3; omega
  have eE := card_filter_add_card_filter_not (s := E.filter fun x => x % 2 = (c - v) % 2) fun x => c - x ≤ g
  have eF := card_filter_add_card_filter_not (s := F.filter fun y => y % 2 = (b + v) % 2) fun y => y - b ≤ g
  rw [filter_filter, ← hX] at eE
  rw [filter_filter, ← hY] at eF
  -- ширина и высота не меньше 2k-1
  have rE : 2 * (k : ℤ) ≤ b - a + 1 := by
    have h1 := card_le_card fun x hx => mem_Icc.2 (N.kE.mezhdu x hx)
    have h2 := L.razA
    rw [Int.card_Icc] at h1; omega
  have rF : 2 * (k : ℤ) ≤ t - c + 1 := by
    have h1 := card_le_card fun x hx => mem_Icc.2 (N.kF.mezhdu x hx)
    have h2 := L.razB
    rw [Int.card_Icc] at h1; omega
  omega

/-! ## Шаг 3: длинные хвосты -/

/-- **Хвост сумм на столбце `e`**, левее которого i свободных столбцов. Если внутренних сумм не больше I, то суммы стоят
рядом через 2 от верхнего края до глубины D, где 2D ≥ 2k - 11 - 3i - 2I. -/
theorem hvost_summ {k : ℕ} {E F U V : Finset ℤ} {a b c t e I : ℤ} (N : Nabor k E F U V a b c t) (he : e ∈ E)
    (hI : ((vnutrStolbSum U c t e 1).card : ℤ) ≤ I) (hb : 0 < 2 * (k : ℤ) - 9 - 3 * (E.filter (· < e)).card - 2 * I) :
    ∃ D : ℤ, 2 * (k : ℤ) - 11 - 3 * (E.filter (· < e)).card - 2 * I ≤ 2 * D ∧
      ∀ δ, 0 ≤ δ → δ ≤ D → (D - δ) % 2 = 0 → e + t - δ ∈ U := by
  have h1 := (mest_ne_menshe_stolb N.lin.nakryto N.kE N.kF he N.lin.razA N.lin.razB N.lin.razS N.lin.razD).2
  set P := (Icc c t).filter fun y => e + y ∈ U with hP
  have h2 : (P.card : ℤ) ≤ (P \ vnutrStolbSum U c t e 1).card + (vnutrStolbSum U c t e 1).card := by
    exact_mod_cast card_le_card_sdiff_add_card
  have hne : (P \ vnutrStolbSum U c t e 1).Nonempty := card_pos.1 (by omega)
  obtain ⟨y, hy, hmin⟩ := exists_min_image _ id hne
  have h3 : ((P \ vnutrStolbSum U c t e 1).card : ℤ) ≤ t - y + 1 := by
    have h4 := card_le_card (show P \ vnutrStolbSum U c t e 1 ⊆ Icc y t from fun z hz =>
      mem_Icc.2 ⟨hmin z hz, (mem_Icc.1 (mem_filter.1 (mem_sdiff.1 hz).1).1).2⟩)
    have h5 := (mem_Icc.1 (mem_filter.1 (mem_sdiff.1 hy).1).1).2
    rw [Int.card_Icc] at h4; omega
  refine ⟨t - y, by omega, fun δ h4 h5 h6 => ?_⟩
  obtain ⟨h7, h8⟩ := mem_sdiff.1 hy
  obtain ⟨h9, h10⟩ := mem_filter.1 h7
  by_contra h11
  refine h8 (mem_filter.2 ⟨h9, h10, t - δ, mem_Icc.2 (by omega), by omega, fun h12 => h11 ?_⟩)
  rwa [add_sub_assoc]

/-- **Хвост разностей на строке `f`**, ниже которой i свободных строк: разности стоят рядом через 2 от левого края. -/
theorem hvost_raznostej {k : ℕ} {E F U V : Finset ℤ} {a b c t f I : ℤ} (N : Nabor k E F U V a b c t) (hf : f ∈ F)
    (hI : ((vnutr V a b f 1).card : ℤ) ≤ I) (hb : 0 < 2 * (k : ℤ) - 9 - 3 * (F.filter (· < f)).card - 2 * I) :
    ∃ D : ℤ, 2 * (k : ℤ) - 11 - 3 * (F.filter (· < f)).card - 2 * I ≤ 2 * D ∧
      ∀ δ, 0 ≤ δ → δ ≤ D → (D - δ) % 2 = 0 → f - a - δ ∈ V := by
  have h1 := (mest_ne_menshe N.lin.nakryto N.kE N.kF hf N.lin.razA N.lin.razB N.lin.razS N.lin.razD).1
  set P := mestaRaz V a b f with hP
  have h2 : (P.card : ℤ) ≤ (P \ vnutr V a b f 1).card + (vnutr V a b f 1).card := by
    exact_mod_cast card_le_card_sdiff_add_card
  have hne : (P \ vnutr V a b f 1).Nonempty := card_pos.1 (by omega)
  obtain ⟨x, hx, hmax⟩ := exists_max_image _ id hne
  have h3 : ((P \ vnutr V a b f 1).card : ℤ) ≤ x - a + 1 := by
    have h4 := card_le_card (show P \ vnutr V a b f 1 ⊆ Icc a x from fun z hz =>
      mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 (mem_sdiff.1 hz).1).1).1, hmax z hz⟩)
    have h5 := (mem_Icc.1 (mem_filter.1 (mem_sdiff.1 hx).1).1).1
    rw [Int.card_Icc] at h4; omega
  refine ⟨x - a, by omega, fun δ h4 h5 h6 => ?_⟩
  obtain ⟨h7, h8⟩ := mem_sdiff.1 hx
  by_contra h11
  refine h8 (mem_filter.2 ⟨h7, a + δ, mem_Icc.2 (by omega), by omega, fun h12 => h11 ?_⟩)
  rwa [show f - a - δ = f - (a + δ) by ring]

/-! ## Первая тройка с числом q -/

/-- Дыры множества `A` на [a, a+M]. -/
def dyrOt (A : Finset ℤ) (a M : ℤ) : ℕ := ((Icc (0 : ℤ) M).filter fun j => a + j ∉ A).card

/-- Первая тройка e, e+1, e+2 свободных линий, e = a+j₀, и r = 2q+1: первое нечётное место, которое свободно.
`i₀`, `h₀` свободные и дыры до тройки, `h₁` дыры после неё, на [0, M] всего дыр h₀+h₁. -/
structure Trojka (A : Finset ℤ) (a M j₀ i₀ h₀ h₁ q : ℤ) : Prop where
  q0 : 0 ≤ q
  qh : q ≤ h₀
  h10 : 0 ≤ h₁
  i00 : 0 ≤ i₀
  dlina : i₀ + h₀ = j₀
  malo : i₀ ≤ 2 * h₀ - q
  vsego : (dyrOt A a M : ℤ) = h₀ + h₁
  vnutri : j₀ + 2 ≤ M
  rj : 2 * q ≤ j₀
  e0 : a + j₀ ∈ A
  e1 : a + j₀ + 1 ∈ A
  e2 : a + j₀ + 2 ∈ A
  er : a + (2 * q + 1) ∈ A
  sleva : ((A.filter (· < a + j₀)).card : ℤ) = i₀
  sprava : (((Icc (j₀ + 3) M).filter fun j => a + j ∉ A).card : ℤ) = h₁
  slevaR : 2 * ((A.filter (· < a + (2 * q + 1))).card : ℤ) - (((Icc (2 * q + 2) M).filter fun j => a + j ∉ A).card : ℤ)
    ≤ 3 * q + 2 - (h₀ + h₁)

/-- Дыры и свободные на [0, n) вместе дают n; свободные это числа `A`, меньшие a+n. -/
private lemma do_mesta {A : Finset ℤ} {a b : ℤ} (hA : Kraya A a b) {n : ℤ} (hn : 0 ≤ n) :
    ((A.filter (· < a + n)).card : ℤ) + ((Ico (0 : ℤ) n).filter fun j => a + j ∉ A).card = n := by
  have h1 := card_filter_add_card_filter_not (s := Ico (0 : ℤ) n) fun j => a + j ∈ A
  rw [Int.card_Ico] at h1
  have h2 : (A.filter (· < a + n)).card = ((Ico (0 : ℤ) n).filter fun j => a + j ∈ A).card := by
    rw [← card_image_of_injective ((Ico (0 : ℤ) n).filter fun j => a + j ∈ A) (add_right_injective a)]
    congr 1; ext x; simp only [mem_filter, mem_image, mem_Ico]
    constructor
    · rintro ⟨h3, h4⟩
      have := hA.mezhdu x h3
      exact ⟨x - a, ⟨by omega, by rwa [add_sub_cancel]⟩, by ring⟩
    · rintro ⟨j, ⟨h3, h4⟩, rfl⟩
      exact ⟨h4, by omega⟩
  omega

/-- Отрезок дыр делится на два. -/
private lemma delim {A : Finset ℤ} {a M n : ℤ} (h0 : 0 ≤ n) (hn : n ≤ M + 1) : (dyrOt A a M : ℤ) =
    (((Ico (0 : ℤ) n).filter fun j => a + j ∉ A).card : ℤ) + ((Icc n M).filter fun j => a + j ∉ A).card := by
  unfold dyrOt
  rw [← Nat.cast_add, ← card_union_of_disjoint (disjoint_left.2 fun j h1 h2 => by
    have := mem_Ico.1 (mem_filter.1 h1).1; have := mem_Icc.1 (mem_filter.1 h2).1; omega), ← filter_union]
  congr 3; ext j; simp only [mem_union, mem_Ico, mem_Icc]; omega

/-- **Тройка есть**, если дыр s и 3s + 2 ≤ M. -/
theorem trojka_est {A : Finset ℤ} {a b M : ℤ} (hA : Kraya A a b) (hM : 3 * (dyrOt A a M : ℤ) + 2 ≤ M) :
    ∃ j₀ i₀ h₀ h₁ q, Trojka A a M j₀ i₀ h₀ h₁ q := by
  set s := dyrOt A a M with hs
  -- первое свободное нечётное место
  have hex : ∃ n : ℕ, a + (2 * (n : ℤ) + 1) ∈ A := by
    by_contra hc
    push Not at hc
    have : s + 1 ≤ s := by
      conv_rhs => rw [hs]
      unfold dyrOt
      rw [← card_range (s + 1)]
      exact card_le_card_of_injOn (fun n : ℕ => 2 * (n : ℤ) + 1) (fun n hn => by
        have := mem_range.1 (mem_coe.1 hn)
        exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), hc n⟩)) fun x _ y _ e => by dsimp only at e; omega
    omega
  have hq := Nat.find_spec hex
  have hqm := fun n (hn : n < Nat.find hex) => Nat.find_min hex hn
  generalize Nat.find hex = q at hq hqm
  -- до 2q дыр не меньше q
  have h1 : (q : ℤ) ≤ ((Ico (0 : ℤ) (2 * q)).filter fun j => a + j ∉ A).card := by
    conv_lhs => rw [← card_range q]
    exact_mod_cast card_le_card_of_injOn (fun n : ℕ => 2 * (n : ℤ) + 1) (fun n hn => by
      have := mem_range.1 (mem_coe.1 hn)
      exact mem_coe.2 (mem_filter.2 ⟨mem_Ico.2 (by dsimp only; omega), hqm n this⟩)) fun x _ y _ e => by dsimp only at e; omega
  have hqs : q ≤ s := by
    have h2 : ((Ico (0 : ℤ) (2 * q)).filter fun j => a + j ∉ A).card ≤ 2 * q := by
      refine (card_filter_le _ _).trans ?_; rw [Int.card_Ico]; omega
    by_contra hc
    -- среди мест 1, 3, ..., 2s+1 свободного нет, а дыр только s
    have : s + 1 ≤ s := by
      conv_rhs => rw [hs]
      unfold dyrOt
      rw [← card_range (s + 1)]
      exact card_le_card_of_injOn (fun n : ℕ => 2 * (n : ℤ) + 1) (fun n hn => by
        have := mem_range.1 (mem_coe.1 hn)
        exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), hqm n (by omega)⟩)) fun x _ y _ e => by
          dsimp only at e; omega
    omega
  have d1 := delim (A := A) (a := a) (M := M) (n := 2 * q) (by omega) (by omega)
  rw [← hs] at d1
  obtain ⟨j₀, j0, j1, f0, f1, f2, htr⟩ := pervaya_trojka (F := A) (c := a) (d := 1) (M := M) (s - q) (2 * q)
    (by simp only [mul_one]; omega) (by omega)
  simp only [mul_one] at f0 f1 f2 htr
  have d2 := delim (A := A) (a := a) (M := M) (n := j₀) (by omega) (by omega)
  rw [← hs] at d2
  have d3 := do_mesta hA (n := j₀) (by omega)
  have d4 := do_mesta hA (n := 2 * q) (by omega)
  have d5 := do_mesta hA (n := 2 * q + 1) (by omega)
  have d6 := delim (A := A) (a := a) (M := M) (n := 2 * q + 1) (by omega) (by omega)
  rw [← hs] at d6
  -- между 2q и j₀
  have d7 : (((Ico (0 : ℤ) j₀).filter fun j => a + j ∉ A).card : ℤ) = ((Ico (0 : ℤ) (2 * q)).filter fun j => a + j ∉ A).card
      + ((Ico (2 * q : ℤ) j₀).filter fun j => a + j ∉ A).card := by
    rw [← Nat.cast_add, ← card_union_of_disjoint (disjoint_left.2 fun j h1 h2 => by
      have := mem_Ico.1 (mem_filter.1 h1).1; have := mem_Ico.1 (mem_filter.1 h2).1; omega), ← filter_union]
    congr 3; ext j; simp only [mem_union, mem_Ico]; omega
  have d8 := card_filter_add_card_filter_not (s := Ico (2 * q : ℤ) j₀) fun j => a + j ∈ A
  rw [Int.card_Ico] at d8
  have d9 : ((Icc j₀ M).filter fun j => a + j ∉ A) = (Icc (j₀ + 3) M).filter fun j => a + j ∉ A := by
    ext j; simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨h3, h4⟩
      have n0 : j ≠ j₀ := fun h => h4 (h ▸ f0)
      have n1 : j ≠ j₀ + 1 := fun h => h4 (h ▸ f1)
      have n2 : j ≠ j₀ + 2 := fun h => h4 (h ▸ f2)
      exact ⟨by omega, h4⟩
    · rintro ⟨h3, h4⟩; exact ⟨by omega, h4⟩
  have d10 : ((Icc (2 * (q : ℤ) + 1) M).filter fun j => a + j ∉ A) = (Icc (2 * (q : ℤ) + 2) M).filter fun j => a + j ∉ A := by
    ext j; simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨h3, h4⟩
      have n0 : j ≠ 2 * (q : ℤ) + 1 := fun h => h4 (h ▸ hq)
      exact ⟨by omega, h4⟩
    · rintro ⟨h3, h4⟩; exact ⟨by omega, h4⟩
  have d11 : (((Ico (0 : ℤ) (2 * q + 1)).filter fun j => a + j ∉ A).card : ℤ) ≤
      ((Ico (0 : ℤ) (2 * q)).filter fun j => a + j ∉ A).card + 1 := by
    have : ((Ico (0 : ℤ) (2 * q + 1)).filter fun j => a + j ∉ A) ⊆ insert (2 * (q : ℤ)) ((Ico (0 : ℤ) (2 * q)).filter fun j => a + j ∉ A) :=
      fun j hj => by
        obtain ⟨h3, h4⟩ := mem_filter.1 hj
        have h3 := mem_Ico.1 h3
        rcases eq_or_ne j (2 * q) with r | r
        · exact mem_insert.2 (Or.inl r)
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_Ico.2 (by omega), h4⟩)
    exact_mod_cast (card_le_card this).trans (card_insert_le _ _)
  have d12 : (((Ico (0 : ℤ) (2 * q)).filter fun j => a + j ∉ A).card : ℤ) ≤ ((Ico (0 : ℤ) (2 * q + 1)).filter fun j => a + j ∉ A).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ (Ico_subset_Ico le_rfl (by omega)))
  rw [d9] at d2
  rw [d10] at d6
  refine ⟨j₀, (A.filter (· < a + j₀)).card, ((Ico (0 : ℤ) j₀).filter fun j => a + j ∉ A).card,
    ((Icc (j₀ + 3) M).filter fun j => a + j ∉ A).card, q, ?_⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, f0, by rwa [add_assoc],
    by rwa [add_assoc], hq, rfl, rfl, by omega⟩

end Granica.Porog
