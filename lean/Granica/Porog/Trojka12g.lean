import Granica.Porog.Trojka12v

/-!
# Теорема 12, самый сильный вид: через середины

В `Trojka12b.lean` внутренних разностей и сумм на строке `f` вместе не больше ρ(L + 2L') + 2d. Здесь ρ(L + L') + 4d, если
ρ = 1 или ρ ≥ 2 (между 1 и 2 это неверно). Для теоремы 12 предел числа линий ниже тройки растёт до 287 при ρ = 1, d = 1 (в
тексте 85), 141 при ρ = 2 (51), 68 при ρ = 4 (27).

Мысль: если на строке `f` в месте i нет разности, а в месте k того же класса нет суммы, i ≤ k, то посередине между ними клетка
строки f+(k-i)/2 не накрыта ничем. Значит, столбец (i+k)/2 занят. Различных середин у двух множеств не меньше, чем элементов в
них вместе без одного, а занятые столбцы это потери.

* `blok`, `blok_odin`: чистая лемма о двух множествах целых чисел, доски в ней нет;
* `kuski_serediny`: то же для одного класса столбцов;
* `trojka12_sil`, `net_trojki_sil`, `net_reshetki_sil`: теорема 12.
-/

namespace Granica.Porog

open Finset

/-! ## Лемма о блоке -/

/-- Сколько чисел множества строго между x и y. -/
private def kol (A : Finset ℤ) (x y : ℤ) : ℤ := ((A.filter fun z => x < z ∧ z < y).card : ℤ)

private lemma kol_ge (A : Finset ℤ) (x y : ℤ) : 0 ≤ kol A x y := Int.natCast_nonneg _

/-- Деление в точке z, которой нет в множестве (или есть: тогда плюс один). -/
private lemma kol_delim (A : Finset ℤ) {x y z : ℤ} (h1 : x < z) (h2 : z < y) : kol A x y = kol A x z + ind A z + kol A z y := by
  have e : (A.filter fun w => x < w ∧ w < y) = ((A.filter fun w => x < w ∧ w < z) ∪ (A.filter fun w => w = z)) ∪ A.filter fun w => z < w ∧ w < y := by
    ext w; simp only [mem_union, mem_filter]; constructor
    · rintro ⟨h3, h4⟩; rcases lt_trichotomy w z with r | r | r
      · exact Or.inl (Or.inl ⟨h3, by omega⟩)
      · exact Or.inl (Or.inr ⟨h3, r⟩)
      · exact Or.inr ⟨h3, by omega⟩
    · rintro ((⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨h3, h4⟩) <;> exact ⟨h3, by omega⟩
  have e1 : ((A.filter fun w => w = z).card : ℤ) = ind A z := by
    unfold ind; rw [filter_eq']; split_ifs <;> simp
  unfold kol
  rw [e, card_union_of_disjoint (disjoint_left.2 fun w p q => by
      have q := (mem_filter.1 q).2
      rcases mem_union.1 p with p | p <;> have p := (mem_filter.1 p).2 <;> omega),
    card_union_of_disjoint (disjoint_left.2 fun w p q => by
      have p := (mem_filter.1 p).2; have q := (mem_filter.1 q).2; omega)]
  push_cast
  rw [e1]

/-- Если все числа от l до r лежат в множестве, их там r - l + 1. -/
private lemma kol_polno (A : Finset ℤ) {x y : ℤ} (hxy : x < y) (h : ∀ z, x < z → z < y → z ∈ A) : kol A x y = y - x - 1 := by
  have e : (A.filter fun z => x < z ∧ z < y) = Ioo x y := by
    ext z; rw [mem_filter, mem_Ioo]; exact ⟨fun h => h.2, fun h1 => ⟨h z h1.1 h1.2, h1⟩⟩
  unfold kol; rw [e, Int.card_Ioo]; omega

/-- Единиц внутри блока: разностей и сумм вместе. -/
private def Kb (V U : Finset ℤ) (x y : ℤ) : ℤ := kol V x y + kol U x y
/-- Потерь внутри блока на двух строках; O занятые столбцы (середины, умноженные на 2). -/
private def Lb (V U O : Finset ℤ) (x y : ℤ) : ℤ := 2 * Kb V U x y - 2 * (y - x) + 1 + kol O (2 * x) (2 * y)

/-- **Лемма о блоке, ρ ≥ 2.** `J` свободные шаги, среди них 0 и 1. Если i не из `V`, k не из `U`, i ≤ k и шаг k-i свободен, то
i+k лежит в `O` (на отрезке от lo до hi). Пусть N ≤ ρ·(число свободных шагов от 2 до N+1), пока это число не больше ℓ, ρ = p/q ≥ 2. Тогда для блока
от x до y, где x не из `V`, y не из `U`, верно K ≤ ρL или L > ℓ. -/
theorem blok {V U O : Finset ℤ} {J : ℤ → Prop} [DecidablePred J] {p q ℓ lo hi : ℤ} (hq : 0 ≤ q) (hp : 0 < p) (hpq : 2 * q ≤ p) (hℓ : 0 ≤ ℓ)
    (J0 : J 0) (J1 : J 1) (hO : ∀ i k, lo ≤ i → i ≤ k → k ≤ hi → i ∉ V → k ∉ U → J (k - i) → i + k ∈ O)
    (hρ : ∀ N, 1 ≤ N → (((Icc 2 (N + 1)).filter J).card : ℤ) ≤ ℓ → q * N ≤ p * ((Icc 2 (N + 1)).filter J).card) (n : ℕ) :
    ∀ x y : ℤ, y - x = n → lo ≤ x → y ≤ hi → x < y → x ∉ V → y ∉ U → q * Kb V U x y ≤ p * Lb V U O x y ∨ ℓ < Lb V U O x y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y hn hlo hhi hxy hx hy
  have iv : ∀ {A : Finset ℤ} {z : ℤ}, z ∈ A → ind A z = 1 := fun h => ite_eq_left h
  have iz : ∀ {A : Finset ℤ} {z : ℤ}, z ∉ A → ind A z = 0 := fun h => ite_eq_right h
  have Kge : ∀ u v, 0 ≤ Kb V U u v := fun u v => add_nonneg (kol_ge _ _ _) (kol_ge _ _ _)
  have pol : ∀ u v, (q * Kb V U u v ≤ p * Lb V U O u v ∨ ℓ < Lb V U O u v) → 0 ≤ Lb V U O u v := fun u v h => by
    rcases h with h | h
    · exact nonneg_of_mul_nonneg_right ((mul_nonneg hq (Kge u v)).trans h) hp
    · omega
  by_cases h00 : ∃ z, x < z ∧ z < y ∧ z ∉ V ∧ z ∉ U
  · -- место, где нет ни разности, ни суммы: делим там
    obtain ⟨z, z1, z2, z3, z4⟩ := h00
    have h1 := ih (z - x).toNat (by omega) x z (by omega) hlo (by omega) z1 hx z4
    have h2 := ih (y - z).toNat (by omega) z y (by omega) (by omega) hhi z2 z3 hy
    have hK : Kb V U x y = Kb V U x z + Kb V U z y := by
      unfold Kb; rw [kol_delim V z1 z2, kol_delim U z1 z2, iz z3, iz z4]; ring
    have hL : Lb V U O x y = Lb V U O x z + Lb V U O z y := by
      have := kol_delim O (x := 2 * x) (y := 2 * y) (z := 2 * z) (by omega) (by omega)
      rw [iv (show 2 * z ∈ O by have := hO z z (by omega) le_rfl (by omega) z3 z4 (by rwa [sub_self]); rwa [← two_mul] at this)] at this
      unfold Lb; rw [hK, this]; ring
    have p1 := pol _ _ h1
    have p2 := pol _ _ h2
    rw [hK, hL]
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · left; rw [mul_add, mul_add]; exact add_le_add h1 h2
      · right; omega
    · right; omega
  push Not at h00
  by_cases hvr : ∃ v r, x < v ∧ v < r ∧ r < y ∧ v ∉ U ∧ r ∉ V
  · -- сначала место без суммы, потом место без разности: берём ближайшую пару, между ними заняты обе
    obtain ⟨v₀, r₀, v1, v2, v3, v4, v5⟩ := hvr
    obtain ⟨r, hr, rmin⟩ := exists_min_image ((Ioo v₀ y).filter fun z => z ∉ V) id ⟨r₀, mem_filter.2 ⟨mem_Ioo.2 ⟨v2, v3⟩, v5⟩⟩
    obtain ⟨r1, r2⟩ := mem_filter.1 hr
    have r1 := mem_Ioo.1 r1
    obtain ⟨v, hv, vmax⟩ := exists_max_image ((Ico v₀ r).filter fun z => z ∉ U) id ⟨v₀, mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, r1.1⟩, v4⟩⟩
    obtain ⟨w1, w2⟩ := mem_filter.1 hv
    have w1 := mem_Ico.1 w1
    have mV : ∀ z, v < z → z < r → z ∈ V := fun z z1 z2 => by
      by_contra h
      have := rmin z (mem_filter.2 ⟨mem_Ioo.2 (by omega), h⟩)
      simp only [id] at this; omega
    have mU : ∀ z, v < z → z < r → z ∈ U := fun z z1 z2 => by
      by_contra h
      have := vmax z (mem_filter.2 ⟨mem_Ico.2 (by omega), h⟩)
      simp only [id] at this; omega
    have vV : v ∈ V := by by_contra h; exact w2 (h00 v (by omega) (by omega) h)
    have rU : r ∈ U := h00 r (by omega) r1.2 r2
    have h1 := ih (v - x).toNat (by omega) x v (by omega) hlo (by omega) (by omega) hx w2
    have h2 := ih (y - r).toNat (by omega) r y (by omega) (by omega) hhi r1.2 r2 hy
    have kV : kol V x y = kol V x v + 1 + (r - v - 1) + kol V r y := by
      rw [kol_delim V (show x < v by omega) (by omega : v < y), iv vV, kol_delim V w1.2 r1.2, iz r2, kol_polno V w1.2 mV]; ring
    have kU : kol U x y = kol U x v + (r - v - 1) + 1 + kol U r y := by
      rw [kol_delim U (show x < v by omega) (by omega : v < y), iz w2, kol_delim U w1.2 r1.2, iv rU, kol_polno U w1.2 mU]; ring
    have kO : kol O (2 * x) (2 * v) + kol O (2 * r) (2 * y) ≤ kol O (2 * x) (2 * y) := by
      rw [kol_delim O (show 2 * x < 2 * v by omega) (by omega : 2 * v < 2 * y), kol_delim O (show 2 * v < 2 * r by omega) (by omega : 2 * r < 2 * y)]
      have a1 : 0 ≤ ind O (2 * v) := by unfold ind; split_ifs <;> norm_num
      have a2 : 0 ≤ ind O (2 * r) := by unfold ind; split_ifs <;> norm_num
      have a3 := kol_ge O (2 * v) (2 * r)
      omega
    have hK : Kb V U x y = Kb V U x v + Kb V U r y + 2 * (r - v) := by unfold Kb; rw [kV, kU]; ring
    have hL : Lb V U O x v + Lb V U O r y + 2 * (r - v) - 1 ≤ Lb V U O x y := by unfold Lb; rw [hK]; omega
    have p1 := pol _ _ h1
    have p2 := pol _ _ h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · left
        have h3 := mul_le_mul_of_nonneg_left hL hp.le
        have h4 : q * (2 * (r - v)) ≤ p * (2 * (r - v) - 1) := by nlinarith
        rw [hK]; linarith
      · right; omega
    · right; omega
  -- все места без разности левее всех мест без суммы
  push Not at hvr
  obtain ⟨x', hx', xmax⟩ := exists_max_image ((Ico x y).filter fun z => z ∉ V) id ⟨x, mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, hxy⟩, hx⟩⟩
  obtain ⟨y', hy', ymin⟩ := exists_min_image ((Ioc x y).filter fun z => z ∉ U) id ⟨y, mem_filter.2 ⟨mem_Ioc.2 ⟨hxy, le_rfl⟩, hy⟩⟩
  obtain ⟨x1, x2⟩ := mem_filter.1 hx'
  obtain ⟨y1, y2⟩ := mem_filter.1 hy'
  have x1 := mem_Ico.1 x1
  have y1 := mem_Ioc.1 y1
  have sV : ∀ z, x' < z → z < y → z ∈ V := fun z z1 z2 => by
    by_contra h
    have := xmax z (mem_filter.2 ⟨mem_Ico.2 (by omega), h⟩)
    simp only [id] at this; omega
  have sU : ∀ z, x < z → z < y' → z ∈ U := fun z z1 z2 => by
    by_contra h
    have := ymin z (mem_filter.2 ⟨mem_Ioc.2 (by omega), h⟩)
    simp only [id] at this; omega
  have hxy' : x' < y' := by
    by_contra h
    rcases eq_or_lt_of_le (not_lt.1 h) with e | e
    · exact y2 (h00 y' y1.1 (by omega) (e ▸ x2))
    · exact x2 (hvr y' x' y1.1 e x1.2 y2)
  -- две семьи середин: от x' ко всем местам без суммы и от всех мест без разности к y'
  set A₁ := (Icc y' y).filter fun k => k ∉ U ∧ J (k - x') with hA₁
  set A₂ := (Icc x x').filter fun i => i ∉ V ∧ J (y' - i) with hA₂
  have cO : (A₁.card : ℤ) + A₂.card - 1 ≤ kol O (2 * x) (2 * y) := by
    have h1 : (A₁.image fun k => x' + k) ∪ ((A₂.image fun i => i + y').erase (x' + y')) ⊆ O.filter fun z => 2 * x < z ∧ z < 2 * y := fun z hz => by
      rcases mem_union.1 hz with h | h
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 h
        obtain ⟨k1, k2, k3⟩ := mem_filter.1 hk
        have k1 := mem_Icc.1 k1
        exact mem_filter.2 ⟨hO x' k (by omega) (by omega) (by omega) x2 k2 k3, by omega⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_of_mem_erase h)
        obtain ⟨i1, i2, i3⟩ := mem_filter.1 hi
        have i1 := mem_Icc.1 i1
        exact mem_filter.2 ⟨hO i y' (by omega) (by omega) (by omega) i2 y2 i3, by omega⟩
    have h2 := card_le_card h1
    rw [card_union_of_disjoint (disjoint_left.2 fun z p q => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 p
      obtain ⟨q1, q2⟩ := mem_erase.1 q
      obtain ⟨i, hi, e⟩ := mem_image.1 q2
      have := mem_Icc.1 (mem_filter.1 hk).1
      have := mem_Icc.1 (mem_filter.1 hi).1
      omega), card_image_of_injective _ (add_right_injective x')] at h2
    have h3 := pred_card_le_card_erase (s := A₂.image fun i => i + y') (a := x' + y')
    rw [card_image_of_injective _ (add_left_injective y')] at h3
    unfold kol; omega
  have c : ∀ m, 0 ≤ m → (((Icc 1 (m + 1)).filter J).card : ℤ) = 1 + ((Icc 2 (m + 1)).filter J).card := fun m m0 => by
    have e : (Icc 1 (m + 1)).filter J = insert 1 ((Icc 2 (m + 1)).filter J) := by
      ext z; rw [mem_insert, mem_filter, mem_filter, mem_Icc, mem_Icc]
      constructor
      · rintro ⟨z1, z2⟩; rcases eq_or_ne z 1 with r | r
        · exact Or.inl r
        · exact Or.inr ⟨by omega, z2⟩
      · rintro (rfl | ⟨z1, z2⟩)
        · exact ⟨by omega, J1⟩
        · exact ⟨by omega, z2⟩
    rw [e, card_insert_of_notMem (by simp)]; push_cast; ring
  have a1 : (((Icc 1 (y - x' - 1 + 1)).filter J).card : ℤ) ≤ A₁.card + kol U x' y := by
    have h1 : ((Icc 1 (y - x' - 1 + 1)).filter J) ⊆ (A₁.image fun k => k - x') ∪ (U.filter fun z => x' < z ∧ z < y).image fun k => k - x' := fun j hj => by
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      have j1 := mem_Icc.1 j1
      by_cases h : x' + j ∈ U
      · have : x' + j ≠ y := fun e => hy (e ▸ h)
        exact mem_union_right _ (mem_image.2 ⟨x' + j, mem_filter.2 ⟨h, by omega⟩, by ring⟩)
      · refine mem_union_left _ (mem_image.2 ⟨x' + j, mem_filter.2 ⟨mem_Icc.2 ⟨?_, by omega⟩, h, by rwa [add_sub_cancel_left]⟩, by ring⟩)
        exact ymin _ (mem_filter.2 ⟨mem_Ioc.2 (by omega), h⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : (A₁.image fun k => k - x').card ≤ _ := card_image_le
    have h4 : ((U.filter fun z => x' < z ∧ z < y).image fun k => k - x').card ≤ _ := card_image_le
    unfold kol; omega
  have a2 : (((Icc 1 (y' - x - 1 + 1)).filter J).card : ℤ) ≤ A₂.card + kol V x y' := by
    have h1 : ((Icc 1 (y' - x - 1 + 1)).filter J) ⊆ (A₂.image fun k => y' - k) ∪ (V.filter fun z => x < z ∧ z < y').image fun k => y' - k := fun j hj => by
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      have j1 := mem_Icc.1 j1
      by_cases h : y' - j ∈ V
      · have : y' - j ≠ x := fun e => hx (e ▸ h)
        exact mem_union_right _ (mem_image.2 ⟨y' - j, mem_filter.2 ⟨h, by omega⟩, by ring⟩)
      · refine mem_union_left _ (mem_image.2 ⟨y' - j, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, ?_⟩, h, by rwa [sub_sub_cancel]⟩, by ring⟩)
        exact xmax _ (mem_filter.2 ⟨mem_Ico.2 (by omega), h⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : (A₂.image fun k => y' - k).card ≤ _ := card_image_le
    have h4 : ((V.filter fun z => x < z ∧ z < y').image fun k => y' - k).card ≤ _ := card_image_le
    unfold kol; omega
  rw [c _ (by omega)] at a1 a2
  -- единицы внутри
  have kV : kol V x y = kol V x y' + (y - y') := by
    rcases eq_or_lt_of_le y1.2 with e | e
    · rw [e]; ring
    · rw [kol_delim V y1.1 e, iv (sV y' hxy' e), kol_polno V e fun z z1 z2 => sV z (by omega) z2]; ring
  have kU : kol U x y = (x' - x) + kol U x' y := by
    rcases eq_or_lt_of_le x1.1 with e | e
    · rw [← e]; ring
    · rw [kol_delim U e x1.2, iv (sU x' e hxy'), kol_polno U e fun z z1 z2 => sU z z1 (by omega)]; ring
  have mV : y' - x' - 1 ≤ kol V x y' := by
    rcases eq_or_lt_of_le x1.1 with e | e
    · rw [kol_polno V y1.1 fun z z1 z2 => sV z (by omega) (by omega)]; omega
    · rw [kol_delim V e hxy', iz x2, kol_polno V hxy' fun z z1 z2 => sV z z1 (by omega)]
      have := kol_ge V x x'; omega
  have mU : y' - x' - 1 ≤ kol U x' y := by
    rcases eq_or_lt_of_le y1.2 with e | e
    · rw [← e, kol_polno U hxy' fun z z1 z2 => sU z (by omega) z2]
    · rw [kol_delim U hxy' e, iz y2, kol_polno U hxy' fun z z1 z2 => sU z (by omega) z2]
      have := kol_ge U y' y; omega
  obtain ⟨c₁, hc₁⟩ : ∃ m : ℤ, m = ((Icc 2 (y - x' - 1 + 1)).filter J).card := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ m : ℤ, m = ((Icc 2 (y' - x - 1 + 1)).filter J).card := ⟨_, rfl⟩
  rw [← hc₁] at a1
  rw [← hc₂] at a2
  have c10 : 0 ≤ c₁ := hc₁ ▸ Int.natCast_nonneg _
  have c20 : 0 ≤ c₂ := hc₂ ▸ Int.natCast_nonneg _
  have hK : Kb V U x y = (kol V x y' - (y' - x' - 1)) + (kol U x' y - (y' - x' - 1)) + (y - x' - 1) + (y' - x - 1) := by
    unfold Kb; rw [kV, kU]; ring
  have hL : (kol V x y' - (y' - x' - 1)) + (kol U x' y - (y' - x' - 1)) + c₁ + c₂ ≤ Lb V U O x y := by
    unfold Lb; rw [hK]; omega
  by_cases b1 : ℓ < c₁
  · right; omega
  by_cases b2 : ℓ < c₂
  · right; omega
  left
  have d1 : q * (y - x' - 1) ≤ p * c₁ := by
    rcases eq_or_lt_of_le (show 0 ≤ y - x' - 1 by omega) with e | e
    · rw [← e, mul_zero]; exact mul_nonneg hp.le c10
    · rw [hc₁]; exact hρ _ (by omega) (by omega)
  have d2 : q * (y' - x - 1) ≤ p * c₂ := by
    rcases eq_or_lt_of_le (show 0 ≤ y' - x - 1 by omega) with e | e
    · rw [← e, mul_zero]; exact mul_nonneg hp.le c20
    · rw [hc₂]; exact hρ _ (by omega) (by omega)
  have d3 : q * ((kol V x y' - (y' - x' - 1)) + (kol U x' y - (y' - x' - 1))) ≤ p * ((kol V x y' - (y' - x' - 1)) + (kol U x' y - (y' - x' - 1))) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have d4 := mul_le_mul_of_nonneg_left hL hp.le
  rw [hK]
  linarith

/-- **Лемма о блоке, ρ = 1.** Если свободны все шаги от 0 до 2ℓ+1, то K ≤ L или L > ℓ. -/
theorem blok_odin {V U O : Finset ℤ} {J : ℤ → Prop} [DecidablePred J] {ℓ lo hi : ℤ} (hℓ : 1 ≤ ℓ) (hJ : ∀ j, 0 ≤ j → j ≤ 2 * ℓ + 1 → J j)
    (hO : ∀ i k, lo ≤ i → i ≤ k → k ≤ hi → i ∉ V → k ∉ U → J (k - i) → i + k ∈ O) (n : ℕ) :
    ∀ x y : ℤ, y - x = n → lo ≤ x → y ≤ hi → x < y → x ∉ V → y ∉ U → Kb V U x y ≤ Lb V U O x y ∨ ℓ < Lb V U O x y := by
  have dva := blok (V := V) (U := U) (O := O) (J := J) (p := 2) (q := 1) (ℓ := ℓ) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (hJ 0 le_rfl (by omega)) (hJ 1 (by norm_num) (by omega)) hO (fun N h1 h2 => by
      rcases le_or_gt (N + 1) (2 * ℓ + 1) with h | h
      · rw [filter_true_of_mem fun j hj => by have := mem_Icc.1 hj; exact hJ j (by omega) (by omega), Int.card_Icc]; omega
      · have h3 : (Icc 2 (2 * ℓ + 1)).card ≤ ((Icc 2 (N + 1)).filter J).card := card_le_card fun j hj => by
          have := mem_Icc.1 hj; exact mem_filter.2 ⟨mem_Icc.2 (by omega), hJ j (by omega) (by omega)⟩
        rw [Int.card_Icc] at h3
        omega)
  have iv : ∀ {A : Finset ℤ} {z : ℤ}, z ∈ A → ind A z = 1 := fun h => ite_eq_left h
  have iz : ∀ {A : Finset ℤ} {z : ℤ}, z ∉ A → ind A z = 0 := fun h => ite_eq_right h
  have Kge : ∀ u v, 0 ≤ Kb V U u v := fun u v => add_nonneg (kol_ge _ _ _) (kol_ge _ _ _)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y hn hlo hhi hxy hx hy
  by_cases h00 : ∃ z, x < z ∧ z < y ∧ z ∉ V ∧ z ∉ U
  · obtain ⟨z, z1, z2, z3, z4⟩ := h00
    have h1 := ih (z - x).toNat (by omega) x z (by omega) hlo (by omega) z1 hx z4
    have h2 := ih (y - z).toNat (by omega) z y (by omega) (by omega) hhi z2 z3 hy
    have hK : Kb V U x y = Kb V U x z + Kb V U z y := by
      unfold Kb; rw [kol_delim V z1 z2, kol_delim U z1 z2, iz z3, iz z4]; ring
    have hL : Lb V U O x y = Lb V U O x z + Lb V U O z y := by
      have := kol_delim O (x := 2 * x) (y := 2 * y) (z := 2 * z) (by omega) (by omega)
      rw [iv (show 2 * z ∈ O by
        have := hO z z (by omega) le_rfl (by omega) z3 z4 (by rw [sub_self]; exact hJ 0 le_rfl (by omega)); rwa [← two_mul] at this)] at this
      unfold Lb; rw [hK, this]; ring
    have k1 := Kge x z
    have k2 := Kge z y
    omega
  push Not at h00
  have vse : y - x - 1 ≤ Kb V U x y := by
    have h1 : Ioo x y ⊆ (V.filter fun z => x < z ∧ z < y) ∪ U.filter fun z => x < z ∧ z < y := fun z hz => by
      have hz := mem_Ioo.1 hz
      by_cases h : z ∈ V
      · exact mem_union_left _ (mem_filter.2 ⟨h, hz⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h00 z hz.1 hz.2 h, hz⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [Int.card_Ioo] at h2
    unfold Kb kol; omega
  rcases dva (y - x).toNat x y (by omega) hlo hhi hxy hx hy with h | h
  swap
  · exact Or.inr h
  by_cases hL : ℓ < Lb V U O x y
  · exact Or.inr hL
  left
  -- блок не длиннее 2ℓ+1: все шаги свободны, берём середины от x и до y
  set A₁ := (Ioc x y).filter fun k => k ∉ U
  set A₂ := (Ico x y).filter fun i => i ∉ V
  have cO : (A₁.card : ℤ) + A₂.card - 1 ≤ kol O (2 * x) (2 * y) := by
    have h1 : (A₁.image fun k => x + k) ∪ ((A₂.image fun i => i + y).erase (x + y)) ⊆ O.filter fun z => 2 * x < z ∧ z < 2 * y := fun z hz => by
      rcases mem_union.1 hz with h | h
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 h
        obtain ⟨k1, k2⟩ := mem_filter.1 hk
        have k1 := mem_Ioc.1 k1
        exact mem_filter.2 ⟨hO x k hlo (by omega) (by omega) hx k2 (hJ _ (by omega) (by omega)), by omega⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_of_mem_erase h)
        obtain ⟨i1, i2⟩ := mem_filter.1 hi
        have i1 := mem_Ico.1 i1
        exact mem_filter.2 ⟨hO i y (by omega) (by omega) hhi i2 hy (hJ _ (by omega) (by omega)), by omega⟩
    have h2 := card_le_card h1
    rw [card_union_of_disjoint (disjoint_left.2 fun z p q => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 p
      obtain ⟨q1, q2⟩ := mem_erase.1 q
      obtain ⟨i, hi, e⟩ := mem_image.1 q2
      have := mem_Ioc.1 (mem_filter.1 hk).1
      have := mem_Ico.1 (mem_filter.1 hi).1
      omega), card_image_of_injective _ (add_right_injective x)] at h2
    have h3 := pred_card_le_card_erase (s := A₂.image fun i => i + y) (a := x + y)
    rw [card_image_of_injective _ (add_left_injective y)] at h3
    unfold kol; omega
  have a1 : y - x ≤ A₁.card + kol U x y := by
    have h1 : Ioc x y ⊆ A₁ ∪ U.filter fun z => x < z ∧ z < y := fun z hz => by
      have hz' := mem_Ioc.1 hz
      by_cases h : z ∈ U
      · have : z ≠ y := fun e => hy (e ▸ h)
        exact mem_union_right _ (mem_filter.2 ⟨h, by omega⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hz, h⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [Int.card_Ioc] at h2
    unfold kol; omega
  have a2 : y - x ≤ A₂.card + kol V x y := by
    have h1 : Ico x y ⊆ A₂ ∪ V.filter fun z => x < z ∧ z < y := fun z hz => by
      have hz' := mem_Ico.1 hz
      by_cases h : z ∈ V
      · have : z ≠ x := fun e => hx (e ▸ h)
        exact mem_union_right _ (mem_filter.2 ⟨h, by omega⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hz, h⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [Int.card_Ico] at h2
    unfold kol; omega
  unfold Lb Kb
  omega

/-! ## Один класс столбцов -/

/-- Какие ρ = p/q годятся: или ρ ≥ 2 и решётка f+jd не реже 1/ρ, или ρ = 1 и первые 2ℓ+4 строк решётки свободны все. -/
def CenaSil (F : Finset ℤ) (f d p q ℓ : ℤ) : Prop :=
  (2 * q ≤ p ∧ CenaDo F f d p q ℓ) ∨ (p = q ∧ ∀ j : ℤ, 0 ≤ j → j ≤ 2 * ℓ + 3 → f + j * d ∈ F)

/-- **Куски одного класса через середины.** Внутренних разностей и внутренних сумм класса a+σ по модулю 2d вместе не больше
ρ(L + L') + 2, где L потери строки `f` на этом классе, L' потери строки `f+d` на соседнем. -/
theorem kuski_serediny {E F U V : Finset ℤ} {a b f d p q ℓ σ : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d)
    (hf : f ∈ F) (hfd : f + d ∈ F) (hq : 0 ≤ q) (hqp : q ≤ p) (hp : 0 < p) (hσ : 0 ≤ σ) (hσd : σ < 2 * d)
    (hℓ : potK E U V a b f (2 * d) (a + σ) + potK E U V a b (f + d) (2 * d) (a + σ + d) ≤ ℓ) (hρ : CenaSil F f d p q ℓ) :
    q * ((vnK V a b f d (a + σ)).card + (vnKS U a b f d (a + σ)).card) ≤
      p * (potK E U V a b f (2 * d) (a + σ) + potK E U V a b (f + d) (2 * d) (a + σ + d)) + 2 * q := by
  have hd2 : (0 : ℤ) < 2 * d := by omega
  have g1 := potK_ge hN hf a b (2 * d) (a + σ)
  have g2 := potK_ge hN hfd a b (2 * d) (a + σ + d)
  set L := potK E U V a b f (2 * d) (a + σ) with hLdef
  set L' := potK E U V a b (f + d) (2 * d) (a + σ + d) with hL'def
  -- места класса: X i = a+σ+2di, 0 ≤ i ≤ n
  rcases lt_or_ge b (a + σ) with hb | hb
  · have pust : ∀ x, a ≤ x → x ≤ b → ¬ 2 * d ∣ x - (a + σ) := fun x h1 h2 h3 => by
      have := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; omega); omega
    have e1 : (vnK V a b f d (a + σ)).card = 0 := by
      rw [card_eq_zero]; refine filter_eq_empty_iff.2 fun x hx => ?_
      have := mem_Icc.1 (mem_filter.1 (mem_filter.1 hx).1).1; exact pust x this.1 this.2
    have e2 : (vnKS U a b f d (a + σ)).card = 0 := by
      rw [card_eq_zero]; refine filter_eq_empty_iff.2 fun x hx => ?_
      have := mem_Icc.1 (mem_filter.1 hx).1; exact pust x this.1 this.2
    rw [e1, e2]
    have := mul_nonneg hp.le (add_nonneg g1 g2)
    push_cast; linarith
  set n := (b - (a + σ)) / (2 * d) with hn
  have n0 : 0 ≤ n := Int.ediv_nonneg (by omega) (by omega)
  have mesto : ∀ i, 0 ≤ i → (a + σ + 2 * d * i ≤ b ↔ i ≤ n) := fun i _ => by
    rw [hn, Int.le_ediv_iff_mul_le hd2, mul_comm i]; constructor <;> intro h <;> omega
  have niz : ∀ i, 0 ≤ i → a ≤ a + σ + 2 * d * i := fun i h => by have := mul_nonneg hd2.le h; omega
  have nomer : ∀ x, a ≤ x → x ≤ b → 2 * d ∣ x - (a + σ) → ∃ i, 0 ≤ i ∧ i ≤ n ∧ x = a + σ + 2 * d * i := fun x h1 h2 ⟨i, hi⟩ => by
    have i0 : 0 ≤ i := by
      by_contra hc
      have : 2 * d * i ≤ 2 * d * (-1) := mul_le_mul_of_nonneg_left (by omega) hd2.le
      omega
    exact ⟨i, i0, (mesto i i0).1 (by omega), by omega⟩
  have inj : Function.Injective fun i : ℤ => a + σ + 2 * d * i := fun i j h => mul_left_cancel₀ hd2.ne' (add_left_cancel h)
  set V' := (Icc 0 n).filter fun i => f - (a + σ + 2 * d * i) ∈ V with hV'
  set U' := (Icc 0 n).filter fun i => a + σ + 2 * d * i + f ∈ U with hU'
  set O' := (Icc 0 (2 * n)).filter fun s => a + σ + d * s ∉ E with hO'
  have vne : ∀ i, 0 ≤ i → i ≤ n → i ∉ V' → f - (a + σ + 2 * d * i) ∉ V := fun i h1 h2 h3 h4 => h3 (mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h4⟩)
  have une : ∀ i, 0 ≤ i → i ≤ n → i ∉ U' → a + σ + 2 * d * i + f ∉ U := fun i h1 h2 h3 h4 => h3 (mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h4⟩)
  have hO : ∀ i k, 0 ≤ i → i ≤ k → k ≤ n → i ∉ V' → k ∉ U' → f + (k - i) * d ∈ F → i + k ∈ O' := fun i k h1 h2 h3 h4 h5 h6 => by
    refine mem_filter.2 ⟨mem_Icc.2 (by omega), fun h => ?_⟩
    rcases hN _ h _ h6 with r | r
    · exact une k (by omega) h3 h5 (by rwa [show a + σ + 2 * d * k + f = a + σ + d * (i + k) + (f + (k - i) * d) by ring])
    · exact vne i h1 (by omega) h4 (by rwa [show f - (a + σ + 2 * d * i) = f + (k - i) * d - (a + σ + d * (i + k)) by ring])
  -- лемма о блоке
  have hbl : ∀ x y : ℤ, 0 ≤ x → y ≤ n → x < y → x ∉ V' → y ∉ U' → q * Kb V' U' x y ≤ p * Lb V' U' O' x y ∨ ℓ < Lb V' U' O' x y := by
    intro x y hx hy hxy hxV hyU
    rcases hρ with ⟨h2, hc⟩ | ⟨h2, hc⟩
    · exact blok (J := fun j => f + j * d ∈ F) (lo := 0) (hi := n) hq hp h2 ((add_nonneg g1 g2).trans hℓ) (by simpa using hf) (by simpa using hfd)
        hO (fun N h3 h4 => hc N h3 h4) (y - x).toNat x y (by omega) hx hy hxy hxV hyU
    · rcases blok_odin (J := fun j => f + j * d ∈ F) (lo := 0) (hi := n) (ℓ := ℓ + 1) (by omega) (fun j h3 h4 => hc j h3 (by omega))
        hO (y - x).toNat x y (by omega) hx hy hxy hxV hyU with h3 | h3
      · left; rw [h2]; exact mul_le_mul_of_nonneg_left h3 hq
      · right; omega
  -- потери двух строк по местам
  set A : ℤ → ℤ := fun i => ind V' i + ind U' i - 1 + ind O' (2 * i) with hA
  set B : ℤ → ℤ := fun i => ind V' i + ind U' (i + 1) - 1 + ind O' (2 * i + 1) with hB
  have indc : ∀ {A B : Finset ℤ} {x y : ℤ}, (x ∈ A ↔ y ∈ B) → ind A x = ind B y := fun {A B x y} h => by
    unfold ind; by_cases h1 : x ∈ A
    · simp only [h1, h.1 h1, ite_true]
    · have h2 : y ∉ B := fun h3 => h1 (h.2 h3)
      simp only [h1, h2, ite_false]
  have iV : ∀ i, 0 ≤ i → i ≤ n → ind V (f - (a + σ + 2 * d * i)) = ind V' i := fun i h1 h2 => by
    refine indc ?_; rw [hV', mem_filter, mem_Icc]; exact ⟨fun h => ⟨⟨h1, h2⟩, h⟩, fun h => h.2⟩
  have iU : ∀ i, 0 ≤ i → i ≤ n → ind U (a + σ + 2 * d * i + f) = ind U' i := fun i h1 h2 => by
    refine indc ?_; rw [hU', mem_filter, mem_Icc]; exact ⟨fun h => ⟨⟨h1, h2⟩, h⟩, fun h => h.2⟩
  have iO : ∀ s, 0 ≤ s → s ≤ 2 * n → ind E (a + σ + d * s) = 1 - ind O' s := fun s h1 h2 => by
    by_cases h : a + σ + d * s ∈ E
    · have h3 : s ∉ O' := fun h4 => (mem_filter.1 h4).2 h
      unfold ind; simp only [h, h3, ite_true, ite_false]; norm_num
    · have h3 : s ∈ O' := mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h⟩
      unfold ind; simp only [h, h3, ite_true, ite_false]; norm_num
  have sA : ∑ i ∈ Icc 0 n, A i ≤ L := by
    have h1 : ∑ i ∈ Icc 0 n, A i = ∑ x ∈ (Icc 0 n).image fun i => a + σ + 2 * d * i, otkl E U V f x := by
      rw [sum_image fun _ _ _ _ h => inj h]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_Icc.1 hi
      have h2 := iO (2 * i) (by omega) (by omega)
      rw [show a + σ + d * (2 * i) = a + σ + 2 * d * i by ring] at h2
      unfold otkl
      rw [iV i hi.1 hi.2, iU i hi.1 hi.2, h2]
      simp only [hA]; ring
    rw [h1]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => otkl_ge hN hf x
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have hi := mem_Icc.1 hi
    exact mem_filter.2 ⟨mem_Icc.2 ⟨niz i hi.1, (mesto i hi.1).2 hi.2⟩, ⟨i, by ring⟩⟩
  have sB : ∑ i ∈ Ico 0 n, B i ≤ L' := by
    have h1 : ∑ i ∈ Ico 0 n, B i = ∑ x ∈ (Ico 0 n).image fun i => a + σ + 2 * d * i + d, otkl E U V (f + d) x := by
      rw [sum_image fun _ _ _ _ h => inj (add_left_injective d h)]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_Ico.1 hi
      have h2 := iO (2 * i + 1) (by omega) (by omega)
      rw [show a + σ + d * (2 * i + 1) = a + σ + 2 * d * i + d by ring] at h2
      unfold otkl
      rw [show f + d - (a + σ + 2 * d * i + d) = f - (a + σ + 2 * d * i) by ring, iV i hi.1 (by omega),
        show a + σ + 2 * d * i + d + (f + d) = a + σ + 2 * d * (i + 1) + f by ring, iU (i + 1) (by omega) (by omega), h2]
      simp only [hB]; ring
    rw [h1]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => otkl_ge hN hfd x
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have hi := mem_Ico.1 hi
    have h3 := (mesto (i + 1) (by omega)).2 (by omega)
    have h4 := niz i hi.1
    rw [mul_add, mul_one] at h3
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ⟨i, by ring⟩⟩
  have i01 : ∀ (W : Finset ℤ) (x : ℤ), 0 ≤ ind W x ∧ ind W x ≤ 1 := fun W x => by unfold ind; split_ifs <;> norm_num
  have iv : ∀ {W : Finset ℤ} {z : ℤ}, z ∈ W → ind W z = 1 := fun h => ite_eq_left h
  have iz : ∀ {W : Finset ℤ} {z : ℤ}, z ∉ W → ind W z = 0 := fun h => ite_eq_right h
  have Age : ∀ i, 0 ≤ i → i ≤ n → 0 ≤ A i := fun i h1 h2 => by
    simp only [hA]
    have a1 := i01 V' i; have a2 := i01 U' i; have a3 := i01 O' (2 * i)
    by_cases e1 : i ∈ V'
    · rw [iv e1]; omega
    by_cases e2 : i ∈ U'
    · rw [iv e2]; omega
    have := hO i i h1 le_rfl h2 e1 e2 (by rw [sub_self, zero_mul, add_zero]; exact hf)
    rw [← two_mul] at this
    rw [iv this]; omega
  have Bge : ∀ i, 0 ≤ i → i < n → 0 ≤ B i := fun i h1 h2 => by
    simp only [hB]
    have a1 := i01 V' i; have a2 := i01 U' (i + 1); have a3 := i01 O' (2 * i + 1)
    by_cases e1 : i ∈ V'
    · rw [iv e1]; omega
    by_cases e2 : i + 1 ∈ U'
    · rw [iv e2]; omega
    have := hO i (i + 1) h1 (by omega) (by omega) e1 e2 (by rw [add_sub_cancel_left, one_mul]; exact hfd)
    rw [show i + (i + 1) = 2 * i + 1 by ring] at this
    rw [iv this]; omega
  -- первое место без разности g и последнее без суммы h
  obtain ⟨g, hg, gmin⟩ := exists_min_image ((Icc 0 (n + 1)).filter fun i => i ∉ V') id ⟨n + 1, mem_filter.2 ⟨mem_Icc.2 (by omega), fun h => by
    have := mem_Icc.1 (mem_filter.1 h).1; omega⟩⟩
  obtain ⟨h, hh, hmax⟩ := exists_max_image ((Icc (-1) n).filter fun i => i ∉ U') id ⟨-1, mem_filter.2 ⟨mem_Icc.2 (by omega), fun h => by
    have := mem_Icc.1 (mem_filter.1 h).1; omega⟩⟩
  obtain ⟨g3, g4⟩ := mem_filter.1 hg
  obtain ⟨h3, h4⟩ := mem_filter.1 hh
  have g3 := mem_Icc.1 g3
  have h3 := mem_Icc.1 h3
  have vse_V : ∀ i, 0 ≤ i → i < g → i ∈ V' := fun i i0 i1 => by
    by_contra hc
    have := gmin i (mem_filter.2 ⟨mem_Icc.2 (by omega), hc⟩)
    simp only [id] at this; omega
  have vse_U : ∀ i, h < i → i ≤ n → i ∈ U' := fun i i0 i1 => by
    by_contra hc
    have := hmax i (mem_filter.2 ⟨mem_Icc.2 (by omega), hc⟩)
    simp only [id] at this; omega
  -- внутренние места это разности правее g и суммы левее h
  have kR : ((vnK V a b f d (a + σ)).card : ℤ) ≤ (V'.filter fun i => g < i).card := by
    refine Int.ofNat_le.2 ((card_le_card (t := (V'.filter fun i => g < i).image fun i => a + σ + 2 * d * i) fun x hx => ?_).trans card_image_le)
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hx3, w, hw, hw1, hw2⟩ := mem_filter.1 hx1
    obtain ⟨hx4, hx5⟩ := mem_filter.1 hx3
    have hx4 := mem_Icc.1 hx4
    have hw := mem_Icc.1 hw
    obtain ⟨i, i0, i1, rfl⟩ := nomer x hx4.1 hx4.2 hx2
    obtain ⟨j, j0, j1, rfl⟩ := nomer w hw.1 (by omega) (by
      have := dvd_sub hx2 (Int.dvd_of_emod_eq_zero hw1)
      rwa [show a + σ + 2 * d * i - (a + σ) - (a + σ + 2 * d * i - w) = w - (a + σ) by ring] at this)
    refine mem_image.2 ⟨i, mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨i0, i1⟩, hx5⟩, ?_⟩, rfl⟩
    have j2 : j ∉ V' := fun h => hw2 (mem_filter.1 h).2
    have j3 : g ≤ j := gmin j (mem_filter.2 ⟨mem_Icc.2 (by omega), j2⟩)
    have j4 : 2 * d * j ≤ 2 * d * i := by omega
    have j5 := le_of_mul_le_mul_left j4 hd2
    have : j ≠ i := fun h => hw2 (h ▸ hx5)
    omega
  have kS : ((vnKS U a b f d (a + σ)).card : ℤ) ≤ (U'.filter fun i => i < h).card := by
    refine Int.ofNat_le.2 ((card_le_card (t := (U'.filter fun i => i < h).image fun i => a + σ + 2 * d * i) fun x hx => ?_).trans card_image_le)
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hx4, hx5, w, hw, hw1, hw2⟩ := mem_filter.1 hx1
    have hx4 := mem_Icc.1 hx4
    have hw := mem_Icc.1 hw
    obtain ⟨i, i0, i1, rfl⟩ := nomer x hx4.1 hx4.2 hx2
    obtain ⟨j, j0, j1, rfl⟩ := nomer w (by omega) hw.2 (by
      have := dvd_add hx2 (Int.dvd_of_emod_eq_zero hw1)
      rwa [show a + σ + 2 * d * i - (a + σ) + (w - (a + σ + 2 * d * i)) = w - (a + σ) by ring] at this)
    refine mem_image.2 ⟨i, mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨i0, i1⟩, hx5⟩, ?_⟩, rfl⟩
    have j2 : j ∉ U' := fun h => hw2 (mem_filter.1 h).2
    have j3 : j ≤ h := hmax j (mem_filter.2 ⟨mem_Icc.2 (by omega), j2⟩)
    have j4 : 2 * d * i ≤ 2 * d * j := by omega
    have j5 := le_of_mul_le_mul_left j4 hd2
    have : j ≠ i := fun h => hw2 (h ▸ hx5)
    omega
  -- края: разность правее h или сумма левее g стоит своей потери на строке f+d
  have kraj_V : ∀ u, h ≤ u → 0 ≤ u → ∑ i ∈ Ico u n, ind V' i ≤ ∑ i ∈ Ico u n, B i := fun u u0 _ => sum_le_sum fun i hi => by
    have hi := mem_Ico.1 hi
    simp only [hB]; rw [iv (vse_U (i + 1) (by omega) (by omega))]
    have := i01 O' (2 * i + 1); omega
  have kraj_U : ∀ u, u ≤ g → ∑ i ∈ Ico 0 u, ind U' (i + 1) ≤ ∑ i ∈ Ico 0 u, B i := fun u u0 => sum_le_sum fun i hi => by
    have hi := mem_Ico.1 hi
    simp only [hB]; rw [iv (vse_V i hi.1 (by omega))]
    have := i01 O' (2 * i + 1); omega
  have cnt : ∀ (W : Finset ℤ) (u v : ℤ), ((W.filter fun i => u ≤ i ∧ i < v).card : ℤ) = ∑ i ∈ Ico u v, ind W i := fun W u v => by
    have e : W.filter (fun x => u ≤ x ∧ x < v) = (Ico u v).filter (· ∈ W) := by
      ext x; simp only [mem_filter, mem_Ico]; tauto
    rw [e, card_filter]; push_cast; rfl
  have sdv : ∀ u, ∑ i ∈ Ico 0 u, ind U' (i + 1) = ∑ i ∈ Ico 1 (u + 1), ind U' i := fun u => by
    rw [← sum_image (s := Ico 0 u) (g := fun i => i + 1) (f := fun i => ind U' i) fun _ _ _ _ h => add_left_injective 1 h]
    congr 1; ext z; simp only [mem_image, mem_Ico]
    exact ⟨fun ⟨w, hw, e⟩ => by omega, fun hz => ⟨z - 1, by omega, by omega⟩⟩
  have skl : ∀ (φ : ℤ → ℤ) {u v w : ℤ}, u ≤ v → v ≤ w → ∑ i ∈ Ico u v, φ i + ∑ i ∈ Ico v w, φ i = ∑ i ∈ Ico u w, φ i := fun φ u v w h1 h2 => by
    rw [← sum_union (disjoint_left.2 fun x p q => by have := mem_Ico.1 p; have := mem_Ico.1 q; omega)]
    congr 1; ext x; simp only [mem_union, mem_Ico]; omega
  have itog : ∀ Kv Ko : ℤ, 0 ≤ Ko → q * Kv ≤ p * (L + L' - Ko) → q * (Kv + Ko) ≤ p * (L + L') := fun Kv Ko h1 h2 => by
    have := mul_le_mul_of_nonneg_right hqp h1
    rw [mul_add]; linarith
  have SA : 0 ≤ ∑ i ∈ Icc 0 n, A i := sum_nonneg fun i hi => Age i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2
  rcases lt_or_ge g h with hgh | hgh
  · -- блок от g до h
    have b0 := hbl g h g3.1 h3.2 hgh g4 h4
    have c1 : ((V'.filter fun i => g < i).card : ℤ) ≤ kol V' g h + ∑ i ∈ Ico h n, ind V' i + 1 := by
      have e : (V'.filter fun i => g < i) ⊆ insert n ((V'.filter fun z => g < z ∧ z < h) ∪ V'.filter fun i => h ≤ i ∧ i < n) := fun i hi => by
        obtain ⟨i1, i2⟩ := mem_filter.1 hi
        have := mem_Icc.1 (mem_filter.1 i1).1
        simp only [mem_insert, mem_union, mem_filter, i1, true_and]; omega
      have e1 := (card_le_card e).trans (card_insert_le _ _)
      have e2 := card_union_le (V'.filter fun z => g < z ∧ z < h) (V'.filter fun i => h ≤ i ∧ i < n)
      rw [← cnt]; unfold kol; omega
    have c2 : ((U'.filter fun i => i < h).card : ℤ) ≤ kol U' g h + ∑ i ∈ Ico 1 (g + 1), ind U' i + 1 := by
      have e : (U'.filter fun i => i < h) ⊆ insert 0 ((U'.filter fun z => g < z ∧ z < h) ∪ U'.filter fun i => 1 ≤ i ∧ i < g + 1) := fun i hi => by
        obtain ⟨i1, i2⟩ := mem_filter.1 hi
        have := mem_Icc.1 (mem_filter.1 i1).1
        simp only [mem_insert, mem_union, mem_filter, i1, true_and]; omega
      have e1 := (card_le_card e).trans (card_insert_le _ _)
      have e2 := card_union_le (U'.filter fun z => g < z ∧ z < h) (U'.filter fun i => 1 ≤ i ∧ i < g + 1)
      rw [← cnt]; unfold kol; omega
    -- потери блока на двух строках
    have hLb : Lb V' U' O' g h = ∑ i ∈ Ioo g h, A i + ∑ i ∈ Ico g h, B i := by
      have s1 : ∀ W : Finset ℤ, kol W g h = ∑ i ∈ Ioo g h, ind W i := fun W => by
        unfold kol
        have e : W.filter (fun x => g < x ∧ x < h) = (Ioo g h).filter (· ∈ W) := by
          ext x; simp only [mem_filter, mem_Ioo]; tauto
        rw [e, card_filter]; push_cast; rfl
      have s2 : ∑ i ∈ Ico g h, ind V' i = ∑ i ∈ Ioo g h, ind V' i := by
        have : Ico g h = insert g (Ioo g h) := by ext x; simp only [mem_insert, mem_Ico, mem_Ioo]; omega
        rw [this, sum_insert (by simp), iz g4, zero_add]
      have s3 : ∑ i ∈ Ico g h, ind U' (i + 1) = ∑ i ∈ Ioo g h, ind U' i := by
        rw [← sum_image (s := Ico g h) (g := fun i => i + 1) (f := fun i => ind U' i) fun _ _ _ _ h => add_left_injective 1 h]
        have : (Ico g h).image (fun i => i + 1) = insert h (Ioo g h) := by
          ext z; simp only [mem_image, mem_insert, mem_Ico, mem_Ioo]
          exact ⟨fun ⟨w, hw, e⟩ => by omega, fun hz => ⟨z - 1, by omega, by omega⟩⟩
        rw [this, sum_insert (by simp), iz h4, zero_add]
      have s4 : kol O' (2 * g) (2 * h) = ∑ i ∈ Ioo g h, ind O' (2 * i) + ∑ i ∈ Ico g h, ind O' (2 * i + 1) := by
        have e0 : kol O' (2 * g) (2 * h) = ∑ i ∈ Ioo (2 * g) (2 * h), ind O' i := by
          unfold kol
          have e : O'.filter (fun x => 2 * g < x ∧ x < 2 * h) = (Ioo (2 * g) (2 * h)).filter (· ∈ O') := by
            ext x; simp only [mem_filter, mem_Ioo]; tauto
          rw [e, card_filter]; push_cast; rfl
        have e1 : Ioo (2 * g) (2 * h) = ((Ioo g h).image fun i => 2 * i) ∪ (Ico g h).image fun i => 2 * i + 1 := by
          ext z; simp only [mem_union, mem_image, mem_Ioo, mem_Ico]
          constructor
          · intro hz
            rcases Int.emod_two_eq_zero_or_one z with r | r
            · exact Or.inl ⟨z / 2, by omega, by omega⟩
            · exact Or.inr ⟨z / 2, by omega, by omega⟩
          · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega
        rw [e0, e1, sum_union (disjoint_left.2 fun z p q => by
          obtain ⟨i, _, rfl⟩ := mem_image.1 p
          obtain ⟨j, _, e⟩ := mem_image.1 q
          omega), sum_image fun _ _ _ _ h => by simpa using h, sum_image fun _ _ _ _ h => by simpa using h]
      have n1 : ∑ i ∈ Ioo g h, (1 : ℤ) = h - g - 1 := by rw [sum_const, Int.card_Ioo, nsmul_eq_mul, mul_one]; omega
      have n2 : ∑ i ∈ Ico g h, (1 : ℤ) = h - g := by rw [sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]; omega
      simp only [hA, hB, sum_add_distrib, sum_sub_distrib]
      unfold Lb Kb
      rw [s1 V', s1 U', s2, s3, s4, n1, n2]; ring
    have t1 : ∑ i ∈ Ioo g h, A i ≤ ∑ i ∈ Icc 0 n, A i := sum_le_sum_of_subset_of_nonneg
      (fun i hi => by have := mem_Ioo.1 hi; exact mem_Icc.2 (by omega)) fun i hi _ => Age i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2
    have t2 := skl B (u := 0) (v := g) (w := h) g3.1 hgh.le
    have t3 := skl B (u := 0) (v := h) (w := n) (by omega) h3.2
    have k1 := kraj_V h le_rfl (by omega)
    have k2 := kraj_U g le_rfl
    rw [sdv] at k2
    set Ko := ∑ i ∈ Ico h n, ind V' i + ∑ i ∈ Ico 1 (g + 1), ind U' i with hKo
    have Ko0 : 0 ≤ Ko := add_nonneg (sum_nonneg fun i _ => (i01 V' i).1) (sum_nonneg fun i _ => (i01 U' i).1)
    have hLL : Lb V' U' O' g h ≤ L + L' - Ko := by rw [hLb]; omega
    have h5 : q * (Kb V' U' g h + Ko) ≤ p * (L + L') := itog _ _ Ko0 (by
      rcases b0 with b0 | b0
      · exact b0.trans (mul_le_mul_of_nonneg_left hLL hp.le)
      · omega)
    have h6 := mul_le_mul_of_nonneg_left (show ((vnK V a b f d (a + σ)).card : ℤ) + (vnKS U a b f d (a + σ)).card ≤ Kb V' U' g h + Ko + 2 by
      unfold Kb; omega) hq
    linarith
  · -- блока нет: все внутренние места у краёв
    have c1 : ((V'.filter fun i => g < i).card : ℤ) ≤ ∑ i ∈ Ico (min (g + 1) n) n, ind V' i + 1 := by
      have e : (V'.filter fun i => g < i) ⊆ insert n (V'.filter fun i => min (g + 1) n ≤ i ∧ i < n) := fun i hi => by
        obtain ⟨i1, i2⟩ := mem_filter.1 hi
        have := mem_Icc.1 (mem_filter.1 i1).1
        simp only [mem_insert, mem_filter, i1, true_and]; omega
      have e1 := (card_le_card e).trans (card_insert_le _ _)
      rw [← cnt]; omega
    have c2 : ((U'.filter fun i => i < h).card : ℤ) ≤ ∑ i ∈ Ico 1 (max (h - 1) 0 + 1), ind U' i + 1 := by
      have e : (U'.filter fun i => i < h) ⊆ insert 0 (U'.filter fun i => 1 ≤ i ∧ i < max (h - 1) 0 + 1) := fun i hi => by
        obtain ⟨i1, i2⟩ := mem_filter.1 hi
        have := mem_Icc.1 (mem_filter.1 i1).1
        simp only [mem_insert, mem_filter, i1, true_and]; omega
      have e1 := (card_le_card e).trans (card_insert_le _ _)
      rw [← cnt]; omega
    have k1 := kraj_V (min (g + 1) n) (by omega) (by omega)
    have k2 := kraj_U (max (h - 1) 0) (by omega)
    rw [sdv] at k2
    have t1 := skl B (u := 0) (v := max (h - 1) 0) (w := min (g + 1) n) (by omega) (by omega)
    have t2 := skl B (u := 0) (v := min (g + 1) n) (w := n) (by omega) (by omega)
    have t3 : 0 ≤ ∑ i ∈ Ico (max (h - 1) 0) (min (g + 1) n), B i := sum_nonneg fun i hi => by
      have := mem_Ico.1 hi; exact Bge i (by omega) (by omega)
    set Ko := ∑ i ∈ Ico (min (g + 1) n) n, ind V' i + ∑ i ∈ Ico 1 (max (h - 1) 0 + 1), ind U' i with hKo
    have Ko0 : 0 ≤ Ko := add_nonneg (sum_nonneg fun i _ => (i01 V' i).1) (sum_nonneg fun i _ => (i01 U' i).1)
    have h5 : q * (0 + Ko) ≤ p * (L + L') := itog 0 Ko Ko0 (by rw [mul_zero]; exact mul_nonneg hp.le (by omega))
    have h6 := mul_le_mul_of_nonneg_left (show ((vnK V a b f d (a + σ)).card : ℤ) + (vnKS U a b f d (a + σ)).card ≤ 0 + Ko + 2 by omega) hq
    linarith

/-! ## Сложение по классам (повторено из `Trojka12b.lean`) -/

private lemma ostatok (x m r₀ : ℤ) (hm : 1 ≤ m) : (x - r₀) % m ∈ Ico 0 m ∧ m ∣ x - (r₀ + (x - r₀) % m) :=
  ⟨mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
    ⟨(x - r₀) / m, by have := Int.mul_ediv_add_emod (x - r₀) m; linarith⟩⟩

private lemma odin_ostatok {x m r₀ σ : ℤ} (hσ : σ ∈ Ico 0 m) (h : m ∣ x - (r₀ + σ)) : (x - r₀) % m = σ := by
  have hσ := mem_Ico.1 hσ
  rw [← Int.emod_eq_of_lt hσ.1 hσ.2]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by rwa [show x - r₀ - σ = x - (r₀ + σ) by ring]))

/-- Классы из набора `R` разбивают свою часть множества. -/
private lemma po_klassam (A : Finset ℤ) {m : ℤ} (hm : 1 ≤ m) (r₀ : ℤ) {R : Finset ℤ} (hR : R ⊆ Ico 0 m) (g : ℤ → ℤ) :
    ∑ σ ∈ R, ∑ x ∈ A.filter (fun x => m ∣ x - (r₀ + σ)), g x = ∑ x ∈ A.filter (fun x => (x - r₀) % m ∈ R), g x := by
  rw [← sum_fiberwise_of_maps_to (s := A.filter fun x => (x - r₀) % m ∈ R) (t := R) (g := fun x => (x - r₀) % m)
    fun x hx => (mem_filter.1 hx).2]
  refine sum_congr rfl fun σ hσ => sum_congr ?_ fun _ _ => rfl
  ext x; simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := odin_ostatok (hR hσ) h2
    exact ⟨⟨h1, h3 ▸ hσ⟩, h3⟩
  · rintro ⟨⟨h1, _⟩, h3⟩
    have := (ostatok x m r₀ hm).2
    rw [h3] at this
    exact ⟨h1, this⟩

private lemma card_po_klassam (A : Finset ℤ) {m : ℤ} (hm : 1 ≤ m) (r₀ : ℤ) {R : Finset ℤ} (hR : R ⊆ Ico 0 m) :
    ∑ σ ∈ R, ((A.filter fun x => m ∣ x - (r₀ + σ)).card : ℤ) = (A.filter fun x => (x - r₀) % m ∈ R).card := by
  have h := po_klassam A hm r₀ hR fun _ => 1
  simpa using h

/-! ## Двусторонний счёт -/

/-- На одном классе столбцов разностей и сумм вместе столько, сколько свободных столбцов и потерь. -/
theorem klass_ravenstvo {E U V : Finset ℤ} {a b : ℤ} (hE : ∀ x ∈ E, a ≤ x ∧ x ≤ b) (f d r : ℤ) :
    ((E.filter fun x => 2 * d ∣ x - r).card : ℤ) + potK E U V a b f (2 * d) r =
      ((hvRaz V a b f d).filter fun x => 2 * d ∣ x - r).card + ((hvSum U a b f d).filter fun x => 2 * d ∣ x - r).card
        + ((vnK V a b f d r).card + (vnKS U a b f d r).card) := by
  have h2 : potK E U V a b f (2 * d) r = (((mestaSum U a b f).filter fun x => 2 * d ∣ x - r).card : ℤ)
      + ((mestaRaz V a b f).filter fun x => 2 * d ∣ x - r).card - (E.filter fun x => 2 * d ∣ x - r).card := by
    unfold potK otkl
    rw [sum_sub_distrib, sum_add_distrib]
    have e : ∀ (A : Finset ℤ) (φ : ℤ → ℤ) (B : Finset ℤ), (∀ x, x ∈ B ↔ x ∈ Icc a b ∧ 2 * d ∣ x - r ∧ φ x ∈ A) →
        ∑ x ∈ (Icc a b).filter (fun x => 2 * d ∣ x - r), ind A (φ x) = B.card := fun A φ B hB => by
      have : B = ((Icc a b).filter fun x => 2 * d ∣ x - r).filter fun x => φ x ∈ A := by
        ext x; rw [hB, mem_filter, mem_filter, and_assoc]
      rw [this, card_filter]; push_cast; rfl
    rw [e U (fun x => x + f) ((mestaSum U a b f).filter fun x => 2 * d ∣ x - r) fun x => by
        simp only [mestaSum, mem_filter]; tauto,
      e V (fun x => f - x) ((mestaRaz V a b f).filter fun x => 2 * d ∣ x - r) fun x => by
        simp only [mestaRaz, mem_filter]; tauto,
      e E (fun x => x) (E.filter fun x => 2 * d ∣ x - r) fun x => by
        rw [mem_filter, mem_Icc]; exact ⟨fun h => ⟨hE x h.1, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩]
  have raz : ∀ A B : Finset ℤ, B ⊆ A → (A.filter fun x => 2 * d ∣ x - r).card =
      ((A \ B).filter fun x => 2 * d ∣ x - r).card + (B.filter fun x => 2 * d ∣ x - r).card := fun A B h => by
    rw [← card_union_of_disjoint (disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 (mem_filter.1 h1).1).2 (mem_filter.1 h2).1),
      ← filter_union, sdiff_union_of_subset h]
  have r1 := raz (mestaRaz V a b f) (vnutr V a b f d) (filter_subset _ _)
  have r2 := raz (mestaSum U a b f) (vnutrSum U a b f d) fun x hx => by
    obtain ⟨e1, e2, _⟩ := mem_filter.1 hx; exact mem_filter.2 ⟨e1, e2⟩
  rw [h2, r1, r2]
  unfold hvRaz hvSum vnK vnKS
  push_cast; ring

/-- **Двусторонний счёт, сильный вид.** Свободных столбцов из классов `R` не больше, чем мест в хвостах этих классов, плюс
(ρ-1)L + ρL' + 4d. -/
theorem trojka_schet_sil {E F U V : Finset ℤ} {a b f d p q ℓ : ℤ} {R : Finset ℤ} (hN : Nakryto E F U V) (hE : ∀ x ∈ E, a ≤ x ∧ x ≤ b)
    (hd : 1 ≤ d) (hf : f ∈ F) (hfd : f + d ∈ F) (hq : 0 ≤ q) (hqp : q ≤ p) (hp : 0 < p) (hR : R ⊆ Ico 0 (2 * d))
    (hℓ : potStr E U V a b f + potStr E U V a b (f + d) ≤ ℓ) (hρ : CenaSil F f d p q ℓ) :
    q * (E.filter fun x => (x - a) % (2 * d) ∈ R).card ≤
      q * (((hvRaz V a b f d).filter fun x => (x - a) % (2 * d) ∈ R).card + ((hvSum U a b f d).filter fun x => (x - a) % (2 * d) ∈ R).card)
      + (p - q) * potStr E U V a b f + p * potStr E U V a b (f + d) + 4 * (q * d) := by
  have hm : 1 ≤ 2 * d := by omega
  have h : ∑ σ ∈ R, q * ((E.filter fun x => 2 * d ∣ x - (a + σ)).card : ℤ) ≤ ∑ σ ∈ R,
      (q * (((hvRaz V a b f d).filter fun x => 2 * d ∣ x - (a + σ)).card + ((hvSum U a b f d).filter fun x => 2 * d ∣ x - (a + σ)).card)
        + ((p - q) * potK E U V a b f (2 * d) (a + σ) + p * potK E U V a b (f + d) (2 * d) (a + σ + d)) + 2 * q) := sum_le_sum fun σ hσ => by
    have hσ' := mem_Ico.1 (hR hσ)
    have h1 := kuski_serediny hN hd hf hfd hq hqp hp hσ'.1 hσ'.2
      ((add_le_add (potK_le hN hf a b (2 * d) (a + σ)) (potK_le hN hfd a b (2 * d) (a + σ + d))).trans hℓ) hρ
    have h2 := klass_ravenstvo (U := U) (V := V) hE f d (a + σ)
    have h3 : ((E.filter fun x => 2 * d ∣ x - (a + σ)).card : ℤ) =
        ((hvRaz V a b f d).filter fun x => 2 * d ∣ x - (a + σ)).card + ((hvSum U a b f d).filter fun x => 2 * d ∣ x - (a + σ)).card
        + ((vnK V a b f d (a + σ)).card + (vnKS U a b f d (a + σ)).card) - potK E U V a b f (2 * d) (a + σ) := by linarith
    rw [h3]; linarith
  rw [← mul_sum, card_po_klassam E hm a hR, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib,
    card_po_klassam _ hm a hR, card_po_klassam _ hm a hR, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at h
  have e1 : ∑ σ ∈ R, potK E U V a b f (2 * d) (a + σ) ≤ potStr E U V a b f := by
    have := po_klassam (Icc a b) hm a hR (otkl E U V f)
    refine (le_of_eq this).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => otkl_ge hN hf x)
  have e2 : ∑ σ ∈ R, potK E U V a b (f + d) (2 * d) (a + σ + d) ≤ potStr E U V a b (f + d) := by
    have h1 := po_klassam (Icc a b) hm (a + d) hR (otkl E U V (f + d))
    refine (le_of_eq ((sum_congr rfl fun σ _ => ?_).trans h1)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => otkl_ge hN hfd x)
    rw [show a + σ + d = a + d + σ by ring]; rfl
  have cR := card_le_card hR
  rw [Int.card_Ico] at cR
  have k3 := mul_le_mul_of_nonneg_right (show (R.card : ℤ) ≤ 2 * d by omega) (show 0 ≤ 2 * q by omega)
  have k4 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ p - q by omega)
  have k5 := mul_le_mul_of_nonneg_left e2 hp.le
  linarith

/-! ## Теорема 12 -/

/-- **Теорема 12, самый сильный вид.** Обозначения как в `trojka12_zhivye`; ρ = p/q равно 1 или не меньше 2 (`CenaSil`).
Если нарушитель, то q(2k - M) ≤ q(2i-α-β+8) + (p-q)(8+2(i-α-β)) + p(8+2(i'-α'-β')) + 4qd. -/
theorem trojka12_sil {k : ℕ} {E F U V : Finset ℤ} {a b c t f d p q i i' α β α' β' M : ℤ} {R : Finset ℤ}
    (N : Nabor k E F U V a b c t) (hk : 31 ≤ k) (hd : 1 ≤ d) (hf : f ∈ F) (hfd : f + d ∈ F) (hft : f + d < t) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hp : 0 < p) (hi : ((F.filter (· < f)).card : ℤ) ≤ i) (hi' : ((F.filter (· < f + d)).card : ℤ) ≤ i')
    (hα : α ≤ (U.filter fun u => a + c < u ∧ u < a + f).card) (hβ : β ≤ (V.filter fun v => c - b < v ∧ v < f - b).card)
    (hα' : α' ≤ (U.filter fun u => a + c < u ∧ u < a + (f + d)).card)
    (hβ' : β' ≤ (V.filter fun v => c - b < v ∧ v < f + d - b).card)
    (hρ : CenaSil F f d p q (16 + 2 * (i - α - β) + 2 * (i' - α' - β'))) (hR : R ⊆ Ico 0 (2 * d))
    (hob : ∀ σ ∈ R, 9 ≤ ((Ioo c f).filter fun z => z ∉ F ∧ 2 * d ∣ z - (f - σ)).card ∧
      9 ≤ ((Ioo c f).filter fun z => z ∉ F ∧ 2 * d ∣ z - (f - (b - a) + σ)).card)
    (hM : ((E.filter fun x => ¬ (x - a) % (2 * d) ∈ R).card : ℤ) ≤ M) :
    q * (2 * k - M) ≤ q * (2 * i - α - β + 8) + (p - q) * (8 + 2 * (i - α - β)) + p * (8 + 2 * (i' - α' - β')) + 4 * (q * d) := by
  have hN := N.lin.nakryto
  have hz := (zapas_linii N.lin (by omega)).2
  have w1 := card_le_card fun x hx => mem_Icc.2 (N.kE.mezhdu x hx)
  have r1 := N.lin.razA
  rw [Int.card_Icc] at w1
  have pusto : ∀ x y, DyryStolbtsa F U V x y t ∅ := fun x y z hz => absurd hz (notMem_empty z)
  have l1 := poteri_stroki hN N.kE N.kF (by omega) hf (by omega) (pusto a f) (pusto b f)
  have l2 := poteri_stroki hN N.kE N.kF (by omega) hfd hft (pusto a _) (pusto b _)
  rw [card_empty] at l1 l2
  push_cast at l1 l2
  have mi : ∀ y, ((U.filter fun u => a + c < u ∧ u < a + y).card : ℤ) + (V.filter fun v => c - b < v ∧ v < y - b).card ≤ mimo U V a b y t :=
    fun y => by
      unfold mimo
      exact add_le_add (Int.ofNat_le.2 (card_le_card fun u hu => by
        have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, Or.inl this.2.2⟩)) (Int.ofNat_le.2 (card_le_card fun v hv => by
        have := mem_filter.1 hv; exact mem_filter.2 ⟨this.1, Or.inl this.2.2⟩))
  have m1 := mi f
  have m2 := mi (f + d)
  have h1 := trojka_schet_sil hN N.kE.mezhdu hd hf hfd hq hqp hp hR (by omega) hρ
  have h2 := hvosty_malo (X₁ := (hvRaz V a b f d).filter fun x => (x - a) % (2 * d) ∈ R)
    (X₂ := (hvSum U a b f d).filter fun x => (x - a) % (2 * d) ∈ R) N hk hf ((filter_subset _ _).trans sdiff_subset)
    ((filter_subset _ _).trans sdiff_subset) (hvosty_oborvany (d := d) N hk hf hob)
  have h0 := card_filter_add_card_filter_not (s := E) fun x => (x - a) % (2 * d) ∈ R
  have h3 := mul_le_mul_of_nonneg_left (show 2 * (k : ℤ) - M ≤ (E.filter fun x => (x - a) % (2 * d) ∈ R).card by omega) hq
  have h4 := mul_le_mul_of_nonneg_left (show (((hvRaz V a b f d).filter fun x => (x - a) % (2 * d) ∈ R).card : ℤ) +
    ((hvSum U a b f d).filter fun x => (x - a) % (2 * d) ∈ R).card ≤ 2 * i - α - β + 8 by omega) hq
  have h5 := mul_le_mul_of_nonneg_left (show potStr E U V a b f ≤ 8 + 2 * (i - α - β) by omega) (show 0 ≤ p - q by omega)
  have h6 := mul_le_mul_of_nonneg_left (show potStr E U V a b (f + d) ≤ 8 + 2 * (i' - α' - β') by omega) hp.le
  linarith

/-! ## Доска, любой край -/

/-- **Теорема 12 для доски, самый сильный вид.** Нарушитель, k ≥ 587, любой край, линии нумеруются от крайней свободной.
Линии y и y+d свободны, перед y не больше i свободных, перед y+d не больше i'. Пусть ρ = p/q и верно одно из двух:
* ρ ≥ 2, и если среди y+jd, 2 ≤ j ≤ N+1, свободно не больше 16+2i+2i', то N ≤ ρ·(их число);
* ρ = 1, и линии y+jd свободны при всех j от 0 до 35+4i+4i'.
В каждом классе по модулю 2d между 0 и y занято не меньше девяти. Тогда неверно, что
2k > 2i + 8 + (ρ-1)(8+2i) + ρ(8+2i') + 4d (здесь умножено на q).
English: the strongest form of the "three empty lines after a gap" theorem; for n ≥ 2349 about 293/ρ empty lines are allowed
before the progression, where 1/ρ is its density. No unproved hypotheses. -/
theorem net_trojki_sil (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (A : Finset ℤ)
    (hA : A = svobStroki k C ∨ A = svobStolbtsy k C) (σ a : ℤ) (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ A)
    (ha' : ∀ x ∈ A, 0 ≤ σ * (x - a)) (y d p q i i' : ℤ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hqp : q ≤ p) (h0 : a + σ * y ∈ A)
    (h1 : a + σ * (y + d) ∈ A) (hi : ((A.filter fun x => σ * (x - a) < y).card : ℤ) ≤ i)
    (hi' : ((A.filter fun x => σ * (x - a) < y + d).card : ℤ) ≤ i')
    (hρ : (2 * q ≤ p ∧ ∀ N : ℤ, 1 ≤ N → (((Icc 2 (N + 1)).filter fun j => a + σ * (y + j * d) ∈ A).card : ℤ) ≤ 16 + 2 * i + 2 * i' →
      q * N ≤ p * ((Icc 2 (N + 1)).filter fun j => a + σ * (y + j * d) ∈ A).card) ∨
      (p = q ∧ ∀ j : ℤ, 0 ≤ j → j ≤ 35 + 4 * i + 4 * i' → a + σ * (y + j * d) ∈ A))
    (hob : ∀ r : ℤ, 9 ≤ ((Ioo 0 y).filter fun z => a + σ * z ∉ A ∧ 2 * d ∣ z - r).card)
    (h : q * (2 * i + 8) + (p - q) * (8 + 2 * i) + p * (8 + 2 * i') + 4 * (q * d) < q * (2 * k)) : False := by
  obtain ⟨E, F, U, V, a₀, b, c, t, N, g1, g2⟩ := kraj_est hk hC hA hσ ha ha'
  have i0 : 0 ≤ i := (Int.natCast_nonneg _).trans hi
  have i0' : 0 ≤ i' := (Int.natCast_nonneg _).trans hi'
  have e : ∀ j, c + y + j * d ∈ F ↔ a + σ * (y + j * d) ∈ A := fun j => by rw [add_assoc]; exact g1 _
  have hρ' : CenaSil F (c + y) d p q (16 + 2 * (i - 0 - 0) + 2 * (i' - 0 - 0)) := by
    rcases hρ with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · refine Or.inl ⟨h2, fun M h4 h5 => ?_⟩
      unfold cena at h5 ⊢
      simp only [e] at h5 ⊢
      exact h3 M h4 (by omega)
    · exact Or.inr ⟨h2, fun j h4 h5 => (e j).2 (h3 j h4 (by omega))⟩
  have f2 : c + y + 2 * d ∈ F := by
    rcases hρ' with ⟨_, h3⟩ | ⟨_, h3⟩
    · by_contra hc
      have h2 := h3 1 le_rfl
      have h4 : cena F (c + y) d 1 = 0 := by
        unfold cena
        rw [show (1 : ℤ) + 1 = 2 by norm_num, Icc_self, filter_singleton, ite_eq_right hc]; rfl
      rw [h4] at h2
      have := h2 (by omega)
      omega
    · exact h3 2 (by norm_num) (by omega)
  have ft := (N.nab.kF.mezhdu _ f2).2
  have hob' : ∀ r : ℤ, 9 ≤ ((Ioo c (c + y)).filter fun z => z ∉ F ∧ 2 * d ∣ z - r).card := fun r => by
    refine (hob (r - c)).trans (card_le_card_of_injOn (fun z => c + z) (fun z hz => ?_) fun _ _ _ _ h => add_right_injective c h)
    obtain ⟨z1, z2, z3⟩ := mem_filter.1 (mem_coe.1 hz)
    have z1 := mem_Ioo.1 z1
    exact mem_coe.2 (mem_filter.2 ⟨mem_Ioo.2 (by dsimp only; omega), fun h => z2 ((g1 z).1 h), by
      rwa [show c + z - r = z - (r - c) by ring]⟩)
  have := trojka12_sil (α := 0) (β := 0) (α' := 0) (β' := 0) (M := 0) (R := Ico 0 (2 * d)) N.nab (by omega) hd ((g1 y).2 h0)
    (by rw [add_assoc]; exact (g1 _).2 h1) (by omega) (by omega) hqp (by omega) (by rw [g2]; exact hi) (by rw [add_assoc, g2]; exact hi')
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) hρ' subset_rfl
    (fun σ _ => ⟨hob' _, hob' _⟩) (by
      rw [filter_eq_empty_iff.2 fun x _ h => h (mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩)]; simp)
  simp only [sub_zero] at this
  omega

/-- **Сплошная решётка после промежутка, сильный вид.** Нарушитель, k ≥ 587, любой край, d ≥ 1. Где-то между 0 и y есть 18d
занятых линий подряд. Тогда не могут быть свободны все линии y+jd, 0 ≤ j ≤ 35+4i+4i', где перед y не больше i свободных линий,
перед y+d не больше i', и i + i' + 8 + 2d < k. Если между y и y+d свободных нет, при k = 587 и d = 1 это i до 287. -/
theorem net_reshetki_sil (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (A : Finset ℤ)
    (hA : A = svobStroki k C ∨ A = svobStolbtsy k C) (σ a : ℤ) (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ A)
    (ha' : ∀ x ∈ A, 0 ≤ σ * (x - a)) (g y d i i' : ℤ) (hd : 1 ≤ d) (hg : 0 < g) (hgy : g + 18 * d ≤ y)
    (hpr : ∀ z, g ≤ z → z < g + 18 * d → a + σ * z ∉ A) (hi : ((A.filter fun x => σ * (x - a) < y).card : ℤ) ≤ i)
    (hi' : ((A.filter fun x => σ * (x - a) < y + d).card : ℤ) ≤ i')
    (hr : ∀ j : ℤ, 0 ≤ j → j ≤ 35 + 4 * i + 4 * i' → a + σ * (y + j * d) ∈ A) : (k : ℤ) ≤ i + i' + 8 + 2 * d := by
  have i0 : 0 ≤ i := (Int.natCast_nonneg _).trans hi
  have i0' : 0 ≤ i' := (Int.natCast_nonneg _).trans hi'
  by_contra hc
  refine net_trojki_sil k C hk hC A hA σ a hσ ha ha' y d 1 1 i i' hd le_rfl le_rfl (by simpa using hr 0 le_rfl (by omega))
    (by simpa using hr 1 (by norm_num) (by omega)) hi hi' (Or.inr ⟨rfl, hr⟩) (fun r => ?_) (by omega)
  have hd2 : (0 : ℤ) < 2 * d := by omega
  have e0 := Int.emod_nonneg (r - g) hd2.ne'
  have e1 := Int.emod_lt_of_pos (r - g) hd2
  have e2 := Int.mul_ediv_add_emod (r - g) (2 * d)
  have h1 : (Icc (0 : ℤ) 8).card ≤ ((Ioo 0 y).filter fun z => a + σ * z ∉ A ∧ 2 * d ∣ z - r).card := by
    refine card_le_card_of_injOn (fun j => g + (r - g) % (2 * d) + 2 * d * j) (fun j hj => ?_) fun _ _ _ _ h =>
      mul_left_cancel₀ hd2.ne' (add_left_cancel h)
    obtain ⟨j0, j1⟩ := mem_Icc.1 (mem_coe.1 hj)
    have m0 := mul_nonneg hd2.le j0
    have m1 : 2 * d * j ≤ 2 * d * 8 := mul_le_mul_of_nonneg_left j1 hd2.le
    refine mem_coe.2 (mem_filter.2 ⟨mem_Ioo.2 (by dsimp only; omega), hpr _ (by dsimp only; omega) (by dsimp only; omega), ?_⟩)
    exact ⟨j - (r - g) / (2 * d), by dsimp only; linarith⟩
  rwa [Int.card_Icc] at h1

end Granica.Porog
