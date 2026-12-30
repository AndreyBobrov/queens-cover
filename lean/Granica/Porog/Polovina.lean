import Granica.Porog.Osnova

/-!
# Лемма 5 с постоянной 1/2 (`LemmaPolovina`)

Прямой подсчёт клеток на сторонах прямоугольника, баланс края не нужен.
Левая и верхняя стороны вместе: каждая сумма задевает их не больше одного раза, поэтому
`#{d < c-a} + #{d < t-b} ≤ |V| + g - 1`. Если прямоугольник шире, чем выше, то левая и правая
стороны дают `#{t-b < d < c-a} ≤ |E| - |F| + g - 2`. Для `U` отражаем `x ↦ -x`.
-/

namespace Granica.Porog

open Finset

/-- Клетки одной стороны накрыты суммами из `U'` и разностями из `V'`. -/
lemma storona_schet (S U' V' : Finset ℤ) (f h : ℤ → ℤ) (hf : Function.Injective f)
    (hh : Function.Injective h) (H : ∀ x ∈ S, f x ∈ U' ∨ h x ∈ V') :
    S.card ≤ U'.card + V'.card := by
  have h1 : S ⊆ (S.filter fun x => f x ∈ U') ∪ (S.filter fun x => h x ∈ V') := by
    intro x hx
    rcases H x hx with h | h <;> simp [hx, h]
  have h2 : (S.filter fun x => f x ∈ U').card ≤ U'.card :=
    card_le_card_of_injOn f (fun x hx => (mem_filter.1 hx).2) hf.injOn
  have h3 : (S.filter fun x => h x ∈ V').card ≤ V'.card :=
    card_le_card_of_injOn h (fun x hx => (mem_filter.1 hx).2) hh.injOn
  have h4 := card_le_card h1
  have h5 := card_union_le (S.filter fun x => f x ∈ U') (S.filter fun x => h x ∈ V')
  omega

/-- Числа `≤ z` и `> z` вместе дают всё множество. -/
lemma delenie_le (S : Finset ℤ) (z : ℤ) :
    (S.filter (· ≤ z)).card + (S.filter (z < ·)).card = S.card := by
  rw [← card_filter_add_card_filter_not (s := S) (· ≤ z)]
  simp only [not_le]

/-- Числа `< z` и `≥ z` вместе дают всё множество. -/
lemma delenie_lt (S : Finset ℤ) (z : ℤ) :
    (S.filter (· < z)).card + (S.filter (z ≤ ·)).card = S.card := by
  rw [← card_filter_add_card_filter_not (s := S) (· < z)]
  simp only [not_lt]

/-- Одно число `z` добавляет не больше единицы. -/
lemma le_iz_lt (S : Finset ℤ) (z : ℤ) :
    (S.filter (· ≤ z)).card ≤ (S.filter (· < z)).card + 1 := by
  have h : S.filter (· ≤ z) ⊆ insert z (S.filter (· < z)) := by
    intro x hx
    simp only [mem_filter, mem_insert] at hx ⊢
    rcases eq_or_lt_of_le hx.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hx.1, h⟩
  exact (card_le_card h).trans (card_insert_le _ _)

/-- Счётчик `< z` не убывает по `z`. -/
lemma lt_mono (S : Finset ℤ) {z w : ℤ} (h : z ≤ w) :
    (S.filter (· < z)).card ≤ (S.filter (· < w)).card := by
  apply card_le_card
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

section Storony

variable {E F U V : Finset ℤ} {a b c t : ℤ}

/-- Левая сторона. -/
lemma levaya (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t) :
    F.card ≤ (U.filter (· ≤ a + t)).card + (V.filter (c - a ≤ ·)).card := by
  refine storona_schet F _ _ (fun y => a + y) (fun y => y - a)
    (fun x y h => by simpa using h) (fun x y h => by simpa using h) ?_
  intro y hy
  have h1 := hF.mezhdu y hy
  rcases hN a hE.levyj y hy with h | h
  · exact Or.inl (mem_filter.2 ⟨h, by omega⟩)
  · exact Or.inr (mem_filter.2 ⟨h, by omega⟩)

/-- Правая сторона. -/
lemma pravaya (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t) :
    F.card ≤ (U.filter (b + c ≤ ·)).card + (V.filter (· ≤ t - b)).card := by
  refine storona_schet F _ _ (fun y => b + y) (fun y => y - b)
    (fun x y h => by simpa using h) (fun x y h => by simpa using h) ?_
  intro y hy
  have h1 := hF.mezhdu y hy
  rcases hN b hE.pravyj y hy with h | h
  · exact Or.inl (mem_filter.2 ⟨h, by omega⟩)
  · exact Or.inr (mem_filter.2 ⟨h, by omega⟩)

/-- Верхняя сторона без левого угла. -/
lemma verhnyaya (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t) :
    E.card ≤ (U.filter (a + t < ·)).card + (V.filter (t - b ≤ ·)).card + 1 := by
  have h0 : (E.erase a).card ≤ (U.filter (a + t < ·)).card + (V.filter (t - b ≤ ·)).card := by
    refine storona_schet _ _ _ (fun x => x + t) (fun x => t - x)
      (fun x y h => by simpa using h) (fun x y h => by simpa using h) ?_
    intro x hx
    obtain ⟨hxa, hx⟩ := mem_erase.1 hx
    have h1 := hE.mezhdu x hx
    rcases hN x hx t hF.pravyj with h | h
    · exact Or.inl (mem_filter.2 ⟨h, by omega⟩)
    · exact Or.inr (mem_filter.2 ⟨h, by omega⟩)
  have := card_erase_add_one hE.levyj
  omega

/-- Нижняя сторона без правого угла. -/
lemma nizhnyaya (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t) :
    E.card ≤ (U.filter (· < b + c)).card + (V.filter (· ≤ c - a)).card + 1 := by
  have h0 : (E.erase b).card ≤ (U.filter (· < b + c)).card + (V.filter (· ≤ c - a)).card := by
    refine storona_schet _ _ _ (fun x => x + c) (fun x => c - x)
      (fun x y h => by simpa using h) (fun x y h => by simpa using h) ?_
    intro x hx
    obtain ⟨hxb, hx⟩ := mem_erase.1 hx
    have h1 := hE.mezhdu x hx
    rcases hN x hx c hF.levyj with h | h
    · exact Or.inl (mem_filter.2 ⟨h, by omega⟩)
    · exact Or.inr (mem_filter.2 ⟨h, by omega⟩)
  have := card_erase_add_one hE.pravyj
  omega

/-- Левая и верхняя стороны вместе: `#{d < c-a} + #{d < t-b} ≤ |V| + g - 1`. -/
lemma levo_verh (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t) :
    (V.filter (· < c - a)).card + (V.filter (· < t - b)).card + E.card + F.card
      ≤ U.card + 2 * V.card + 1 := by
  have h1 := levaya hN hE hF
  have h2 := verhnyaya hN hE hF
  have h3 := delenie_le U (a + t)
  have h4 := delenie_lt V (c - a)
  have h5 := delenie_lt V (t - b)
  omega

/-- Запас неотрицателен (годится и для одиночных множеств). -/
lemma zapas_neotr (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t) :
    E.card + F.card ≤ U.card + V.card + 2 := by
  have h1 := levo_verh hN hE hF
  have h2 := pravaya hN hE hF
  have h3 := nizhnyaya hN hE hF
  have h4 := delenie_lt U (b + c)
  have h5 := le_iz_lt V (c - a)
  have h6 := le_iz_lt V (t - b)
  omega

/-- Прямоугольник шире, чем выше: левая и правая стороны не имеют общих диагоналей. -/
lemma levo_pravo (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t)
    (h : t - c < b - a) :
    2 * F.card + (V.filter (· < c - a)).card
      ≤ U.card + V.card + (V.filter (· < t - b)).card + 1 := by
  have h1 := levaya hN hE hF
  have h2 := pravaya hN hE hF
  have h3 := delenie_le U (a + t)
  have h4 := delenie_lt V (c - a)
  have h5 := le_iz_lt V (t - b)
  have h6 : (U.filter (b + c ≤ ·)).card ≤ (U.filter (a + t < ·)).card := by
    apply card_le_card
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩
  omega

/-- Половина для разностей. Одиночные `E` и `F` отдельно разбирать не нужно. -/
lemma polovina_V (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t) :
    2 * ((V.filter (· ≤ c - a)).card : ℤ)
      ≤ V.card + max 0 ((E.card : ℤ) - F.card) + 2 * zapas E F U V + 1 := by
  have h1 := levo_verh hN hE hF
  have h2 := le_iz_lt V (c - a)
  have h3 := zapas_neotr hN hE hF
  unfold zapas
  by_cases h : t - c < b - a
  · have h4 := levo_pravo hN hE hF h
    have h5 := le_max_right (0 : ℤ) ((E.card : ℤ) - F.card)
    omega
  · have h4 := lt_mono V (show c - a ≤ t - b by omega)
    have h5 := le_max_left (0 : ℤ) ((E.card : ℤ) - F.card)
    omega

/-- Отражение `x ↦ -x` меняет `U` и `V` местами. -/
lemma otrazhenie_nakryto (hN : Nakryto E F U V) :
    Nakryto (E.image fun x => -x) F V U := by
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  rcases hN z hz y hy with h | h
  · exact Or.inr (by rwa [show y - -z = z + y by ring])
  · exact Or.inl (by rwa [show -z + y = y - z by ring])

lemma otrazhenie_kraya (hE : Kraya E a b) : Kraya (E.image fun x => -x) (-b) (-a) := by
  refine ⟨mem_image_of_mem _ hE.pravyj, mem_image_of_mem _ hE.levyj, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  have := hE.mezhdu z hz
  omega

end Storony

/-- Лемма 5 с постоянной 1/2, без дополнительных гипотез. -/
theorem lemma_polovina : LemmaPolovina := by
  intro E F U V a b c t hN hE hF
  refine ⟨polovina_V hN hE hF, ?_⟩
  have h := polovina_V (otrazhenie_nakryto hN) (otrazhenie_kraya hE) hF
  have hk : (E.image fun x => -x).card = E.card := card_image_of_injective _ neg_injective
  unfold zapas at h ⊢
  rw [hk, sub_neg_eq_add] at h
  linarith

end Granica.Porog

#print axioms Granica.Porog.lemma_polovina
