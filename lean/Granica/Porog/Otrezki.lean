import Granica.Porog.Osnova11

/-!
# Куски на прямой (лемма 3 из `dokazatelstva/splosh.md`)

Число из `U` назовём хорошим, если оно не лишнее ни справа, ни слева и лежит в [l, r]. Между двумя хорошими
числами одной чётности пропусков нет: до `q` их не пускает меньшее число, после `q` большее. Поэтому кусок
это всё от наименьшего хорошего числа до наибольшего.
-/

namespace Granica.Porog

open Finset

/-- Все лишние числа: справа, слева и вне [l, r]. -/
private def plohie (U : Finset ℤ) (l p q r : ℤ) : Finset ℤ :=
  lishPravo U l q ∪ lishLevo U p r ∪ U.filter fun u => u < l ∨ r < u

/-- Хорошее число: лежит в [l, r], до `q` вверх и до `p` вниз пропусков нет. -/
private lemma horoshee_iff {U : Finset ℤ} {l p q r u : ℤ} (hu : u ∈ U) :
    u ∉ plohie U l p q r ↔ (l ≤ u ∧ u ≤ r) ∧ (∀ w, u ≤ w → w ≤ q → w % 2 = u % 2 → w ∈ U) ∧
      (∀ w, p ≤ w → w ≤ u → w % 2 = u % 2 → w ∈ U) := by
  simp only [plohie, lishPravo, lishLevo, mem_union, mem_filter, mem_inter, mem_Icc, not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hl : l ≤ u := by by_contra h; exact h3 ⟨hu, by omega⟩
    have hr : u ≤ r := by by_contra h; exact h3 ⟨hu, by omega⟩
    refine ⟨⟨hl, hr⟩, fun w h h' e => ?_, fun w h h' e => ?_⟩
    · by_contra hw
      exact h1 ⟨⟨hu, hl, by omega⟩, w, ⟨h, h'⟩, by omega, hw⟩
    · by_contra hw
      exact h2 ⟨⟨hu, by omega, hr⟩, w, ⟨h, h'⟩, by omega, hw⟩
  · rintro ⟨⟨hl, hr⟩, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨_, w, ⟨h, h'⟩, e, hw⟩
      exact hw (h1 w h h' (by omega))
    · rintro ⟨_, w, ⟨h, h'⟩, e, hw⟩
      exact hw (h2 w h h' (by omega))
    · rintro ⟨_, h⟩
      omega

/-- Кусок для одной чётности: достаточно одного хорошего числа. -/
private lemma odna_chetnost {U : Finset ℤ} {l p q r π : ℤ} (hlp : l ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : ∃ u ∈ U, u % 2 = π ∧ u ∉ plohie U l p q r) :
    ∃ s t : ℤ, s % 2 = π ∧ t % 2 = π ∧ s ≤ t ∧ l ≤ s ∧ t ≤ r ∧
      (∀ u, u % 2 = π → s ≤ u → u ≤ t → u ∈ U) ∧
      (∀ u, u % 2 = π → p ≤ u → u ≤ q → s ≤ u ∧ u ≤ t) ∧
      (∀ u ∈ U, u % 2 = π → u < s ∨ t < u → u ∈ plohie U l p q r) ∧ s ≤ p + 1 ∧ q - 1 ≤ t := by
  classical
  set G := U.filter fun u => u % 2 = π ∧ u ∉ plohie U l p q r with hG
  have hne : G.Nonempty := by
    obtain ⟨u, hu, e, hb⟩ := h
    exact ⟨u, mem_filter.2 ⟨hu, e, hb⟩⟩
  obtain ⟨hsU, hse, hsb⟩ := mem_filter.1 (G.min'_mem hne)
  obtain ⟨htU, hte, htb⟩ := mem_filter.1 (G.max'_mem hne)
  have hst : G.min' hne ≤ G.max' hne := G.min'_le _ (G.max'_mem hne)
  have hmin : ∀ u ∈ G, G.min' hne ≤ u := fun u hu => G.min'_le u hu
  have hmax : ∀ u ∈ G, u ≤ G.max' hne := fun u hu => G.le_max' u hu
  generalize G.min' hne = s at *
  generalize G.max' hne = t at *
  obtain ⟨⟨hs1, hs2⟩, hs3, hs4⟩ := (horoshee_iff hsU).1 hsb
  obtain ⟨⟨ht1, ht2⟩, ht3, ht4⟩ := (horoshee_iff htU).1 htb
  -- от p до q пропусков нет
  have hmid : ∀ w, w % 2 = π → p ≤ w → w ≤ q → w ∈ U := by
    intro w e h1 h2
    rcases le_total s w with h | h
    · exact hs3 w h h2 (by omega)
    · exact hs4 w h1 h (by omega)
  refine ⟨s, t, hse, hte, hst, hs1, ht2, ?_, ?_, ?_, ?_, ?_⟩
  · intro u e h1 h2
    rcases le_total u q with h | h
    · exact hs3 u h1 h (by omega)
    · exact ht4 u (by omega) h2 (by omega)
  · intro u e h1 h2
    have hu := hmid u e h1 h2
    have hg : u ∈ G := mem_filter.2 ⟨hu, e, (horoshee_iff hu).2
      ⟨⟨by omega, by omega⟩, fun w a b c => hmid w (by omega) (by omega) b,
        fun w a b c => hmid w (by omega) a (by omega)⟩⟩
    exact ⟨hmin u hg, hmax u hg⟩
  · intro u hu e h'
    by_contra hb
    have hg : u ∈ G := mem_filter.2 ⟨hu, e, hb⟩
    have := hmin u hg
    have := hmax u hg
    omega
  · -- первое число этой чётности от p тоже хорошее
    by_contra hc
    obtain ⟨w, e, w1, w2⟩ : ∃ w, w % 2 = π ∧ p ≤ w ∧ w ≤ p + 1 := by
      rcases Int.emod_two_eq_zero_or_one (π - p) with h | h
      · exact ⟨p, by omega, by omega, by omega⟩
      · exact ⟨p + 1, by omega, by omega, by omega⟩
    have hu := hs4 w w1 (by omega) (by omega)
    have := hmin w (mem_filter.2 ⟨hu, e, (horoshee_iff hu).2 ⟨⟨by omega, by omega⟩, fun x a b c => ?_,
      fun x a b c => hs4 x a (by omega) (by omega)⟩⟩)
    · omega
    · rcases le_total s x with h | h
      · exact hs3 x h b (by omega)
      · exact hs4 x (by omega) h (by omega)
  · -- последнее число этой чётности до q тоже хорошее
    by_contra hc
    obtain ⟨w, e, w1, w2⟩ : ∃ w, w % 2 = π ∧ q - 1 ≤ w ∧ w ≤ q := by
      rcases Int.emod_two_eq_zero_or_one (π - q) with h | h
      · exact ⟨q, by omega, by omega, by omega⟩
      · exact ⟨q - 1, by omega, by omega, by omega⟩
    have hu := ht3 w (by omega) w2 (by omega)
    have := hmax w (mem_filter.2 ⟨hu, e, (horoshee_iff hu).2 ⟨⟨by omega, by omega⟩,
      fun x a b c => ht3 x (by omega) b (by omega), fun x a b c => ?_⟩⟩)
    · omega
    · rcases le_total x t with h | h
      · exact ht4 x a h (by omega)
      · exact ht3 x h (by omega) (by omega)

/-- **Лемма 3 на прямой.** -/
theorem lemma_otrezki : LemmaOtrezki := by
  classical
  intro U l p q r N hlp hpq hqr hN hmnogo
  have hB : (plohie U l p q r).card ≤ N :=
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)).trans hN
  have hex : ∀ π, π = 0 ∨ π = 1 → ∃ u ∈ U, u % 2 = π ∧ u ∉ plohie U l p q r := by
    intro π hπ
    by_contra hno
    push Not at hno
    have hsub : (U.filter fun u => u % 2 = π) ⊆ plohie U l p q r := fun u hu =>
      hno u (mem_filter.1 hu).1 (mem_filter.1 hu).2
    have := card_le_card hsub
    have := hmnogo π hπ
    omega
  obtain ⟨s₀, t₀, a1, a2, a3, a4, a5, a6, a7, a8, a9, a0⟩ := odna_chetnost hlp hpq hqr (hex 0 (Or.inl rfl))
  obtain ⟨s₁, t₁, b1, b2, b3, b4, b5, b6, b7, b8, b9, b0⟩ := odna_chetnost hlp hpq hqr (hex 1 (Or.inr rfl))
  refine ⟨fun π => if π = 0 then s₀ else s₁, fun π => if π = 0 then t₀ else t₁,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (card_le_card ?_).trans hB⟩
  · rintro π (rfl | rfl)
    exacts [a1, b1]
  · rintro π (rfl | rfl)
    exacts [a2, b2]
  · rintro π (rfl | rfl) <;> simpa
  · rintro π (rfl | rfl) <;> simpa
  · rintro π (rfl | rfl) <;> simpa
  · intro u h1 h2
    rcases Int.emod_two_eq_zero_or_one u with e | e
    · exact a6 u e (by simpa [e] using h1) (by simpa [e] using h2)
    · exact b6 u e (by simpa [e] using h1) (by simpa [e] using h2)
  · intro u h1 h2
    rcases Int.emod_two_eq_zero_or_one u with e | e
    · simpa [e] using a7 u e h1 h2
    · simpa [e] using b7 u e h1 h2
  · rintro π (rfl | rfl)
    exacts [a9, b9]
  · rintro π (rfl | rfl)
    exacts [a0, b0]
  · intro u hu
    obtain ⟨hu, h⟩ := mem_filter.1 hu
    rcases Int.emod_two_eq_zero_or_one u with e | e
    · exact a8 u hu e (by simpa [e] using h)
    · exact b8 u hu e (by simpa [e] using h)

end Granica.Porog

#print axioms Granica.Porog.lemma_otrezki
