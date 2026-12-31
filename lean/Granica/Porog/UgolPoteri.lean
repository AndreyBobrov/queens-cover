import Granica.Porog.Osnova2

/-!
# Лемма 13: у угла каждая занятая строка стоит двух потерь (`LemmaUgol`, porog7.md)
-/

namespace Granica.Porog

open Finset

/-! ## Лемма 13 -/

/-- Потеря в свободной от `A × B` точке с занятой суммой или разностью не меньше 1. -/
private lemma poterya_ge_odin {A B S D : Finset ℤ} {x y : ℤ} (hy : y ∉ B)
    (h : x + y ∈ S ∨ y - x ∈ D) : 1 ≤ poterya A B S D (x, y) := by
  have h0 : ind B y = 0 := ite_eq_right hy
  simp only [poterya, h0, mul_zero, sub_zero]
  unfold ind
  rcases h with h | h <;> simp only [h, ite_true] <;> split_ifs <;> norm_num

theorem lemma_ugol (h : KrayChast) : LemmaUgol := by
  intro A B S D a₁ a₂ b₁ b₂ T hN hA hB ha hT hTb hz
  set F := (Icc 1 T).filter fun i => b₁ + i ∉ B with hF
  have hFi : ∀ i ∈ F, 1 ≤ i ∧ i ≤ T ∧ b₁ + i ∉ B := fun i hi => by
    have h1 := mem_filter.1 hi
    have h2 := mem_Icc.1 h1.1
    exact ⟨h2.1, h2.2, h1.2⟩
  -- нижняя сторона, левая и правая точки
  let Q₀ := (Icc a₁ a₂).image fun x => ((x, b₁) : ℤ × ℤ)
  let Q₁ := F.image fun i => ((a₁, b₁ + i) : ℤ × ℤ)
  let Q₂ := F.image fun i => ((a₂, b₁ + i) : ℤ × ℤ)
  have hsub : (Q₀ ∪ Q₁) ∪ Q₂ ⊆ granitsa a₁ a₂ b₁ b₂ := by
    intro P hP
    rcases mem_union.1 hP with hP | hP
    · rcases mem_union.1 hP with hP | hP
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hP
        exact mem_filter.2 ⟨mem_product.2 ⟨hx, mem_Icc.2 ⟨le_refl _, by dsimp only; omega⟩⟩,
          Or.inr (Or.inr (Or.inl rfl))⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hP
        have := hFi i hi
        exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨le_refl _, ha.le⟩,
          mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, Or.inl rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hP
      have := hFi i hi
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨ha.le, le_refl _⟩,
        mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, Or.inr (Or.inl rfl)⟩
  have hd₁ : Disjoint Q₀ Q₁ := by
    refine disjoint_left.2 fun P h0 h1 => ?_
    obtain ⟨x, _, rfl⟩ := mem_image.1 h0
    obtain ⟨i, hi, he⟩ := mem_image.1 h1
    have := hFi i hi
    have he := congrArg Prod.snd he
    dsimp only at he; omega
  have hd₂ : Disjoint (Q₀ ∪ Q₁) Q₂ := by
    refine disjoint_left.2 fun P h0 h1 => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
    have := hFi i hi
    rcases mem_union.1 h0 with h0 | h0
    · obtain ⟨x, _, he⟩ := mem_image.1 h0
      have he := congrArg Prod.snd he
      dsimp only at he; omega
    · obtain ⟨j, _, he⟩ := mem_image.1 h0
      have he := congrArg Prod.fst he
      dsimp only at he; omega
  have hK := (h A B S D a₁ a₂ b₁ b₂ hN hA hB ha (by omega)).2 _ hsub
  rw [sum_union hd₂, sum_union hd₁] at hK
  have h0 : ∑ P ∈ Q₀, poterya A B S D P = ∑ x ∈ Icc a₁ a₂, otkl A S D b₁ x := by
    rw [sum_image fun x _ y _ e => congrArg Prod.fst e]
    refine sum_congr rfl fun x _ => ?_
    have h1 : ind B b₁ = 1 := ite_eq_left hB.levyj
    simp only [poterya, otkl, h1, mul_one]
  have h1 : (F.card : ℤ) ≤ ∑ P ∈ Q₁, poterya A B S D P := by
    rw [sum_image fun x _ y _ e => by have := congrArg Prod.snd e; dsimp only at this; omega,
      card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun i hi => ?_
    have h2 := hFi i hi
    exact_mod_cast poterya_ge_odin h2.2.2 (Or.inr (hz i h2.1 h2.2.1).1)
  have h2 : (F.card : ℤ) ≤ ∑ P ∈ Q₂, poterya A B S D P := by
    rw [sum_image fun x _ y _ e => by have := congrArg Prod.snd e; dsimp only at this; omega,
      card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun i hi => ?_
    have h2 := hFi i hi
    have h3 := (hz i h2.1 h2.2.1).2
    rw [add_assoc] at h3
    exact_mod_cast poterya_ge_odin h2.2.2 (Or.inl h3)
  linarith

end Granica.Porog

#print axioms Granica.Porog.lemma_ugol
