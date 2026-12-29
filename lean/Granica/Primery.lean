import Granica.Opredeleniya

/-!
# Примеры: определения не пустые

На доске 17 = 4·4+1 девяти ферзей хватает, и настоящие расстановки всех трёх видов
подходят под определение `SUsloviemO`. Поэтому условие n > 2345 в цели нужно не зря.
-/

namespace Granica

theorem goden {C : Finset Kletka} (h1 : ∀ c ∈ C, 0 ≤ c.1 ∧ c.1 < 17 ∧ 0 ≤ c.2 ∧ c.2 < 17)
    (h2 : ∀ x ∈ Finset.range 17, ∀ y ∈ Finset.range 17, ∃ c ∈ C, (x : ℤ) = c.1 ∨ (y : ℤ) = c.2 ∨
      (y : ℤ) - x = c.2 - c.1 ∨ (x : ℤ) + y = c.1 + c.2) (p q : Fin 2)
    (h3 : ∀ x ∈ Finset.range 17, x % 2 = p.val → ∃ c ∈ C, c.1 = (x : ℤ))
    (h4 : ∀ y ∈ Finset.range 17, y % 2 = q.val → ∃ c ∈ C, c.2 = (y : ℤ)) :
    SUsloviemO (4 * 4 + 1) C := by
  refine ⟨⟨fun c hc => by have := h1 c hc; simp only [NaDoske]; push_cast; omega, ?_⟩, p, q, ?_, ?_⟩
  · rintro ⟨x, y⟩ hz
    simp only [NaDoske] at hz; push_cast at hz
    obtain ⟨c, hc, h⟩ := h2 x.toNat (Finset.mem_range.mpr (by omega)) y.toNat
      (Finset.mem_range.mpr (by omega))
    refine ⟨c, hc, ?_⟩
    simp only [ObshchayaLiniya]
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h
    exact h
  · intro x h0 hx hp
    push_cast at hx
    obtain ⟨c, hc, h⟩ := h3 x.toNat (Finset.mem_range.mpr (by omega)) (by omega)
    exact ⟨c, hc, by rw [h, Int.toNat_of_nonneg h0]⟩
  · intro x h0 hx hp
    push_cast at hx
    obtain ⟨c, hc, h⟩ := h4 x.toNat (Finset.mem_range.mpr (by omega)) (by omega)
    exact ⟨c, hc, by rw [h, Int.toNat_of_nonneg h0]⟩

/-- Доска 17, девять ферзей, вид 00. -/
theorem primer00 : ∃ C : Finset Kletka, C.card = 2 * 4 + 1 ∧ SUsloviemO (4 * 4 + 1) C :=
  ⟨{(0, 4), (2, 6), (4, 10), (6, 12), (8, 16), (10, 2), (12, 8), (14, 14), (16, 0)}, by decide, goden (by decide) (by decide) 0 0 (by decide) (by decide)⟩

/-- Доска 17, девять ферзей, вид 11. -/
theorem primer11 : ∃ C : Finset Kletka, C.card = 2 * 4 + 1 ∧ SUsloviemO (4 * 4 + 1) C :=
  ⟨{(1, 5), (3, 15), (5, 7), (7, 3), (8, 8), (9, 13), (11, 9), (13, 1), (15, 11)}, by decide, goden (by decide) (by decide) 1 1 (by decide) (by decide)⟩

/-- Доска 17, девять ферзей, вид 10. -/
theorem primer10 : ∃ C : Finset Kletka, C.card = 2 * 4 + 1 ∧ SUsloviemO (4 * 4 + 1) C :=
  ⟨{(1, 4), (3, 10), (5, 16), (7, 8), (9, 0), (11, 6), (13, 12), (15, 2), (15, 14)}, by decide, goden (by decide) (by decide) 1 0 (by decide) (by decide)⟩

end Granica
