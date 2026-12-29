import Granica.Net11vmeste

/-!
# Вид 11, три или четыре лишние линии: разбор в целых числах

Здесь α = β (случай β = -α сводится отражением) и короткая чётность разностей p = 0.
Класс чётных: разностей 2a-1, сумм 2a'-1; класс нечётных: 2b и 2b'. Окна говорят, что
2a и 2b' около 0,42k, а 2b и 2a' около 1,58k.
Лишние: nE разностей и nG сумм, из них чётных Ee и Ge. `SG` это сумма лишних сумм.
«Длинных» среди лишних Ge + (nE - Ee).
-/

namespace Granica

/-- α это сумма или разность модулей D и S. -/
theorem modul_alfa {D S α : ℤ} (h : S - D = α ∨ S + D = α) :
    |α| = |S| + |D| ∨ |α| = |S| - |D| ∨ |α| = |D| - |S| := by
  simp only [Int.abs_eq_natAbs] at *; omega

/-- Если |α| = |S| + |D|, то S и α одного знака. -/
theorem znak_odin {D S α : ℤ} (h : S - D = α ∨ S + D = α) (h1 : |α| = |S| + |D|) :
    (0 ≤ α ∧ 0 ≤ S) ∨ (α ≤ 0 ∧ S ≤ 0) := by
  simp only [Int.abs_eq_natAbs] at *; omega

/-- Если |α| = |D| - |S|, то S и α разных знаков. -/
theorem znak_raz {D S α : ℤ} (h : S - D = α ∨ S + D = α) (h1 : |α| = |D| - |S|) :
    (0 ≤ α ∧ S ≤ 0) ∨ (α ≤ 0 ∧ 0 ≤ S) := by
  simp only [Int.abs_eq_natAbs] at *; omega

section
variable {k a b y y' x x' nE nG Ee Ge h0 h1 : ℕ} {D0 S0 D1 S1 α SG : ℤ}

/-- Случай А: пропуск у чётного класса (2 разности и 1 сумма), нечётный без недостачи. -/
theorem geomA (hk : 587 ≤ k) (w1 : 39 * k ≤ 200 * a) (w2 : 200 * a ≤ 45 * k)
    (e1 : |D0| + |S0| = 2 * (k : ℤ)) (e2 : 2 * (a : ℤ) + |S0| = 2 * k + 2) (e3 : S0 - D0 = α ∨ S0 + D0 = α)
    (r : 2 * a + 2 * b + nE = 2 * k + 2 + 2 + y) (n : nE + nG = 3)
    (cl : (y = 0 ∧ SG = α + S0) ∨
      ((S1 - D1 = α ∨ S1 + D1 = α) ∧ |D1| + |S1| + 2 * h1 = 2 * (k : ℤ) ∧ 2 * (b : ℤ) + |S1| = 2 * k + 1 ∧
        ((y = 1 ∧ h1 = 0 ∧ SG = α + S0 + S1) ∨ (y = 2 ∧ h1 = 1))))
    (g0 : nG = 0 → SG = 0) (g1 : nG = 1 → |SG| ≤ 2 * (k : ℤ)) :
    2 ≤ nG ∨ (1 ≤ nG ∧ 109 * (k : ℤ) ≤ 100 * |α| ∧ 100 * |α| ≤ 125 * (k : ℤ)) := by
  have m0 := modul_alfa e3
  have hu : |α| = |S0| + |D0| ∨ |α| = |S0| - |D0| := by
    have := abs_nonneg α; omega
  rcases cl with ⟨rfl, hs⟩ | ⟨f3, f1, f2, ⟨rfl, rfl, hs⟩ | ⟨rfl, rfl⟩⟩
  · -- нечётный класс обычный
    rcases hu with u | u
    · left
      have z := znak_odin e3 u
      by_contra hn
      have : nG = 1 := by omega
      have := g1 this
      rw [hs] at this
      simp only [Int.abs_eq_natAbs] at *; omega
    · by_cases h2 : 2 ≤ nG
      · exact Or.inl h2
      · exact Or.inr (by omega)
  · -- нечётный класс с одним пропуском с каждой стороны: только угол
    left
    have m1 := modul_alfa f3
    have u1 : |α| = |S1| + |D1| := by have := abs_nonneg α; omega
    have u0 : |α| = |S0| + |D0| := by have := abs_nonneg α; omega
    have z0 := znak_odin e3 u0
    have z1 := znak_odin f3 u1
    by_contra hn
    have : nG = 0 := by omega
    have := g0 this
    rw [hs] at this
    simp only [Int.abs_eq_natAbs] at *; omega
  · -- нечётный класс с двумя парами пропусков: угла нет
    have m1 := modul_alfa f3
    have := abs_nonneg D1
    have := abs_nonneg S1
    by_cases h2 : 2 ≤ nG
    · exact Or.inl h2
    · exact Or.inr (by omega)

/-- Случай Б: пропуск у нечётного класса, чётный без недостачи. Нечётная лишняя ровно одна. -/
theorem geomB (hk : 587 ≤ k) (w1 : 155 * k ≤ 200 * b) (w2 : 2000 * b ≤ 1595 * k)
    (e1 : |D1| + |S1| = 2 * (k : ℤ)) (e2 : 2 * (b : ℤ) + |S1| = 2 * k + 1) (e3 : S1 - D1 = α ∨ S1 + D1 = α)
    (r : 2 * a + 2 * b + nE = 2 * k + 2 + x + 2) (n : nE + nG = 3) (hE : Ee ≤ nE) (hG : Ge ≤ nG)
    (hch : Ee + Ge = 2)
    (cl : (x = 0 ∧ SG = α + S1) ∨
      ((S0 - D0 = α ∨ S0 + D0 = α) ∧ |D0| + |S0| + 2 * h0 = 2 * (k : ℤ) ∧ 2 * (a : ℤ) + |S0| = 2 * k + 2 ∧
        ((x = 1 ∧ h0 = 0 ∧ SG = α + S0 + S1) ∨ (x = 2 ∧ h0 = 1 ∧ SG = α + 2 * α + S1))))
    (g0 : nG = 0 → SG = 0) (g1 : nG = 1 → |SG| ≤ 2 * (k : ℤ)) :
    2 + Ee ≤ Ge + nE ∨
    (x = 0 ∧ nE = 2 ∧ nG = 1 ∧ 100 * |SG| ≤ 80 * (k : ℤ) ∧ 109 * (k : ℤ) ≤ 100 * |α| ∧ 100 * |α| ≤ 125 * (k : ℤ)) ∨
    (x = 1 ∧ nG = 2 ∧ |SG| = 4 * (k : ℤ) - 1) := by
  have m1 := modul_alfa e3
  have hu : |α| = |S1| + |D1| ∨ |α| = |D1| - |S1| := by
    have := abs_nonneg α; omega
  rcases cl with ⟨rfl, hs⟩ | ⟨f3, f1, f2, ⟨rfl, rfl, hs⟩ | ⟨rfl, rfl, hs⟩⟩
  · by_cases h2 : 2 + Ee ≤ Ge + nE
    · exact Or.inl h2
    · right; left
      have h3 : nE = 2 ∧ nG = 1 := by omega
      have g := g1 h3.2
      refine ⟨rfl, h3.1, h3.2, ?_⟩
      rcases hu with u | u
      · exfalso
        have z := znak_odin e3 u
        rw [hs] at g
        simp only [Int.abs_eq_natAbs] at *; omega
      · have z := znak_raz e3 u
        rw [hs]
        simp only [Int.abs_eq_natAbs] at *; omega
  · have m0 := modul_alfa f3
    have u1 : |α| = |S1| + |D1| := by have := abs_nonneg α; omega
    have u0 : |α| = |S0| + |D0| := by have := abs_nonneg α; omega
    have z0 := znak_odin f3 u0
    have z1 := znak_odin e3 u1
    have hSG : |SG| = |α| + |S0| + |S1| := by
      rw [hs]; simp only [Int.abs_eq_natAbs] at *; omega
    by_cases h2 : 2 + Ee ≤ Ge + nE
    · exact Or.inl h2
    · right; right
      by_cases hn : nG = 0
      · exfalso
        have := g0 hn
        rw [this, abs_zero] at hSG
        have := abs_nonneg S0; have := abs_nonneg S1; omega
      · exact ⟨rfl, by omega, by omega⟩
  · left
    have m0 := modul_alfa f3
    have p1 := abs_nonneg D0
    have p2 := abs_nonneg S0
    have u1 : |α| = |D1| - |S1| := by omega
    have z1 := znak_raz e3 u1
    by_contra hn
    have h3 : nG = 1 := by omega
    have g := g1 h3
    rw [hs] at g
    simp only [Int.abs_eq_natAbs] at *; omega

/-- Случай В: пропуски у обоих классов, лишних четыре. Только угол |α| = 2k. -/
theorem geomV (hk : 587 ≤ k) (w1 : 39 * k ≤ 200 * a) (w2 : 200 * a ≤ 45 * k)
    (w3 : 155 * k ≤ 200 * b) (w4 : 200 * b ≤ 161 * k)
    (e1 : |D0| + |S0| = 2 * (k : ℤ)) (e2 : 2 * (a : ℤ) + |S0| = 2 * k + 2) (e3 : S0 - D0 = α ∨ S0 + D0 = α)
    (f1 : |D1| + |S1| = 2 * (k : ℤ)) (f2 : 2 * (b : ℤ) + |S1| = 2 * k + 1) (f3 : S1 - D1 = α ∨ S1 + D1 = α)
    (r : 2 * a + 2 * b + nE = 2 * k + 2 + 2 + 2) (n : nE + nG = 4) (hs : SG = α + S0 + S1)
    (g0 : nG = 0 → SG = 0) :
    nE = 0 ∨ (nG = 2 ∧ |SG| = 4 * (k : ℤ) - 1) := by
  have m0 := modul_alfa e3
  have m1 := modul_alfa f3
  have u1 : |α| = |S1| + |D1| := by have := abs_nonneg α; omega
  have u0 : |α| = |S0| + |D0| := by have := abs_nonneg α; omega
  have z0 := znak_odin e3 u0
  have z1 := znak_odin f3 u1
  have hSG : |SG| = |α| + |S0| + |S1| := by
    rw [hs]; simp only [Int.abs_eq_natAbs] at *; omega
  by_cases hn : nG = 0
  · exfalso
    have := g0 hn
    rw [this, abs_zero] at hSG
    have := abs_nonneg S0; have := abs_nonneg S1; omega
  · omega

end

end Granica
