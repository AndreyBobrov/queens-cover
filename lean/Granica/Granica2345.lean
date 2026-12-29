import Granica.Konec00
import Granica.Net11
import Granica.Net10

/-!
# Главная теорема: граница 2345

При n = 4k+1 > 2345, если ферзи накрывают доску и заняты все столбцы одной чётности
и все строки одной чётности, ферзей больше (n+1)/2.
-/

namespace Granica

/-- **Теорема о границе.** Формулировка: `Opredeleniya.lean`. -/
theorem teorema_o_granitse : TeoremaOGranitse := fun k C hn h =>
  svedenie 586
    (fun _ _ hk h hc hr => net00_vse (by omega) h hc hr)
    (fun _ _ hk h hc hr => net11_vse (by omega) h hc hr)
    (fun _ _ hk h hc hr => net10 (by omega) h hc hr)
    k C (by omega) h

/-- То же самое, без сокращений в формулировке.

English: let n = 4k+1 > 2345 and let `C` be a set of queens on the n×n board (`doska`: they are on
the board) that dominates every square (`nakryto`). If all columns of one parity (`stolbtsy`) and all
rows of one parity (`stroki`) are occupied, then `C` has more than 2k+1 = (n+1)/2 queens. -/
theorem granica_2345 (k : ℕ) (C : Finset (ℤ × ℤ)) (hn : 2345 < 4 * k + 1)
    -- ферзи стоят на доске n×n, n = 4k+1, номера от 0 до 4k
    (doska : ∀ c ∈ C, 0 ≤ c.1 ∧ c.1 ≤ 4 * k ∧ 0 ≤ c.2 ∧ c.2 ≤ 4 * k)
    -- каждая клетка на одной строке, столбце или диагонали с каким-то ферзём
    (nakryto : ∀ x y : ℤ, 0 ≤ x → x ≤ 4 * k → 0 ≤ y → y ≤ 4 * k →
      ∃ c ∈ C, x = c.1 ∨ y = c.2 ∨ y - x = c.2 - c.1 ∨ x + y = c.1 + c.2)
    -- заняты все столбцы одной чётности и все строки одной чётности
    (stolbtsy : ∃ p : ℤ, (p = 0 ∨ p = 1) ∧ ∀ x : ℤ, 0 ≤ x → x ≤ 4 * k → x % 2 = p → ∃ c ∈ C, c.1 = x)
    (stroki : ∃ q : ℤ, (q = 0 ∨ q = 1) ∧ ∀ y : ℤ, 0 ≤ y → y ≤ 4 * k → y % 2 = q → ∃ c ∈ C, c.2 = y) :
    2 * k + 1 < C.card := by
  obtain ⟨p, hp, h1⟩ := stolbtsy
  obtain ⟨q, hq, h2⟩ := stroki
  refine teorema_o_granitse k C hn ⟨⟨?_, ?_⟩, ⟨p.toNat, by omega⟩, ⟨q.toNat, by omega⟩, ?_, ?_⟩
  · intro c hc
    have := doska c hc
    simp only [NaDoske]; push_cast; omega
  · rintro ⟨x, y⟩ hz
    simp only [NaDoske] at hz; push_cast at hz
    exact nakryto x y (by omega) (by omega) (by omega) (by omega)
  · intro x hx hx2 hx3
    push_cast at hx2
    exact h1 x hx (by omega) (by dsimp only at hx3; omega)
  · intro y hy hy2 hy3
    push_cast at hy2
    exact h2 y hy (by omega) (by dsimp only at hy3; omega)

end Granica
