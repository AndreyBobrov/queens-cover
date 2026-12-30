import Granica.Porog.Osnova3

/-!
# Порог: формулировки четвёртого круга (классы по модулю m)

Тексты для людей: `dokazatelstva/porog.md` (лемма 3.2, часть 1, первая ступень) и
`porog2m.md` (лемма 16', пункты 1 и 2). Доказательств здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Класс множества по модулю `m`: числа с остатком `r`. -/
def klass (A : Finset ℤ) (m r : ℤ) : Finset ℤ := A.filter (· % m = r)

/-- Число пустых классов. -/
def pustyhKlassov (A : Finset ℤ) (m : ℤ) : ℕ := ((Ico 0 m).filter fun r => klass A m r = ∅).card

/-- Равномерность (лемма 3.2, часть 1, грубо): пустых классов не больше одной восьмой. -/
def LemmaRavnomernost : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (m : ℤ), 15000 ≤ k → Narushitel k C →
  1 ≤ m → 500 * m ≤ 4 * k + 1 →
  8 * (pustyhKlassov (svobStolbtsy k C) m : ℤ) ≤ m ∧ 8 * (pustyhKlassov (svobStroki k C) m : ℤ) ≤ m

/-- Запас пары классов. -/
def zapasKlassov (A B S D : Finset ℤ) (m r t : ℤ) : ℤ :=
  ((klass S m ((r + t) % m)).card : ℤ) + (klass D m ((t - r) % m)).card + 2
    - (klass A m r).card - (klass B m t).card

/-- Сумма запасов по всем парам классов (точное равенство, верно для любых множеств). -/
def SummaZapasov : Prop := ∀ (A B S D : Finset ℤ) (m : ℤ), 1 ≤ m →
  ∑ r ∈ Ico 0 m, ∑ t ∈ Ico 0 m, zapasKlassov A B S D m r t = 2 * m ^ 2 + m * (zapas A B S D - 2)

/-- Лемма 16', пункт 1: у нарушителя запас неотрицателен для всех пар классов, и для пустых тоже. -/
def LemmaZapasKlassov : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (m r t : ℤ), 15000 ≤ k → Narushitel k C →
  1 ≤ m → 500 * m ≤ 4 * k + 1 → 0 ≤ r → r < m → 0 ≤ t → t < m →
  0 ≤ zapasKlassov (svobStolbtsy k C) (svobStroki k C) (zanSummy k C) (zanRaznosti C) m r t

/-- Лемма 16', пункт 2: e(2k-2+2m) ≤ 2m²+2m; при m² < k-1 пустых классов нет. -/
def LemmaPustyeKlassy : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (m : ℤ), 15000 ≤ k → Narushitel k C →
  1 ≤ m → 500 * m ≤ 4 * k + 1 →
  (pustyhKlassov (svobStolbtsy k C) m : ℤ) * (2 * k - 2 + 2 * m) ≤ 2 * m ^ 2 + 2 * m ∧
  (pustyhKlassov (svobStroki k C) m : ℤ) * (2 * k - 2 + 2 * m) ≤ 2 * m ^ 2 + 2 * m ∧
  (m ^ 2 < k - 1 → pustyhKlassov (svobStolbtsy k C) m = 0 ∧ pustyhKlassov (svobStroki k C) m = 0)

end Granica.Porog
