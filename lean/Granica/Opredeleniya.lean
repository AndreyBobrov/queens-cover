import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Card

/-!
# Определения и формулировка

Определения доски, накрытия и условия чётности те же, что у Y. Kong
(arXiv 2609.01513, файл `Definitions.lean`), чтобы утверждения можно было сравнить.
Клетки `(столбец, строка)`, номера от 0 до n-1.
-/

namespace Granica

abbrev Kletka := ℤ × ℤ

/-- Клетка стоит на доске n×n. -/
def NaDoske (n : ℕ) (z : Kletka) : Prop :=
  0 ≤ z.1 ∧ z.1 < (n : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (n : ℤ)

/-- Две клетки на одной строке, одном столбце или одной диагонали. -/
def ObshchayaLiniya (a b : Kletka) : Prop :=
  a.1 = b.1 ∨ a.2 = b.2 ∨ a.2 - a.1 = b.2 - b.1 ∨ a.1 + a.2 = b.1 + b.2

/-- Ферзи `C` стоят на доске и накрывают её всю. -/
def Nakryvaet (n : ℕ) (C : Finset Kletka) : Prop :=
  (∀ c ∈ C, NaDoske n c) ∧ ∀ z, NaDoske n z → ∃ c ∈ C, ObshchayaLiniya z c

def StolbetsZanyat (C : Finset Kletka) (x : ℤ) : Prop := ∃ c ∈ C, c.1 = x
def StrokaZanyata (C : Finset Kletka) (y : ℤ) : Prop := ∃ c ∈ C, c.2 = y

/-- Накрытие с условием чётности (условие О): заняты все столбцы одной чётности
и все строки одной, возможно другой, чётности. -/
def SUsloviemO (n : ℕ) (C : Finset Kletka) : Prop :=
  Nakryvaet n C ∧ ∃ p q : Fin 2,
    (∀ x : ℤ, 0 ≤ x → x < (n : ℤ) → x % 2 = (p.val : ℤ) → StolbetsZanyat C x) ∧
    (∀ y : ℤ, 0 ≤ y → y < (n : ℤ) → y % 2 = (q.val : ℤ) → StrokaZanyata C y)

/-- **Цель.** На доске n = 4k+1 > 2345 при условии О нужно больше (n+1)/2 = 2k+1 ферзей.
Это только формулировка: само определение ничего не доказывает. -/
def TeoremaOGranitse : Prop :=
  ∀ (k : ℕ) (C : Finset Kletka), 2345 < 4 * k + 1 → SUsloviemO (4 * k + 1) C →
    2 * k + 1 < C.card

end Granica
