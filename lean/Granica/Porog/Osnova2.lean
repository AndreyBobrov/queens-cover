import Granica.Porog.Osnova
import Granica.Opredeleniya

/-!
# Порог: формулировки второго круга (заполненные края)

Тексты для людей: `dokazatelstva/kraya.md` (леммы 7-11), `porog.md` (факты 1 и 3),
`porog7.md` (лемма 13), `porog2m.md` (лемма 15''). Доказательств здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Набор линий нарушителя на доске n = 4k+1 в центральных координатах от -2k до 2k:
`A`, `B` свободные столбцы и строки, `S`, `D` занятые суммы и разности. -/
structure Linii (k : ℕ) (A B S D : Finset ℤ) : Prop where
  nakryto : Nakryto A B S D
  doskaA : ∀ x ∈ A, -(2 * k : ℤ) ≤ x ∧ x ≤ 2 * k
  doskaB : ∀ y ∈ B, -(2 * k : ℤ) ≤ y ∧ y ≤ 2 * k
  razA : 2 * k ≤ A.card
  razB : 2 * k ≤ B.card
  razS : S.card ≤ 2 * k + 1
  razD : D.card ≤ 2 * k + 1
  chetS : ∀ r : ℤ, (S.filter (· % 2 = r)).card ≤ k + 2
  chetD : ∀ r : ℤ, (D.filter (· % 2 = r)).card ≤ k + 2

/-- Линии расстановки `C` (номера от 0 до 4k) в центральных координатах. -/
def svobStolbtsy (k : ℕ) (C : Finset (ℤ × ℤ)) : Finset ℤ :=
  (Icc (-(2 * k : ℤ)) (2 * k)) \ C.image fun c => c.1 - 2 * k
def svobStroki (k : ℕ) (C : Finset (ℤ × ℤ)) : Finset ℤ :=
  (Icc (-(2 * k : ℤ)) (2 * k)) \ C.image fun c => c.2 - 2 * k
def zanSummy (k : ℕ) (C : Finset (ℤ × ℤ)) : Finset ℤ := C.image fun c => c.1 + c.2 - 4 * k
def zanRaznosti (C : Finset (ℤ × ℤ)) : Finset ℤ := C.image fun c => c.2 - c.1

/-- Факты 1 и 3: накрывающая расстановка 2k+1 ферзей без условия чётности даёт набор линий нарушителя. -/
def Svedenie2 : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)), 4 ≤ k → C.card = 2 * k + 1 →
  Nakryvaet (4 * k + 1) C → ¬ SUsloviemO (4 * k + 1) C →
  Linii k (svobStolbtsy k C) (svobStroki k C) (zanSummy k C) (zanRaznosti C)

/-- Пустые места в двух краях [a, a+k] и [b-k, b] одного множества. -/
def pustyeKraya (k : ℕ) (A : Finset ℤ) (a b : ℤ) : ℕ :=
  (Icc a (a + k) \ A).card + (Icc (b - k) b \ A).card

/-- E: пустые места во всех четырёх краях. -/
def pustye (k : ℕ) (A B : Finset ℤ) (a₁ a₂ b₁ b₂ : ℤ) : ℕ := pustyeKraya k A a₁ a₂ + pustyeKraya k B b₁ b₂

/-- Лемма 7 (почти квадрат). -/
def LemmaKvadrat : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a₁ a₂ b₁ b₂ : ℤ), Linii k A B S D →
  Kraya A a₁ a₂ → Kraya B b₁ b₂ → pustye k A B a₁ a₂ b₁ b₂ + 9 ≤ k →
  |(a₂ - a₁) - (b₂ - b₁)| ≤ 3

/-- Лемма 8 (дыра): диагонали ближе k-E-7 к центру прямоугольника заняты (расстояния удвоены). -/
def LemmaDyra : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a₁ a₂ b₁ b₂ : ℤ), Linii k A B S D →
  Kraya A a₁ a₂ → Kraya B b₁ b₂ → pustye k A B a₁ a₂ b₁ b₂ + 20 ≤ k → |(a₂ - a₁) - (b₂ - b₁)| ≤ 3 →
  (∀ s : ℤ, |2 * s - (a₁ + a₂ + b₁ + b₂)| < 2 * ((k : ℤ) - pustye k A B a₁ a₂ b₁ b₂ - 7) → s ∈ S) ∧
  (∀ d : ℤ, |2 * d - (b₁ + b₂ - a₁ - a₂)| < 2 * ((k : ℤ) - pustye k A B a₁ a₂ b₁ b₂ - 7) → d ∈ D)

/-- Лемма 9 (лишние прямые): если центральные диагонали до расстояния `R` заняты,
прямых с отступом от своего угла меньше R - 3/2 не больше запаса. -/
def LemmaLishnie : Prop := ∀ (A B S D : Finset ℤ) (a₁ a₂ b₁ b₂ R : ℤ), Nakryto A B S D →
  Kraya A a₁ a₂ → Kraya B b₁ b₂ → a₁ < a₂ → b₁ < b₂ → |(a₂ - a₁) - (b₂ - b₁)| ≤ 3 →
  2 * R ≤ (a₂ - a₁) →
  (∀ s : ℤ, |2 * s - (a₁ + a₂ + b₁ + b₂)| < 2 * R → s ∈ S) →
  (∀ d : ℤ, |2 * d - (b₁ + b₂ - a₁ - a₂)| < 2 * R → d ∈ D) →
  ((S.filter fun s => 2 * min (s - a₁ - b₁) (a₂ + b₂ - s) < 2 * R - 3).card : ℤ)
    + (D.filter fun d => 2 * min (d - b₁ + a₂) (b₂ - a₁ - d) < 2 * R - 3).card ≤ zapas A B S D

/-- Лемма 10 (далёких мало). -/
def LemmaDalyokie : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a₁ a₂ b₁ b₂ : ℤ), Linii k A B S D →
  Kraya A a₁ a₂ → Kraya B b₁ b₂ → |(a₂ - a₁) - (b₂ - b₁)| ≤ 3 →
  6 * k + 4 < (a₂ - a₁) + (b₂ - b₁) →
  (S.filter fun s => 2 * (k + 2 : ℤ) < |2 * s - (a₁ + a₂ + b₁ + b₂)|).card
    + (D.filter fun d => 2 * (k + 2 : ℤ) < |2 * d - (b₁ + b₂ - a₁ - a₂)|).card
    ≤ 2 * pustye k A B a₁ a₂ b₁ b₂ + 4

/-- Лемма 13 (у угла строки почти подряд): если диагонали у обоих нижних углов до высоты `T` заняты,
каждая занятая строка на высоте от 1 до T стоит двух потерь. -/
def LemmaUgol : Prop := ∀ (A B S D : Finset ℤ) (a₁ a₂ b₁ b₂ T : ℤ), Nakryto A B S D →
  Kraya A a₁ a₂ → Kraya B b₁ b₂ → a₁ < a₂ → 0 ≤ T → T < b₂ - b₁ →
  (∀ i, 1 ≤ i → i ≤ T → b₁ + i - a₁ ∈ D ∧ a₂ + b₁ + i ∈ S) →
  ∑ x ∈ Icc a₁ a₂, otkl A S D b₁ x + 2 * ((Icc 1 T).filter fun i => b₁ + i ∉ B).card ≤ 2 * zapas A B S D

/-- Лемма 15'' с грубой постоянной: если нет 34 пустых мест подряд, пустых мест не больше 2000.
`H` занятые строки среди 1..34, `N` места с потерями. -/
def LemmaBezPromezhutka : Prop := ∀ (W : ℤ) (A H N : Finset ℤ) (S D : ℤ → Prop),
  2 * H.card + N.card ≤ 8 →
  (∀ u, 0 ≤ u → u ≤ W → u ∉ N → (u ∈ A → (S u ∧ ¬D u) ∨ (¬S u ∧ D u)) ∧ (u ∉ A → ¬S u ∧ ¬D u)) →
  (∀ u ∈ A, ∀ i, 1 ≤ i → i ≤ 34 → i ∉ H → S (u + i) ∨ D (u - i)) →
  (∀ v, 0 ≤ v → v + 33 ≤ W → ∃ j, 0 ≤ j ∧ j ≤ 33 ∧ v + j ∈ A) →
  ((Icc 0 W) \ A).card ≤ 2000

end Granica.Porog
