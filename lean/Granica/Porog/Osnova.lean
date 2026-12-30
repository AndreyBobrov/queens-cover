import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Порог без условия чётности: определения и формулировки

Здесь только определения и точные формулировки лемм (`def ... : Prop`), доказательств нет.
Каждая лемма доказывается в своём файле и может принимать другие леммы как гипотезы,
поэтому порядок работы любой, а `sorry` не нужен нигде.

Текст для людей: `dokazatelstva/` (номера лемм указаны у каждой формулировки).
`E`, `F` свободные столбцы и строки, `U` занятые суммы `x+y`, `V` занятые разности `y-x`.
-/

namespace Granica.Porog

open Finset

/-- Каждая клетка `E × F` накрыта суммой или разностью. -/
def Nakryto (E F U V : Finset ℤ) : Prop := ∀ x ∈ E, ∀ y ∈ F, x + y ∈ U ∨ y - x ∈ V

/-- Запас g = |U| + |V| + 2 - |E| - |F|. -/
def zapas (E F U V : Finset ℤ) : ℤ := (U.card : ℤ) + V.card + 2 - E.card - F.card

/-- Единица, если число лежит в множестве, иначе ноль. -/
def ind (S : Finset ℤ) (x : ℤ) : ℤ := if x ∈ S then 1 else 0

/-- Отклонение строки `y` на столбце `x`: сколько раз место накрыто сверх нужного. -/
def otkl (E U V : Finset ℤ) (y x : ℤ) : ℤ := ind U (x + y) + ind V (y - x) - ind E x

/-- `a` и `b` наименьший и наибольший элементы `E` (могут совпадать). -/
structure Kraya (E : Finset ℤ) (a b : ℤ) : Prop where
  levyj : a ∈ E
  pravyj : b ∈ E
  mezhdu : ∀ x ∈ E, a ≤ x ∧ x ≤ b

/-- Целые точки края прямоугольника [a,b] × [c,t], углы по одному разу. -/
def granitsa (a b c t : ℤ) : Finset (ℤ × ℤ) :=
  (Icc a b ×ˢ Icc c t).filter fun P => P.1 = a ∨ P.1 = b ∨ P.2 = c ∨ P.2 = t

/-- Потеря в точке. -/
def poterya (E F U V : Finset ℤ) (P : ℤ × ℤ) : ℤ :=
  ind U (P.1 + P.2) + ind V (P.2 - P.1) - ind E P.1 * ind F P.2

/-- Сколько точек края на диагонали x + y = s. -/
def popadS (a b c t s : ℤ) : ℤ := (((granitsa a b c t).filter fun P => P.1 + P.2 = s).card : ℤ)

/-- Сколько точек края на диагонали y - x = d. -/
def popadD (a b c t d : ℤ) : ℤ := (((granitsa a b c t).filter fun P => P.2 - P.1 = d).card : ℤ)

/-! ## Край прямоугольника (porog.md, лемма 2.1; stroenie.md, лемма 1) -/

/-- Число попаданий диагонали в край: 0 вне пределов, 1 в углу, 2 внутри. -/
def Popadaniya : Prop := ∀ a b c t s : ℤ, a < b → c < t →
  (popadS a b c t s = if s < a + c ∨ b + t < s then 0 else if s = a + c ∨ s = b + t then 1 else 2) ∧
  (popadD a b c t s = if s < c - b ∨ t - a < s then 0 else if s = c - b ∨ s = t - a then 1 else 2)

/-- Точный баланс на краю. -/
def KrayRavenstvo : Prop := ∀ (E F U V : Finset ℤ) (a b c t : ℤ),
  Kraya E a b → Kraya F c t → a < b → c < t →
  ∑ P ∈ granitsa a b c t, poterya E F U V P + ∑ s ∈ U, (2 - popadS a b c t s)
    + ∑ d ∈ V, (2 - popadD a b c t d) = 2 * zapas E F U V

/-- Потери неотрицательны, и на любой части края их не больше 2g. -/
def KrayChast : Prop := ∀ (E F U V : Finset ℤ) (a b c t : ℤ), Nakryto E F U V →
  Kraya E a b → Kraya F c t → a < b → c < t →
  (∀ P ∈ granitsa a b c t, 0 ≤ poterya E F U V P) ∧
  ∀ T ⊆ granitsa a b c t, ∑ P ∈ T, poterya E F U V P ≤ 2 * zapas E F U V

/-- Лемма 1: потери на строке `y`, ниже которой j строк, не больше 2(g+j). -/
def LemmaStroka : Prop := ∀ (E F U V : Finset ℤ) (a b y : ℤ), Nakryto E F U V → Kraya E a b → a < b →
  y ∈ F → (∃ z ∈ F, y < z) →
  (∀ x ∈ Icc a b, 0 ≤ otkl E U V y x) ∧
  ∑ x ∈ Icc a b, otkl E U V y x ≤ 2 * (zapas E F U V + (F.filter (· < y)).card)

/-! ## Половина диагоналей у края (stroenie.md, лемма 5; porog2m.md, постоянная 1/2) -/

/-- Лемма 5 вместе с диагоналями ниже прямоугольника; одиночные множества разрешены. -/
def LemmaPolovina : Prop := ∀ (E F U V : Finset ℤ) (a b c t : ℤ), Nakryto E F U V →
  Kraya E a b → Kraya F c t →
  2 * ((V.filter (· ≤ c - a)).card : ℤ) ≤ V.card + max 0 ((E.card : ℤ) - F.card) + 2 * zapas E F U V + 1 ∧
  2 * ((U.filter (· ≤ c + b)).card : ℤ) ≤ U.card + max 0 ((E.card : ℤ) - F.card) + 2 * zapas E F U V + 1

/-- Лемма 6 (зазор): если прямоугольник выше, чем шире, диагоналей, не задевающих низ и верх, мало. -/
def LemmaZazor : Prop := ∀ (E F U V : Finset ℤ) (a b c t : ℤ), Nakryto E F U V →
  Kraya E a b → Kraya F c t → b - a < t - c →
  (U.filter fun s => b + c < s ∧ s < a + t).card + (V.filter fun d => c - a < d ∧ d < t - b).card
    + 2 * E.card ≤ U.card + V.card

/-! ## Две строки (porog12.md, лемма A1) -/

/-- G(x) = 1[x+q ∈ U] - 1[p-x ∈ V] для строк p < q. -/
def razn (U V : Finset ℤ) (p q x : ℤ) : ℤ := ind U (x + q) - ind V (p - x)

/-- Лемма A1: классов по модулю q-p, где G где-нибудь не ноль, не больше 2(g + номер строки q). -/
def LemmaDveStroki : Prop := ∀ (E F U V : Finset ℤ) (a b p q : ℤ), Nakryto E F U V →
  Kraya E a b → a < b → p ∈ F → q ∈ F → p < q → (∃ z ∈ F, q < z) →
  ((((Icc a b).filter fun x => razn U V p q x ≠ 0 ∨ razn U V p q (x - (q - p)) ≠ 0).image
    (· % (q - p))).card : ℤ) ≤ 2 * (zapas E F U V + (F.filter (· < q)).card)

/-! ## Край без потерь (porog2m.md, леммы 14' и 15') -/

/-- Лемма 15': если есть строки 1 и 2, пустые места участка это один отрезок и ещё не больше одного места.
`S i`, `D i`: место `i` накрыто суммой, разностью. -/
def LemmaUchastok : Prop := ∀ (M : ℕ) (S D : ℕ → Prop),
  (∀ i ≤ M, ¬(S i ∧ D i)) →
  (∀ u, 1 ≤ u → u + 1 ≤ M → S u ∨ D u → S (u + 1) ∨ D (u - 1)) →
  (∀ u, 2 ≤ u → u + 2 ≤ M → S u ∨ D u → S (u + 2) ∨ D (u - 2)) →
  ∃ l r z : ℕ, (∀ i ≤ M, ¬S i → ¬D i → (l ≤ i ∧ i ≤ r) ∨ i = z) ∧
    ∀ i, l ≤ i → i ≤ r → i ≤ M → ¬S i ∧ ¬D i

/-- Лемма 14' (большой промежуток длины 34). `H` занятые строки среди 1..34, `N` места с потерями. -/
def LemmaPromezhutok : Prop := ∀ (W v : ℤ) (A H N : Finset ℤ) (S D : ℤ → Prop) [DecidablePred D],
  2 * H.card + N.card ≤ 8 →
  (∀ u, 0 ≤ u → u ≤ W → u ∉ N → (u ∈ A → (S u ∧ ¬D u) ∨ (¬S u ∧ D u)) ∧ (u ∉ A → ¬S u ∧ ¬D u)) →
  (∀ u ∈ A, ∀ i, 1 ≤ i → i ≤ 34 → i ∉ H → S (u + i) ∨ D (u - i)) →
  v ∈ A → 0 ≤ v → v + 34 ≤ W → (∀ j, 1 ≤ j → j ≤ 34 → v + j ∉ A) →
  ((Ico 0 v).filter fun p => ¬D p).card ≤ H.card + N.card

end Granica.Porog
