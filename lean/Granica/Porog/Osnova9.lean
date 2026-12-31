import Granica.Porog.Osnova8

/-!
# Порог: формулировки восьмого круга (лемма H, половина класса)

Тексты для людей: `dokazatelstva/porog960.md` (раздел 2), `dokazatelstva/porog400.md` (раздел 5).
Дробей с N₀ = 2k/m нет: всё умножено на 2m. Правая половина рассуждения получается из левой отражением
столбцов x ↦ -x, при нём суммы и разности меняются местами. Доказательств здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Отражение столбцов. -/
def otr (A : Finset ℤ) : Finset ℤ := A.image fun x => -x

/-- Недостача класса против N₀, умноженная на m. -/
def nedost (k : ℕ) (A : Finset ℤ) (m r : ℤ) : ℤ := max 0 (2 * k - m * (klass A m r).card)

/-- Избыток класса против N₀, умноженный на m. -/
def izbyt (k : ℕ) (S : Finset ℤ) (m r : ℤ) : ℤ := max 0 (m * (klass S m r).card - 2 * k)

/-- Большие недостачи всех классов вместе (κm = 4m + 10, как в `LemmaByudzhet`). -/
def sverhN (k : ℕ) (A : Finset ℤ) (m : ℤ) : ℤ :=
  ∑ r ∈ Ico 0 m, max 0 (2 * k - m * (klass A m r).card - (4 * m + 10))

/-- Большие избытки всех классов вместе. -/
def sverhI (k : ℕ) (S : Finset ℤ) (m : ℤ) : ℤ :=
  ∑ r ∈ Ico 0 m, max 0 (m * (klass S m r).card - 2 * k - (4 * m + 10))

/-- Места класса `r` на отрезке. -/
def mesta (a b m r : ℤ) : Finset ℤ := (Icc a b).filter fun x => x % m = r

/-- Места класса `r`, где G = -1: разность строки `p` занята, сумма строки `p + m` свободна. -/
def minusy (S D : Finset ℤ) (a b p m r : ℤ) : Finset ℤ :=
  (mesta a b m r).filter fun x => razn S D p (p + m) x = -1

/-- Перелив минусов (лемма 2 с замечанием), всё умножено на 2m, P = 2mΨ. `X` места правее a + k, где G = -1
и класс чист от левого края до этого места; `T` любые другие классы, их избытки разностей входят с весом 3/2.
Перелив плюсов это то же самое для отражённых столбцов. -/
def PerelivMinus (k : ℕ) (A S D : Finset ℤ) (a b p m P : ℤ) : Prop :=
  ∀ X T : Finset ℤ, T ⊆ Ico 0 m →
    (∀ x ∈ X, a + k < x ∧ x ≤ b ∧ (∀ z, a ≤ z → z ≤ x → z % m = x % m → otkl A S D p z = 0) ∧
      razn S D p (p + m) x = -1 ∧ x % m ∉ T) →
    2 * m * X.card + 3 * ∑ t ∈ T, izbyt k D m ((p - t) % m) ≤ P

/-- Уровни опор: `n` классов обслужены `j` уровнями, одна опора входит с весом не больше `c`.
Наименьшее такое `c` это c_j(n) из текста. -/
inductive Ves : ℕ → ℕ → ℚ → Prop
  | nol : Ves 0 0 0
  | odin (n : ℕ) : Ves 1 n n
  | shag {j t : ℕ} {c : ℚ} (n : ℕ) : Ves j t c → 1 ≤ t → t ≤ n → Ves (j + 1) n (c + ((n : ℚ) - t) / t)

/-- Шаг 1 (виды классов). Если в классе не больше одной потери строки `p`, то либо левее каждого места
с G = -1 (и на нём) потерь нет, либо их нет правее каждого места с G(x - m) = +1 (и на нём). -/
def LemmaVidy : Prop := ∀ (A B S D : Finset ℤ) (a b p m r : ℤ), Nakryto A B S D → p ∈ B → p + m ∈ B → 1 ≤ m →
  ∑ x ∈ mesta a b m r, otkl A S D p x ≤ 1 →
  (∀ x ∈ mesta a b m r, razn S D p (p + m) x = -1 → ∀ z ∈ mesta a b m r, z ≤ x → otkl A S D p z = 0) ∨
  (∀ x ∈ mesta a b m r, razn S D p (p + m) (x - m) = 1 → ∀ z ∈ mesta a b m r, x ≤ z → otkl A S D p z = 0)

/-- Шаг 3 (одна пара), неравенство (1') из porog400.md, умноженное на 2m. Опора ρ: в её классе есть столбец `e`
не правее всех столбцов класса `r`. `B'` строки не ниже `p`. -/
def LemmaOdnaPara : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a b p m r ρ e : ℤ), Nakryto A B S D → p ∈ B →
  1 ≤ m → 0 ≤ r → r < m → 0 ≤ ρ → ρ < m → e ∈ A → e % m = ρ → (∀ x ∈ A, x % m = r → e ≤ x) →
  ∑ x ∈ mesta a b m r, otkl A S D p x ≤ 1 →
  2 * m * ((minusy S D a b p m r).card : ℤ) ≤ 2 * k + 6 * m + 3 * izbyt k D m ((p - r) % m)
    + 2 * izbyt k S m ((p - r + 2 * ρ) % m) + nedost k A m ρ
    + 3 * nedost k (B.filter (p ≤ ·)) m ((p - r + ρ) % m)

/-- Шаг 4 (выбор опор), отдельно от доски. Для класса `i` из `T` годится опора ρ₀ и любая опора из `T`
с не большим `f`. Каждая величина разбита на κ и остаток сверх κ. -/
def LemmaOpory : Prop := ∀ (m c ρ₀ : ℤ) (T : Finset ℤ) (f : ℤ → ℤ) (U x y s : ℤ → ℚ) (κ w : ℚ) (J : ℕ),
  1 ≤ m → T ⊆ Ico 0 m → ρ₀ ∈ Ico 0 m → 0 ≤ κ →
  (∀ i ∈ T, ∀ ρ ∈ Ico 0 m, (ρ = ρ₀ ∨ (ρ ∈ T ∧ f ρ ≤ f i)) →
    U i ≤ x ρ + 3 * y ((c - i + ρ) % m) + 2 * s ((c - i + 2 * ρ) % m)) →
  Ves J T.card w →
  ∑ i ∈ T, U i ≤ 6 * κ * T.card + w * ∑ r ∈ Ico 0 m, max 0 (x r - κ)
    + 3 * J * ∑ r ∈ Ico 0 m, max 0 (y r - κ) + 2 * J * ∑ r ∈ Ico 0 m, max 0 (s r - κ)

/-- Шаги 3 и 4 вместе: минусы всех классов из `T` (в каждом есть столбец и не больше одной потери). -/
def LemmaStorona : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a b p m : ℤ) (T : Finset ℤ) (J : ℕ) (w : ℚ),
  Nakryto A B S D → Kraya A a b → p ∈ B → 1 ≤ m → T ⊆ Ico 0 m → (∀ r ∈ T, (klass A m r).Nonempty) →
  (∀ r ∈ T, ∑ x ∈ mesta a b m r, otkl A S D p x ≤ 1) → Ves J T.card w →
  ((2 * m * ∑ r ∈ T, ((minusy S D a b p m r).card : ℤ) : ℤ) : ℚ)
    ≤ ((T.card * (2 * k + 30 * m + 60) + 3 * ∑ r ∈ T, izbyt k D m ((p - r) % m) : ℤ) : ℚ)
      + w * sverhN k A m + 3 * J * sverhN k (B.filter (p ≤ ·)) m + 2 * J * sverhI k S m

/-- Отражение ничего не меняет. -/
def LemmaOtrazhenie : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a b p m : ℤ), 1 ≤ m →
  (Nakryto A B S D → Nakryto (otr A) B D S) ∧ (Kraya A a b → Kraya (otr A) (-b) (-a)) ∧
  (∀ y x, otkl (otr A) D S y (-x) = otkl A S D y x) ∧
  (∀ x, razn D S p (p + m) (-x) = -razn S D p (p + m) (x - m)) ∧
  (∀ r, 0 ≤ r → r < m → (klass (otr A) m r).card = (klass A m ((-r) % m)).card) ∧
  sverhN k (otr A) m = sverhN k A m ∧ otr (otr A) = A

/-- Перелив плюсов даёт обе прежние формы перелива, нужные леммам C, G и G*. -/
def LemmaPerelivSvyaz : Prop := ∀ (k : ℕ) (A S D : Finset ℤ) (a b p m P Psi : ℤ), 1 ≤ m →
  PerelivMinus k (otr A) D S (-b) (-a) p m P → P < 2 * m * (Psi + 1) →
  Pereliv k A S D a b p m Psi ∧ PerelivPravyj k A S D a b p m Psi

/-- Лемма H (половина класса), всё умножено на 2m. `R` потери строки `p`, `Byu` общий бюджет больших отклонений,
`Q` = 2M(R): при любом делении потерь на две стороны хватает уровней с весом не больше `Q`. -/
def LemmaH : Prop := ∀ (k R : ℕ) (A B S D : Finset ℤ) (a b p m P₁ P₂ Byu : ℤ) (Q : ℚ), Nakryto A B S D →
  Kraya A a b → b - a ≤ 4 * k → p ∈ B → p + m ∈ B → 1 ≤ m →
  ∑ x ∈ Icc a b, otkl A S D p x ≤ R →
  PerelivMinus k A S D a b p m P₁ → PerelivMinus k (otr A) D S (-b) (-a) p m P₂ →
  sverhN k A m + sverhN k (B.filter (p ≤ ·)) m + sverhI k S m + sverhI k D m ≤ Byu →
  (∀ n₁ n₂ : ℕ, n₁ + n₂ ≤ R → ∃ (j₁ j₂ : ℕ) (c₁ c₂ : ℚ), Ves j₁ n₁ c₁ ∧ Ves j₂ n₂ c₂ ∧ c₁ + c₂ ≤ Q ∧
    3 * ((j₁ : ℚ) + j₂) ≤ Q) →
  ((2 * m * (((Ioo (a + k) (b - k)).filter fun x => razn S D p (p + m) x ≠ 0).card : ℤ) : ℤ) : ℚ)
    ≤ ((P₁ + P₂ + R * (2 * k + 30 * m + 60) + 2 * m ^ 2 : ℤ) : ℚ) + Q * Byu ∧
  ((2 * m * (((Ioo (a + k) (b - k)).filter fun x => razn S D p (p + m) (x - m) ≠ 0).card : ℤ) : ℤ) : ℚ)
    ≤ ((P₁ + P₂ + R * (2 * k + 30 * m + 60) + 2 * m ^ 2 : ℤ) : ℚ) + Q * Byu

end Granica.Porog
