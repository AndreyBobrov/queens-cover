import Granica.Porog.Osnova12

/-!
# Почти сплошной край: формулировки (`dokazatelstva/pochti.md`)

У нижнего и верхнего края свободные строки идут подряд, но разрешены до пяти дыр и пропуск до трёх крайних строк.
Доказательств здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Дыры среди строк c+i, c+i+1, ..., c+j (вверх) и t-i, ..., t-j (вниз). -/
def dyryVverh (F : Finset ℤ) (c i j : ℤ) : ℕ := ((Icc i j).filter fun r => c + r ∉ F).card
def dyryVniz (F : Finset ℤ) (t i j : ℤ) : ℕ := ((Icc i j).filter fun r => t - r ∉ F).card

/-- Лемма 1 для нижней строки. -/
def LemmaDyryNiz : Prop := ∀ (E F U V : Finset ℤ) (a b c : ℤ) (h : ℕ), Nakryto E F U V → Kraya E a b →
  c ∈ F → c + 1 ∈ F → c + 2 ∈ F → dyryVverh F c 3 37 ≤ h → h ≤ 5 →
  potStr E U V a b c + potStr E U V a b (c + 1) ≤ 30 →
  ((lishPravo U (a + c) (b + c)).card : ℤ) ≤ (potStr E U V a b c + potStr E U V a b (c + 1) + 1) * (1 + h) ∧
  ((lishPravo V (c - b) (c - a)).card : ℤ) ≤ (potStr E U V a b c + potStr E U V a b (c + 1) + 1) * (1 + h)

/-- То же для верхней строки. -/
def LemmaDyryVerh : Prop := ∀ (E F U V : Finset ℤ) (a b t : ℤ) (h : ℕ), Nakryto E F U V → Kraya E a b →
  t ∈ F → t - 1 ∈ F → t - 2 ∈ F → dyryVniz F t 3 37 ≤ h → h ≤ 5 →
  potStr E U V a b t + potStr E U V a b (t - 1) ≤ 30 →
  ((lishLevo U (a + t) (b + t)).card : ℤ) ≤ (potStr E U V a b t + potStr E U V a b (t - 1) + 1) * (1 + h) ∧
  ((lishLevo V (t - b) (t - a)).card : ℤ) ≤ (potStr E U V a b t + potStr E U V a b (t - 1) + 1) * (1 + h)

/-- Лемма 2 (согласование четырёх краёв): удвоенные середины кусков двух чётностей близки. `e₁`, `e₂` перевес одной
чётности столбцов и строк, `L₁` потери строк c и t вместе, `L₂` потери столбцов a и b вместе. -/
def LemmaSoglasovanie : Prop := ∀ (E F U V : Finset ℤ) (a b c t e₁ e₂ N₁ N₂ L₁ L₂ : ℤ) (s₁ t₁ s₂ t₂ : ℤ → ℤ),
  Nakryto E F U V → Kraya E a b → Kraya F c t → a < b → c < t → t - c ≤ b - a →
  |((E.filter fun x => x % 2 = 0).card : ℤ) - (E.filter fun x => x % 2 = 1).card| ≤ e₁ →
  |((F.filter fun y => y % 2 = 0).card : ℤ) - (F.filter fun y => y % 2 = 1).card| ≤ e₂ →
  potStr E U V a b c + potStr E U V a b t ≤ L₁ → potStolb F U V c t a + potStolb F U V c t b ≤ L₂ →
  Kusok U (a + c) (b + t) (a + t) (b + c) s₁ t₁ → Kusok V (c - b) (t - a) (t - b) (c - a) s₂ t₂ →
  ((lishnie U s₁ t₁).card : ℤ) ≤ N₁ → ((lishnie V s₂ t₂).card : ℤ) ≤ N₂ →
  |(s₁ 0 + t₁ 0) - (s₁ 1 + t₁ 1)| ≤ 2 * e₁ + 2 * e₂ + 4 + L₁ + L₂ + 2 * (N₁ + N₂) ∧
  |(s₂ 0 + t₂ 0) - (s₂ 1 + t₂ 1)| ≤ 2 * e₁ + 2 * e₂ + 4 + L₁ + L₂ + 2 * (N₁ + N₂)

/-- Потери всех четырёх сторон (углы считаем один раз, у строк) и прямые мимо прямоугольника вместе не больше 2g. -/
def LemmaChetyreStorony : Prop := ∀ (E F U V : Finset ℤ) (a b c t : ℤ), Nakryto E F U V → Kraya E a b →
  Kraya F c t → a < b → c < t →
  potStr E U V a b c + potStr E U V a b t + potStolb F U V (c + 1) (t - 1) a + potStolb F U V (c + 1) (t - 1) b
    + 2 * ((U.filter fun u => u < a + c ∨ b + t < u).card : ℤ)
    + 2 * ((V.filter fun v => v < c - b ∨ t - a < v).card : ℤ) ≤ 2 * zapas E F U V

/-- Первая половина леммы 3: если куски заходят за углы хотя бы на `m`, каждая дыра на глубине до `m` стоит по
потере на столбцах `a` и `b`. -/
def LemmaCenaDyry : Prop := ∀ (E F U V : Finset ℤ) (a b c t m : ℤ) (s₁ t₁ s₂ t₂ : ℤ → ℤ),
  Nakryto E F U V → Kraya E a b → Kraya F c t → a < b → 0 ≤ m → 2 * m < t - c → t - c ≤ b - a →
  Kusok U (a + c) (b + t) (a + t) (b + c) s₁ t₁ → Kusok V (c - b) (t - a) (t - b) (c - a) s₂ t₂ →
  (∀ π, π = 0 ∨ π = 1 → b + c + m ≤ t₁ π ∧ c - a + m ≤ t₂ π ∧ s₁ π ≤ a + t - m ∧ s₂ π ≤ t - b - m) →
  ((dyryVverh F c 1 m : ℤ) + dyryVniz F t 1 m ≤ potStolb F U V (c + 1) (t - 1) a) ∧
  ((dyryVverh F c 1 m : ℤ) + dyryVniz F t 1 m ≤ potStolb F U V (c + 1) (t - 1) b)

/-- Вторая половина: куски действительно заходят далеко. `δ` насколько отличаются концы кусков двух чётностей. -/
def LemmaZahod : Prop := ∀ (E F U V : Finset ℤ) (a b c t N₁ N₂ δ : ℤ) (s₁ t₁ s₂ t₂ : ℤ → ℤ),
  Nakryto E F U V → Kraya E a b → Kraya F c t → a < b → c < t → t - c ≤ b - a →
  Kusok U (a + c) (b + t) (a + t) (b + c) s₁ t₁ → Kusok V (c - b) (t - a) (t - b) (c - a) s₂ t₂ →
  ((lishnie U s₁ t₁).card : ℤ) ≤ N₁ → ((lishnie V s₂ t₂).card : ℤ) ≤ N₂ →
  |s₁ 0 - s₁ 1| ≤ δ → |t₁ 0 - t₁ 1| ≤ δ → |s₂ 0 - s₂ 1| ≤ δ → |t₂ 0 - t₂ 1| ≤ δ →
  ∀ π, π = 0 ∨ π = 1 →
    2 * (F.card : ℤ) - (V.card + zapas E F U V + 1) - 2 * N₁ - 4 - δ ≤ 2 * (t₁ π - (b + c)) ∧
    2 * (F.card : ℤ) - (V.card + zapas E F U V + 1) - 2 * N₁ - 4 - δ ≤ 2 * (a + t - s₁ π) ∧
    2 * (F.card : ℤ) - (U.card + zapas E F U V + 1) - 2 * N₂ - 4 - δ ≤ 2 * (t₂ π - (c - a)) ∧
    2 * (F.card : ℤ) - (U.card + zapas E F U V + 1) - 2 * N₂ - 4 - δ ≤ 2 * (t - b - s₂ π)

/-- Условие теоремы: строки `c` и `t`, вне которых не больше трёх свободных; за каждой две свободные подряд и не больше
пяти дыр до глубины 37. -/
structure PochtiSplosh (F : Finset ℤ) (c t : ℤ) : Prop where
  niz : c ∈ F
  verh : t ∈ F
  por : c < t
  propusk : (F.filter fun y => y < c ∨ t < y).card ≤ 3
  niz1 : c + 1 ∈ F
  niz2 : c + 2 ∈ F
  verh1 : t - 1 ∈ F
  verh2 : t - 2 ∈ F
  dyryN : dyryVverh F c 3 37 ≤ 5
  dyryV : dyryVniz F t 3 37 ≤ 5

/-- Разделы 1-4: занятые суммы и разности это два почти отрезка, лишних вместе не больше 180. -/
def PochtiGeometriya : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a b c₀ t₀ c t : ℤ), 587 ≤ k → Linii k A B S D →
  Kraya A a b → Kraya B c₀ t₀ → t₀ - c₀ ≤ b - a → PochtiSplosh B c t →
  ∃ N₁ N₂ : ℕ, N₁ + N₂ ≤ 180 ∧ PochtiOtrezok S N₁ (k + 2) 211 ∧ PochtiOtrezok D N₂ (k + 2) 211

/-- Раздел 5: два почти отрезка несовместимы с законом параллелограмма. -/
def PochtiFinish : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (N₁ N₂ : ℕ), 587 ≤ k → Narushitel k C → N₁ + N₂ ≤ 180 →
  PochtiOtrezok (zanSummy k C) N₁ (k + 2) 211 → PochtiOtrezok (zanRaznosti C) N₂ (k + 2) 211 → False

/-- **Теорема о почти сплошном крае** от k₀. -/
def PochtiDo (k₀ : ℕ) : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (a b c₀ t₀ c t : ℤ), k₀ ≤ k → Narushitel k C →
  Kraya (svobStolbtsy k C) a b → Kraya (svobStroki k C) c₀ t₀ → t₀ - c₀ ≤ b - a →
  PochtiSplosh (svobStroki k C) c t → False

end Granica.Porog
