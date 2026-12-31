import Granica.Porog.Osnova8

/-!
# Сплошные края: формулировки (`dokazatelstva/splosh.md`)

Если с каждой стороны 19 крайних свободных линий идут подряд, нарушителей нет уже при небольших n.
Числа здесь одни для всех случаев (в тексте своя строка таблицы для каждого числа повторов), поэтому порог чуть
выше, чем 1645. Доказательств здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Лишние справа: числа из `U` на [l, r], от которых до правого конца `r` через 2 есть пропуск. -/
def lishPravo (U : Finset ℤ) (l r : ℤ) : Finset ℤ :=
  (U ∩ Icc l r).filter fun u => ∃ w ∈ Icc u r, (w - u) % 2 = 0 ∧ w ∉ U

/-- Лишние слева: от них до левого конца `l` через 2 есть пропуск. -/
def lishLevo (U : Finset ℤ) (l r : ℤ) : Finset ℤ :=
  (U ∩ Icc l r).filter fun u => ∃ w ∈ Icc l u, (u - w) % 2 = 0 ∧ w ∉ U

/-- Потери строки `y`. -/
def potStr (E U V : Finset ℤ) (a b y : ℤ) : ℤ := ∑ x ∈ Icc a b, otkl E U V y x

/-- Потери столбца `x`. -/
def potStolb (F U V : Finset ℤ) (c t x : ℤ) : ℤ := ∑ y ∈ Icc c t, (ind U (x + y) + ind V (y - x) - ind F y)

/-- Леммы 1 и 2 для нижней строки: лишних сумм и лишних разностей не больше L + L' + 1. -/
def LemmaKrajNiz : Prop := ∀ (E F U V : Finset ℤ) (a b c : ℤ), Nakryto E F U V → Kraya E a b →
  (∀ i, 0 ≤ i → i ≤ 18 → c + i ∈ F) → potStr E U V a b c ≤ 8 →
  ((lishPravo U (a + c) (b + c)).card : ℤ) ≤ potStr E U V a b c + potStr E U V a b (c + 1) + 1 ∧
  ((lishPravo V (c - b) (c - a)).card : ℤ) ≤ potStr E U V a b c + potStr E U V a b (c + 1) + 1

/-- То же для верхней строки (отражение y ↦ -y): суммы и разности доходят до левых концов. -/
def LemmaKrajVerh : Prop := ∀ (E F U V : Finset ℤ) (a b t : ℤ), Nakryto E F U V → Kraya E a b →
  (∀ i, 0 ≤ i → i ≤ 18 → t - i ∈ F) → potStr E U V a b t ≤ 8 →
  ((lishLevo U (a + t) (b + t)).card : ℤ) ≤ potStr E U V a b t + potStr E U V a b (t - 1) + 1 ∧
  ((lishLevo V (t - b) (t - a)).card : ℤ) ≤ potStr E U V a b t + potStr E U V a b (t - 1) + 1

/-- Кусок `[s π, t π]` через 2 в каждой чётности π = 0, 1: весь лежит в `U` и в [l, r], содержит все числа
своей чётности от `p` до `q`. Поля `nach` и `kon` нужны при p = q: тогда у одной из чётностей чисел от `p` до `q`
нет, и без этих полей кусок мог бы лежать где угодно (контрпример нашёлся при доказательстве `LemmaSerediny`). -/
structure Kusok (U : Finset ℤ) (l r p q : ℤ) (s t : ℤ → ℤ) : Prop where
  chS : ∀ π, π = 0 ∨ π = 1 → s π % 2 = π
  chT : ∀ π, π = 0 ∨ π = 1 → t π % 2 = π
  por : ∀ π, π = 0 ∨ π = 1 → s π ≤ t π
  lev : ∀ π, π = 0 ∨ π = 1 → l ≤ s π
  prav : ∀ π, π = 0 ∨ π = 1 → t π ≤ r
  polno : ∀ u, s (u % 2) ≤ u → u ≤ t (u % 2) → u ∈ U
  obsch : ∀ u, p ≤ u → u ≤ q → s (u % 2) ≤ u ∧ u ≤ t (u % 2)
  nach : ∀ π, π = 0 ∨ π = 1 → s π ≤ p + 1
  kon : ∀ π, π = 0 ∨ π = 1 → q - 1 ≤ t π

/-- Числа из `U` вне своего куска. -/
def lishnie (U : Finset ℤ) (s t : ℤ → ℤ) : Finset ℤ := U.filter fun u => u < s (u % 2) ∨ t (u % 2) < u

/-- Лемма 3 (на прямой): если с двух сторон лишних мало, а чисел в каждой чётности много, то это два куска. -/
def LemmaOtrezki : Prop := ∀ (U : Finset ℤ) (l p q r : ℤ) (N : ℕ), l ≤ p → p ≤ q → q ≤ r →
  (lishPravo U l q).card + (lishLevo U p r).card + (U.filter fun u => u < l ∨ r < u).card ≤ N →
  (∀ π, π = 0 ∨ π = 1 → N < (U.filter fun u => u % 2 = π).card) →
  ∃ s t : ℤ → ℤ, Kusok U l r p q s t ∧ (lishnie U s t).card ≤ N

/-- Лемма 4 (обе чётности на одном месте) с буквами вместо чисел. `L₁`, `L₂` потери строк c и c+1, `L₃` потери
столбца a, `N₁`, `N₂` лишние суммы и разности, длины кусков от `m` до `m + 2ρ`, `e` насколько столбцов больше,
чем строк. Θ = 2D + 2L₁, Φ = 2(2D + L₁ + e + N₁ + N₂) + 2L₃, D = N₁ + N₂ + L₁ + L₂. -/
def LemmaSerediny : Prop := ∀ (E F U V : Finset ℤ) (a b c t m ρ e : ℤ) (N₁ N₂ L₁ L₂ L₃ : ℤ) (s₁ t₁ s₂ t₂ : ℤ → ℤ),
  Nakryto E F U V → Kraya E a b → Kraya F c t → a < b → c < t → c + 1 ∈ F → t - c ≤ b - a →
  (E.card : ℤ) ≤ F.card + e → 0 ≤ e →
  potStr E U V a b c ≤ L₁ → potStr E U V a b (c + 1) ≤ L₂ → potStolb F U V c t a ≤ L₃ →
  Kusok U (a + c) (b + t) (a + t) (b + c) s₁ t₁ → Kusok V (c - b) (t - a) (t - b) (c - a) s₂ t₂ →
  ((lishnie U s₁ t₁).card : ℤ) ≤ N₁ → ((lishnie V s₂ t₂).card : ℤ) ≤ N₂ →
  (∀ π, π = 0 ∨ π = 1 → m ≤ t₁ π - s₁ π ∧ t₁ π - s₁ π ≤ m + 2 * ρ ∧ m ≤ t₂ π - s₂ π ∧ t₂ π - s₂ π ≤ m + 2 * ρ) →
  |(s₁ 0 + t₁ 0) - (s₁ 1 + t₁ 1)| ≤ 4 * ρ + (2 * (N₁ + N₂ + L₁ + L₂) + 2 * L₁)
    + (2 * (2 * (N₁ + N₂ + L₁ + L₂) + L₁ + e + N₁ + N₂) + 2 * L₃) + 2 ∧
  |(s₂ 0 + t₂ 0) - (s₂ 1 + t₂ 1)| ≤ 4 * ρ + 3 * (2 * (N₁ + N₂ + L₁ + L₂) + 2 * L₁)
    + (2 * (2 * (N₁ + N₂ + L₁ + L₂) + L₁ + e + N₁ + N₂) + 2 * L₃) + 2

/-- Потери двух противоположных строк и прямые мимо прямоугольника вместе не больше 2g; потери столбца тоже. -/
def LemmaPoteriKraya : Prop := ∀ (E F U V : Finset ℤ) (a b c t : ℤ), Nakryto E F U V → Kraya E a b → Kraya F c t →
  a < b → c < t →
  potStr E U V a b c + potStr E U V a b t + 2 * ((U.filter fun u => u < a + c ∨ b + t < u).card : ℤ)
    + 2 * ((V.filter fun v => v < c - b ∨ t - a < v).card : ℤ) ≤ 2 * zapas E F U V ∧
  potStolb F U V c t a ≤ 2 * zapas E F U V

/-! ## Финиш: ограниченный потенциал (теорема Ж1) -/

/-- ψ_R(z) = min(z², R²). -/
def psi (R z : ℚ) : ℚ := min (z ^ 2) (R ^ 2)

/-- Теорема Ж1 для одного ферзя: p = x - x₀, q = y - y₀. -/
def LemmaZh1 : Prop := ∀ R p q : ℚ, 2 * psi (R / 2) p + 2 * psi (R / 2) q ≤ psi R (p + q) + psi R (q - p)

/-- Нижняя оценка по разным целым числам, в явном виде. -/
def LemmaOsi : Prop := ∀ (X : Finset ℤ) (x₀ : ℚ) (R : ℕ), R + 1 ≤ X.card →
  (R : ℚ) * (R + 1) * (2 * R + 1) / 24 + ((X.card : ℚ) - R - 1) * R ^ 2 / 4 ≤ ∑ x ∈ X, psi ((R : ℚ) / 2) (x - x₀)

/-- Почти отрезок: в каждой чётности кусок не длиннее `M` чисел через 2, середины отличаются не больше чем на `Δ`
(здесь удвоенные), вне кусков не больше `N` чисел. -/
def PochtiOtrezok (U : Finset ℤ) (N M : ℕ) (Δ : ℤ) : Prop := ∃ s t : ℤ → ℤ,
  (∀ π, π = 0 ∨ π = 1 → s π % 2 = π ∧ t π % 2 = π ∧ s π ≤ t π ∧ t π - s π ≤ 2 * (M - 1)) ∧
  |(s 0 + t 0) - (s 1 + t 1)| ≤ 2 * Δ ∧ (lishnie U s t).card ≤ N

/-- Верхняя оценка по суммам или разностям. -/
def LemmaKuski : Prop := ∀ (U : Finset ℤ) (N M : ℕ) (Δ : ℤ) (R : ℚ), PochtiOtrezok U N M Δ →
  ∃ s₀ : ℚ, ∑ u ∈ U, psi R (u - s₀) ≤ 2 * ((M : ℚ) * (M ^ 2 - 1) / 3) + 2 * M * ((Δ : ℚ) / 2) ^ 2 + N * R ^ 2

/-- Сложение по ферзям: `X`, `Y`, `U`, `V` разные столбцы, строки, суммы и разности набора `C`. -/
def LemmaFerzi : Prop := ∀ (C : Finset (ℤ × ℤ)) (h : ℤ) (R s₀ d₀ : ℚ),
  2 * ∑ x ∈ C.image (fun c => c.1 - h), psi (R / 2) (x - (s₀ - d₀) / 2)
    + 2 * ∑ y ∈ C.image (fun c => c.2 - h), psi (R / 2) (y - (s₀ + d₀) / 2)
  ≤ ∑ u ∈ C.image (fun c => c.1 + c.2 - 2 * h), psi R (u - s₀) + ∑ v ∈ C.image (fun c => c.2 - c.1), psi R (v - d₀)
    + (((C.card : ℚ) - (C.image fun c => c.1 + c.2 - 2 * h).card) + ((C.card : ℚ) - (C.image fun c => c.2 - c.1).card))
      * R ^ 2

/-- Сплошные края: по 19 крайних свободных линий подряд с каждой стороны. -/
def SploshnyeKraya (A B : Finset ℤ) (a₁ a₂ b₁ b₂ : ℤ) : Prop :=
  ∀ i, 0 ≤ i → i ≤ 18 → a₁ + i ∈ A ∧ a₂ - i ∈ A ∧ b₁ + i ∈ B ∧ b₂ - i ∈ B

/-- **Теорема о сплошных краях** от k₀. -/
def SploshDo (k₀ : ℕ) : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (a₁ a₂ b₁ b₂ : ℤ), k₀ ≤ k → Narushitel k C →
  Kraya (svobStolbtsy k C) a₁ a₂ → Kraya (svobStroki k C) b₁ b₂ →
  SploshnyeKraya (svobStolbtsy k C) (svobStroki k C) a₁ a₂ b₁ b₂ → False

end Granica.Porog
