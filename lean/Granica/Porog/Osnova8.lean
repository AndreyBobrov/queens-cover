import Granica.Porog.Osnova7

/-!
# Порог 320 001: формулировки седьмого круга (коллапс при меньших k и три строки подряд)

Тексты для людей: `dokazatelstva/porog2m.md` (лемма 15'', теорема K'), `dokazatelstva/porog320.md` (теорема T3).
Доказательств здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Лемма 15'' с постоянной `c` (раньше c = 2000). `H` занятые строки среди 1..34, `N` места с потерями. -/
def BezPromezhutkaDo (c : ℕ) : Prop := ∀ (W : ℤ) (A H N : Finset ℤ) (S D : ℤ → Prop),
  2 * H.card + N.card ≤ 8 →
  (∀ u, 0 ≤ u → u ≤ W → u ∉ N → (u ∈ A → (S u ∧ ¬D u) ∨ (¬S u ∧ D u)) ∧ (u ∉ A → ¬S u ∧ ¬D u)) →
  (∀ u ∈ A, ∀ i, 1 ≤ i → i ≤ 34 → i ∉ H → S (u + i) ∨ D (u - i)) →
  (∀ v, 0 ≤ v → v + 33 ≤ W → ∃ j, 0 ≤ j ∧ j ≤ 33 ∧ v + j ∈ A) →
  ((Icc 0 W) \ A).card ≤ c

/-- Теорема K' (коллапс) от k₀: достаточно, чтобы пустых мест в краях было не больше k - 43. -/
def KollapsDo (k₀ : ℕ) : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (a₁ a₂ b₁ b₂ : ℤ), k₀ ≤ k → Narushitel k C →
  Kraya (svobStolbtsy k C) a₁ a₂ → Kraya (svobStroki k C) b₁ b₂ →
  pustye k (svobStolbtsy k C) (svobStroki k C) a₁ a₂ b₁ b₂ + 43 ≤ k → False

/-- То же через середины: у нарушителя m_A + m_B > k - 47. -/
def SeredinaDo (k₀ : ℕ) : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (a₁ a₂ b₁ b₂ : ℤ), k₀ ≤ k → Narushitel k C →
  Kraya (svobStolbtsy k C) a₁ a₂ → Kraya (svobStroki k C) b₁ b₂ →
  k < (seredina k (svobStolbtsy k C) a₁ a₂).card + (seredina k (svobStroki k C) b₁ b₂).card + 47

/-- X = R_f + 2R_{f+1} + R_{f+2}: потери трёх строк подряд. -/
def triPoteri (E U V : Finset ℤ) (a b f : ℤ) : ℤ :=
  ∑ x ∈ Icc a b, otkl E U V f x + 2 * ∑ x ∈ Icc a b, otkl E U V (f + 1) x + ∑ x ∈ Icc a b, otkl E U V (f + 2) x

/-- Теорема T3, шаг 1: мест, где суммы на строках f и f+2 различаются, не больше X+2. -/
def LemmaTriPodryad : Prop := ∀ (E F U V : Finset ℤ) (a b f : ℤ), Nakryto E F U V → Kraya E a b →
  f ∈ F → f + 1 ∈ F → f + 2 ∈ F →
  (((Icc a b).filter fun x => ¬(x + f ∈ U ↔ x + (f + 2) ∈ U)).card : ℤ) ≤ triPoteri E U V a b f + 2

/-- Теорема T3, шаг 3: столбцов середины не больше потерь строки `s`, испорченных столбцов δ(X+2)/2
и столбцов с G ≠ 0 для пары (s, q). Здесь `s` это f или f+1, δ = q - s чётно. -/
def TeoremaTri : Prop := ∀ (k : ℕ) (E F U V : Finset ℤ) (a b f s q : ℤ), Nakryto E F U V → Kraya E a b →
  f ∈ F → f + 1 ∈ F → f + 2 ∈ F → (s = f ∨ s = f + 1) → s < q → (q - s) % 2 = 0 → q - s ≤ k →
  2 * ((seredina k E a b).card : ℤ) ≤ 2 * ∑ x ∈ Icc a b, otkl E U V s x + (q - s) * (triPoteri E U V a b f + 2)
    + 2 * ((Ioo (a + k) (b - k)).filter fun x => razn U V s q x ≠ 0).card

end Granica.Porog
