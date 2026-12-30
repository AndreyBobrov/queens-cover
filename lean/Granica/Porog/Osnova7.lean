import Granica.Porog.Osnova6

/-!
# Порог 400 001: формулировки шестого круга (лемма G* и граница расстояний)

Тексты для людей: `dokazatelstva/porog400.md` (раздел 1 «минус L», раздел 6, лемма 1).
Доказательств здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Потери-суммы левой стороны на строках строго между `l` и `r`. -/
def levyeS (S : Finset ℤ) (a l r : ℤ) : ℤ := (((Ioo l r).filter fun y => a + y ∈ S).card : ℤ)

/-- Потери-разности левой стороны на строках строго между `l` и `r`. -/
def levyeD (D : Finset ℤ) (a l r : ℤ) : ℤ := (((Ioo l r).filter fun y => y - a ∈ D).card : ℤ)

/-- «Минус L»: потери левой стороны там, где свободных строк нет, вместе с низом и верхом.
Низ можно взять и по строке `p`, и по самой нижней строке `c`. -/
def LemmaPoteriSleva : Prop := ∀ (E F U V : Finset ℤ) (a b c t p l r : ℤ), Nakryto E F U V →
  Kraya E a b → Kraya F c t → a < b → p ∈ F → p < t → p ≤ l → r ≤ t →
  (∀ y ∈ F, ¬(l < y ∧ y < r)) →
  levyeS U a l r + levyeD V a l r + ∑ x ∈ Icc a b, otkl E U V p x + ∑ x ∈ Icc a b, otkl E U V t x
    ≤ 2 * (zapas E F U V + (F.filter (· < p)).card) ∧
  levyeS U a l r + levyeD V a l r + ∑ x ∈ Icc a b, otkl E U V c x + ∑ x ∈ Icc a b, otkl E U V t x
    ≤ 2 * zapas E F U V

/-- Как `Pereliv`, но класс места `x` чист только справа: от `x - m` до `b`. -/
def PerelivPravyj (k : ℕ) (A S D : Finset ℤ) (a b p m Psi : ℤ) : Prop :=
  ∀ X : Finset ℤ, (∀ x ∈ X, a ≤ x ∧ x < b - k ∧
    (∀ z, x - m ≤ z → z ≤ b → z % m = x % m → otkl A S D p z = 0) ∧ x + p ∈ S ∧ p + m - x ∉ D) →
    (X.card : ℤ) ≤ Psi

/-- Лемма G* (промежуток между строками). Строки `p`, `p+m`, `p+G` свободны, между отступами `h` и `G` свободных
строк нет. `v` первый свободный столбец правее `a+h`, он не дальше `a+h+ms` (это даёт лемма C).
`Lb` потери строки `p`, `Ll` потери левой стороны на пустых строках, `s` число уцелевших номеров.
Если промежуток длиннее 2h+ms, то он почти до самого края: s(W-k-G-h-ms) ≤ Q, где Q не меньше m'·Ψ(m')
для всех расстояний m' ≤ m от `p` до свободных строк. -/
def LemmaGZv : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a b p m G h ms v Lb Ll Q s : ℤ) (Psi : ℤ → ℤ),
  Nakryto A B S D → Kraya A a b → p ∈ B → p + m ∈ B → p + G ∈ B → 1 ≤ m → 2 * m ≤ h → 2 * h + ms < G →
  (∀ y ∈ B, p + h < y → p + G ≤ y) →
  v ∈ A → a + h < v → v ≤ a + h + ms → (∀ x ∈ A, a + h < x → v ≤ x) →
  ∑ x ∈ Icc a b, otkl A S D p x ≤ Lb →
  levyeS S a (p + h) (p + G) + levyeD D a (p + h) (p + G) ≤ Ll →
  1 ≤ s →
  (s + Lb + 2 * Ll ≤ (B.filter fun y => p ≤ y ∧ y < p + m).card ∨
    s + 2 * Lb + Ll ≤ (B.filter fun y => p ≤ y ∧ y < p + m).card) →
  (∀ m', 1 ≤ m' → m' ≤ m → p + m' ∈ B → PerelivPravyj k A S D a b p m' (Psi m') ∧ m' * Psi m' ≤ Q) →
  s * ((b - a) - k - G - h - ms) ≤ Q

/-- Равномерность до m ≤ (c/10000)·n: пустых классов не больше одной восьмой.
При c = 20 это `LemmaRavnomernost`, для порога 400 001 нужно c = 39, теорема F даёт c = 107. -/
def RavnomernostDo (c : ℤ) : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (m : ℤ), 15000 ≤ k → Narushitel k C →
  1 ≤ m → 10000 * m ≤ c * (4 * k + 1) →
  8 * (pustyhKlassov (svobStolbtsy k C) m : ℤ) ≤ m ∧ 8 * (pustyhKlassov (svobStroki k C) m : ℤ) ≤ m

/-- Неотрицательность запаса до той же границы. -/
def ZapasDo (c : ℤ) : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (m : ℤ), 15000 ≤ k → Narushitel k C →
  1 ≤ m → 10000 * m ≤ c * (4 * k + 1) →
  ZapasNeotr (svobStolbtsy k C) (svobStroki k C) (zanSummy k C) (zanRaznosti C) m

/-- Из равномерности следует неотрицательность запаса (граница любая до 107). -/
def LemmaZapasIzRavnomernosti : Prop := ∀ c : ℤ, c ≤ 107 → RavnomernostDo c → ZapasDo c

end Granica.Porog
