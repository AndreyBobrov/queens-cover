import Granica.Porog.Osnova9

/-!
# Порог: формулировки девятого круга (лемма 20' и лемма 19)

Тексты для людей: `dokazatelstva/porog960.md` (раздел 3), `dokazatelstva/porog400.md` (конец раздела 5),
`dokazatelstva/porog7.md` (лемма 19). Доказательств здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Середина без сдвига для строк `p` и `p + m`: мест, где G(x) = -1, и мест, где G(x - m) = +1, вместе. -/
def dve (k : ℕ) (S D : Finset ℤ) (a b p m : ℤ) : ℕ :=
  ((Ioo (a + k) (b - k)).filter fun x => razn S D p (p + m) x = -1).card
    + ((Ioo (a + k) (b - k)).filter fun x => razn S D p (p + m) (x - m) = 1).card

/-- Лемма H без сдвига: слагаемого 2m² нет. Условия те же, что в `LemmaH`. -/
def LemmaHDve : Prop := ∀ (k R : ℕ) (A B S D : Finset ℤ) (a b p m P₁ P₂ Byu : ℤ) (Q : ℚ), Nakryto A B S D →
  Kraya A a b → b - a ≤ 4 * k → p ∈ B → p + m ∈ B → 1 ≤ m →
  ∑ x ∈ Icc a b, otkl A S D p x ≤ R →
  PerelivMinus k A S D a b p m P₁ → PerelivMinus k (otr A) D S (-b) (-a) p m P₂ →
  sverhN k A m + sverhN k (B.filter (p ≤ ·)) m + sverhI k S m + sverhI k D m ≤ Byu →
  (∀ n₁ n₂ : ℕ, n₁ + n₂ ≤ R → ∃ (j₁ j₂ : ℕ) (c₁ c₂ : ℚ), Ves j₁ n₁ c₁ ∧ Ves j₂ n₂ c₂ ∧ c₁ + c₂ ≤ Q ∧
    3 * ((j₁ : ℚ) + j₂) ≤ Q) →
  ((2 * m * (dve k S D a b p m : ℤ) : ℤ) : ℚ)
    ≤ ((P₁ + P₂ + R * (2 * k + 30 * m + 60) : ℤ) : ℚ) + Q * Byu

/-- Лемма 20', пункт 2 (строки p, p+u, p+v, p+u+v): столбцов середины не больше, чем мест без сдвига
для трёх расстояний, ещё 2(u+v) у границ середины и по три на каждую потерю строки `p`. -/
def LemmaTrojkaChislo : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a b p u v : ℤ), Nakryto A B S D → Kraya A a b →
  p ∈ B → 1 ≤ u → u ≤ k → 1 ≤ v →
  ((seredina k A a b).card : ℤ) ≤ dve k S D a b p u + dve k S D a b p v + dve k S D a b p (u + v)
    + 2 * (u + v) + 3 * ∑ x ∈ Icc a b, otkl A S D p x

/-- Лемма 20', пункт 1 (строки p, p+m, p+2m): второй раз расстояние `m` не считается, вместо него подъёмы G,
их не больше одного на класс и ещё одного на потерю, каждого из двух видов. -/
def LemmaTrojkaRavnye : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a b p m : ℤ), Nakryto A B S D → Kraya A a b →
  p ∈ B → p + m ∈ B → 1 ≤ m → m ≤ k →
  ((seredina k A a b).card : ℤ) ≤ dve k S D a b p m + dve k S D a b p (2 * m)
    + 2 * m + 5 * ∑ x ∈ Icc a b, otkl A S D p x

/-- Лемма 19 (любые три строки p < q < r): каждый столбец середины или с потерей на строке `p`,
или G не ноль хотя бы для одной из трёх пар. -/
def LemmaTriStrokiChislo : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a b p q r : ℤ), Nakryto A B S D → Kraya A a b →
  p ∈ B →
  ((seredina k A a b).card : ℤ) ≤ ∑ x ∈ Icc a b, otkl A S D p x
    + ((Ioo (a + k) (b - k)).filter fun x => razn S D p q (x - (q - p)) ≠ 0).card
    + ((Ioo (a + k) (b - k)).filter fun x => razn S D p r x ≠ 0).card
    + ((Ioo (a + k) (b - k)).filter fun x => razn S D q r x ≠ 0).card

end Granica.Porog
