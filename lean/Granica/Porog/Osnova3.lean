import Granica.Porog.Osnova2

/-!
# Порог: формулировки третьего круга (коллапс и промежуток между строками)

Тексты для людей: `dokazatelstva/kraya.md` (лемма 11), `porog2m.md` (теорема K', лемма G).
Доказательств здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Нарушитель: 2k+1 ферзей накрывают доску n = 4k+1, но условия чётности нет. -/
def Narushitel (k : ℕ) (C : Finset (ℤ × ℤ)) : Prop :=
  C.card = 2 * k + 1 ∧ Nakryvaet (4 * k + 1) C ∧ ¬ SUsloviemO (4 * k + 1) C

/-- Столбцы середины: дальше k от обоих крайних. -/
def seredina (k : ℕ) (A : Finset ℤ) (a b : ℤ) : Finset ℤ := A.filter fun x => a + k < x ∧ x < b - k

/-- Класс столбца `x` по модулю `m` на строке `p` чист: во всём классе на [a,b] нет потерь. -/
def ChistKlass (A S D : Finset ℤ) (a b p m x : ℤ) : Prop :=
  ∀ z, a ≤ z → z ≤ b → z % m = x % m → otkl A S D p z = 0

/-- Оценка перелива плюсов для строк `p` и `p + m`: столбцов левее b - k, накрытых на строке `p` суммой,
но не разностью строки `p + m`, в чистых классах не больше `Psi`. -/
def Pereliv (k : ℕ) (A S D : Finset ℤ) (a b p m Psi : ℤ) : Prop :=
  ∀ X : Finset ℤ, (∀ x ∈ X, a ≤ x ∧ x < b - k ∧ ChistKlass A S D a b p m x ∧ x + p ∈ S ∧ p + m - x ∉ D) →
    (X.card : ℤ) ≤ Psi

/-- Лемма 19 в точке: три строки p < q < r не могут согласованно накрыть чистый свободный столбец. -/
def TriStroki : Prop := ∀ (A S D : Finset ℤ) (p q r x : ℤ), x ∈ A → otkl A S D p x = 0 →
  razn S D p q (x - (q - p)) = 0 → razn S D p r x = 0 → razn S D q r x = 0 → False

/-- Лемма 20 в точке: строки p, p+u, p+v, p+u+v. -/
def TrojkaUV : Prop := ∀ (A S D : Finset ℤ) (p u v x : ℤ), x ∈ A →
  otkl A S D p x = 0 → otkl A S D p (x - u) = 0 → otkl A S D p (x + u) = 0 →
  (x + p ∈ S → razn S D p (p + u) (x - u) = 0 → razn S D p (p + u + v) (x - (u + v)) = 0 →
    razn S D p (p + v) (x - (u + v)) = 0 → False) ∧
  (x + p ∉ S → razn S D p (p + u) x = 0 → razn S D p (p + u + v) x = 0 →
    razn S D p (p + v) (x + u) = 0 → False)

end Granica.Porog
