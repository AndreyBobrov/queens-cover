import Granica.Porog.Osnova11

/-!
# Край не решётка: формулировки (`dokazatelstva/reshetka.md`)

Свободные линии у угла не могут идти с шагом d от 2 до 60, даже с пятью дырами. Доказательств здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Места строки `c` между `a` и `b`, накрытые разностями (Q в тексте). -/
def mestaRaz (V : Finset ℤ) (a b c : ℤ) : Finset ℤ := (Icc a b).filter fun x => c - x ∈ V

/-- Места внутренних кусков: шагами `2d` влево до края `a` встречается место без разности. -/
def vnutr (V : Finset ℤ) (a b c d : ℤ) : Finset ℤ :=
  (mestaRaz V a b c).filter fun x => ∃ w ∈ Icc a x, (x - w) % (2 * d) = 0 ∧ c - w ∉ V

/-- Пункт 1: на нижней строке не меньше k-4 мест накрыто разностями. -/
def LemmaRaznostiNiza : Prop := ∀ (k : ℕ) (E F U V : Finset ℤ) (a b c t : ℤ), Nakryto E F U V →
  Kraya E a b → Kraya F c t → 2 * k ≤ E.card → 2 * k ≤ F.card → U.card ≤ 2 * k + 1 → V.card ≤ 2 * k + 1 →
  (k : ℤ) - 4 ≤ (mestaRaz V a b c).card

/-- Пункт 2: во внутренних кусках вместе не больше 6(22+d) мест. -/
def LemmaKuskiShag : Prop := ∀ (E F U V : Finset ℤ) (a b c d : ℤ), Nakryto E F U V → Kraya E a b → 1 ≤ d →
  c ∈ F → c + d ∈ F → c + 2 * d ∈ F → ((Icc (3 : ℤ) 29).filter fun j => c + j * d ∉ F).card ≤ 5 →
  potStr E U V a b c ≤ 8 → potStr E U V a b (c + d) ≤ 14 →
  ((vnutr V a b c d).card : ℤ) ≤ 6 * (22 + d)

/-- Пункт 3: в хвостовых кусках вне класса `a` вместе не больше 12 мест. Посторонние столбцы считаем только те,
что накрыты на строке `c` разностями. -/
def LemmaHvosty : Prop := ∀ (E F U V : Finset ℤ) (a b c d : ℤ), Nakryto E F U V → c ∈ F → 1 ≤ d →
  potStr E U V a b c ≤ 8 →
  (E.filter fun x => a ≤ x ∧ x < a + 26 * d ∧ (x - a) % d ≠ 0 ∧ c - x ∈ V).card ≤ 4 →
  (((mestaRaz V a b c \ vnutr V a b c d).filter fun x => (x - a) % d ≠ 0).card : ℤ) ≤ 12

/-- Места класса `a` по модулю `d`, накрытые разностями. -/
def mestaKlassa (V : Finset ℤ) (a b c d : ℤ) : Finset ℤ := (mestaRaz V a b c).filter fun x => (x - a) % d = 0

/-- Пункт 4: таких мест не больше m(d). Для d = 2 и для d от 3 до 5 нужны неотрицательные запасы классов. -/
def LemmaMestaKlassa : Prop := ∀ (k : ℕ) (E F U V : Finset ℤ) (a b c t d : ℤ), Linii k E F U V → 20 ≤ k →
  Kraya E a b → Kraya F c t → 1 ≤ d →
  d * (mestaKlassa V a b c d).card ≤ 4 * k + d ∧
  ((∀ r s, 0 ≤ r → r < d → 0 ≤ s → s < d → 0 ≤ zapasKlassov E F U V d r s) →
    (potStr E U V a b c ≤ 8 → d * (mestaKlassa V a b c d).card ≤ 2 * k + 2 + 10 * d) ∧
    (d = 2 → 2 * ((mestaKlassa V a b c d).card : ℤ) ≤ k + 26))

/-- Нет пустых классов по модулям от 2 до 5 уже при k >= 587 (первая ступень леммы 3.2). -/
def LemmaNetPustyh : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (m : ℤ), 587 ≤ k → Narushitel k C → 2 ≤ m → m ≤ 5 →
  pustyhKlassov (svobStolbtsy k C) m = 0 ∧ pustyhKlassov (svobStroki k C) m = 0

/-- **Теорема о решётке** от k₀. -/
def ReshetkaDo (k₀ : ℕ) : Prop := ∀ (k : ℕ) (C : Finset (ℤ × ℤ)) (a b c t d : ℤ), k₀ ≤ k → Narushitel k C →
  Kraya (svobStolbtsy k C) a b → Kraya (svobStroki k C) c t → 2 ≤ d → d ≤ 60 →
  c + d ∈ svobStroki k C → c + 2 * d ∈ svobStroki k C →
  ((Icc (3 : ℤ) 29).filter fun j => c + j * d ∉ svobStroki k C).card ≤ 5 →
  ((svobStroki k C).filter fun y => c < y ∧ y < c + d).card ≤ 2 →
  ((svobStolbtsy k C).filter fun x => a ≤ x ∧ x < a + 26 * d ∧ (x - a) % d ≠ 0 ∧ c - x ∈ zanRaznosti C).card ≤ 4 →
  False

end Granica.Porog
