import Granica.Porog.Osnova4

/-!
# Порог 400 001: формулировки пятого круга

Текст для людей: `dokazatelstva/porog400.md` (леммы 1, 3, 4 и лемма C).
Дробей нет: вместо N₀ = 2k/m всё умножено на m. Доказательств здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Запас неотрицателен для всех пар классов, включая пустые. -/
def ZapasNeotr (A B S D : Finset ℤ) (m : ℤ) : Prop :=
  ∀ r t, 0 ≤ r → r < m → 0 ≤ t → t < m → 0 ≤ zapasKlassov A B S D m r t

/-- Лемма 1, шаг 4 (точные размеры классов): |A_r|, |B_r| ≤ N₀+2+2/m, |S_r|, |D_r| ≥ N₀-2-4/m.
Граница для m сюда не входит: она нужна только для `ZapasNeotr`. -/
def LemmaRazmery : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (m : ℤ), Linii k A B S D → 1 ≤ m →
  ZapasNeotr A B S D m → ∀ r, 0 ≤ r → r < m →
  m * (klass A m r).card ≤ 2 * k + 2 + 2 * m ∧
  m * (klass B m r).card ≤ 2 * k + 2 + 2 * m ∧
  2 * k ≤ m * (klass S m r).card + 2 * m + 4 ∧
  2 * k ≤ m * (klass D m r).card + 2 * m + 4

/-- Лемма 4 (общий бюджет), умноженная на m: κ = 4 + 10/m. `B'` строки не ниже `y`. -/
def LemmaByudzhet : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (m y : ℤ), Linii k A B S D → 1 ≤ m →
  ZapasNeotr A B S D m →
  ∑ r ∈ Ico 0 m, (max 0 (2 * k - m * (klass A m r).card - (4 * m + 10))
      + max 0 (2 * k - m * (klass (B.filter (y ≤ ·)) m r).card - (4 * m + 10))
      + max 0 (m * (klass S m r).card - 2 * k - (4 * m + 10))
      + max 0 (m * (klass D m r).card - 2 * k - (4 * m + 10)))
    ≤ m * (2 * m + (B.filter (· < y)).card + 2)

/-- Классов по модулю q-p, где G где-нибудь не ноль, не больше 2(g + номер строки q) минус потери
верхней строки `t` (лемма A1 с «минус L»). -/
def LemmaDveStrokiVerh : Prop := ∀ (E F U V : Finset ℤ) (a b c t p q : ℤ), Nakryto E F U V →
  Kraya E a b → Kraya F c t → a < b → p ∈ F → q ∈ F → p < q → q < t →
  ((((Icc a b).filter fun x => razn U V p q x ≠ 0 ∨ razn U V p q (x - (q - p)) ≠ 0).image
    (· % (q - p))).card : ℤ) + ∑ x ∈ Icc a b, otkl E U V t x
      ≤ 2 * (zapas E F U V + (F.filter (· < q)).card)

/-- Лемма 3 (далёкие строки). `N` мест класса в середине не больше, `h` столько мест середины даёт один конец.
Потери строки `p` стоят `N`, концы стоят `h`. -/
def LemmaDalnie : Prop := ∀ (k : ℕ) (E F U V : Finset ℤ) (a b c t p q N h : ℤ), Nakryto E F U V →
  Kraya E a b → Kraya F c t → a < b → p ∈ F → q ∈ F → p < q → q < t →
  0 ≤ h → N ≤ 2 * h →
  (∀ r, (((Ioo (a + k) (b - k)).filter (· % (q - p) = r)).card : ℤ) ≤ N) →
  (∀ r, ((klass E (q - p) r).card : ℤ) + 1 ≤ h + ((Icc a (a + k)).filter (· % (q - p) = r)).card) →
  (∀ r, ((klass E (q - p) r).card : ℤ) + 1 ≤ h + ((Icc (b - k) b).filter (· % (q - p) = r)).card) →
  (((Ioo (a + k) (b - k)).filter fun x => razn U V p q x ≠ 0).card : ℤ)
    ≤ (2 * (zapas E F U V + (F.filter (· < q)).card) - ∑ x ∈ Icc a b, otkl E U V p x
        - ∑ x ∈ Icc a b, otkl E U V t x) * h + (∑ x ∈ Icc a b, otkl E U V p x) * N ∧
  (((Ioo (a + k) (b - k)).filter fun x => razn U V p q (x - (q - p)) ≠ 0).card : ℤ)
    ≤ (2 * (zapas E F U V + (F.filter (· < q)).card) - ∑ x ∈ Icc a b, otkl E U V p x
        - ∑ x ∈ Icc a b, otkl E U V t x) * h + (∑ x ∈ Icc a b, otkl E U V p x) * N

/-- Лемма C (у края столбцы не имеют длинных промежутков). Строки `p` и `p+m` свободны, `Lb` потери строки `p`,
`s` число уцелевших номеров. Промежуток столбцов от отступа `h` до `g` длиннее `m` невозможен. -/
def LemmaC : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ) (a b p m g h Lb Psi s : ℤ), Nakryto A B S D →
  Kraya A a b → 2 * k ≤ A.card → p ∈ B → p + m ∈ B → 1 ≤ m → 0 ≤ h → a + g ∈ A → h + m < g →
  (∀ x ∈ A, a + h < x → a + g ≤ x) →
  ∑ x ∈ Icc a b, otkl A S D p x ≤ Lb →
  1 ≤ s → s + 1 + 2 * Lb ≤ (B.filter fun y => p ≤ y ∧ y < p + m).card →
  Pereliv k A S D a b p m Psi → m * Psi ≤ s * (k - h - m - 2) → False

end Granica.Porog
