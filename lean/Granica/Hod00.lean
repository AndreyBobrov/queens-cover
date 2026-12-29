import Granica.Bolshie00

/-!
# Вид 00 до границы 2345: программа конечного перебора

При 587 <= k < 640 остаются наборы с лишними ±t и ±u. Для каждой пары (k, a) сумма t² + u²
известна, и все такие пары (t, u) перебирает функция `hod` (два указателя навстречу).
Перебор выполняет ядро Lean (`decide +kernel`), новых аксиом он не добавляет.
Набор k = 599, a = 127, {t, u} = {734, 966} слишком тесный для общих оценок, он разобран
отдельно, точной суммой.
-/

namespace Granica

open Finset

/-- Перебор пар t <= u с t² + u² = N: у каждой должно выполняться `ch t u`. -/
def hod (N : ℕ) (ch : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, t, u => Nat.blt u t
  | f + 1, t, u =>
    if u < t then true
    else if t * t + u * u < N then hod N ch f (t + 1) u
    else if N < t * t + u * u then
      match u with
      | 0 => true
      | u' + 1 => hod N ch f t u'
    else ch t u && match u with
      | 0 => true
      | u' + 1 => hod N ch f (t + 1) u'

theorem hod_verno {N : ℕ} {ch : ℕ → ℕ → Bool} : ∀ (f t u : ℕ), hod N ch f t u = true →
    ∀ t' u', t ≤ t' → t' ≤ u' → u' ≤ u → t' * t' + u' * u' = N → ch t' u' = true := by
  intro f
  induction f with
  | zero =>
    intro t u h t' u' h1 h2 h3 _
    have : u < t := by simpa [hod] using h
    omega
  | succ f ih =>
    intro t u h t' u' h1 h2 h3 h4
    have m1 : t * t ≤ t' * t' := Nat.mul_le_mul h1 h1
    have m2 : u' * u' ≤ u * u := Nat.mul_le_mul h3 h3
    unfold hod at h
    split_ifs at h with c1 c2 c3
    · omega
    · refine ih _ _ h t' u' ?_ h2 h3 h4
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · subst e; omega
      · exact e
    · have hne : u' ≠ u := by rintro rfl; omega
      cases u with
      | zero => omega
      | succ w => exact ih _ _ h t' u' h1 h2 (by omega) h4
    · rw [Bool.and_eq_true] at h
      by_cases e : t' = t
      · subst e
        have : u' = u := by nlinarith
        subst this; exact h.1
      · have m3 : t * t < t' * t' := Nat.mul_self_lt_mul_self (by omega)
        have hne : u' ≠ u := by rintro rfl; omega
        have h5 := h.2
        cases u with
        | zero => omega
        | succ w => exact ih _ _ h5 t' u' (by omega) h2 (by omega) h4

/-- Нижняя оценка веса лишней линии в дробях: z >= 0, `kor`: короткая ли. -/
def oc (k z : ℕ) (kor : Bool) : ℚ :=
  let t : ℚ := (z : ℚ) / k
  let s : ℚ := 1052/10000 * t ^ 2
  if kor then
    if t < 10968/10000 then -s else 12249/20000 * (t - 10968/10000) ^ 2 - s
  else if t < 3/5 then 898/10000 + 12249/20000 * t ^ 2 - s
  else if t < 662172/1000000 then 3/10 - s
  else if t < 912/1000 then 4312/10000 - 21419/20000 * (t - 923/1000) ^ 2 - s - 1/1000
  else if t < 1 then 41/100 - s
  else 4102/10000 + 12249/20000 * (t - 10968/10000) ^ 2 - s

/-- Левая часть неравенства `nerav00` минус правая. -/
def zapas (k a t u : ℕ) : ℚ :=
  let kor0 : Bool := decide (2 * a ≤ 2 * (k - a) + 1)
  let v : ℚ := if kor0 then 2 * (k : ℚ) - 4 * a + 1 else 4 * (a : ℚ) - 1 - 2 * k
  let w : ℕ → ℚ := fun z => oc k z (if kor0 then z % 2 == 0 else z % 2 == 1)
  2 * (2 * (k : ℚ) * (2201475/10000000) + 2104/10000 - 65/100 / k)
    + 2 * (k * (379378/1000000 + 181725/1000000) + 2899/10000 * -1
      - 51/400 * (-1 - (v - 11547/10000 * k)) ^ 2 / k - 5/10 / k)
    + 2 * w t + 2 * w u - (2 * k + 1)

/-- Пара годится, если запас положительный или это особый набор. -/
def ch00 (k a t u : ℕ) : Bool :=
  decide (0 < zapas k a t u) || (k == 599 && a == 127 && t == 734 && u == 966)

/-- Проверка одной пары (k, a). -/
def prov00 (k a : ℕ) : Bool :=
  let T := 4 * k * (k + 1) * (2 * k + 1)
  let B := 8 * (a - 1) * a * (2 * a - 1) + 4 * (k - a) * (4 * (k - a) * (k - a) - 1)
  if T < B then true
  else if 48 * k * k < T - B then true
  else if (T - B) % 6 == 0 then hod ((T - B) / 6) (ch00 k a) (4 * k + 3) 0 (2 * k) else true

def prov00k (k : ℕ) : Bool := (List.range k).all fun j => prov00 k (j + 1)

end Granica
