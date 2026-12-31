import Granica.Porog.Osnova10

/-!
# Лемма 20', пункт 1: строки p, p+m, p+2m

Доказано сильнее, чем в `LemmaTrojkaRavnye`: потери входят с множителем 1, а не 5, и только из середины,
условия `Kraya` и `m ≤ k` не нужны. Подъёмы G и классы по модулю `m` тоже не нужны.

Ход: у каждого места есть потенциал Ψ от -1 до 1, и в каждой точке
(столбец) - (улики) - (потеря) ≤ Ψ(x) - Ψ(x - m). В сумме по середине остаются только концы, это `2m`.
-/

namespace Granica.Porog

open Finset

private theorem ind01 (S : Finset ℤ) (x : ℤ) : ind S x = 0 ∨ ind S x = 1 := by
  unfold ind; split <;> simp

/-- Накрытая клетка: единица столбца не больше суммы двух единиц. -/
private theorem nakr {A B S D : Finset ℤ} (h : Nakryto A B S D) {y : ℤ} (hy : y ∈ B) (x : ℤ) :
    ind A x ≤ ind S (x + y) + ind D (y - x) := by
  by_cases hx : x ∈ A
  · have e1 : ind A x = 1 := by simp [ind, hx]
    rcases h x hx y hy with h1 | h1
    · have e2 : ind S (x + y) = 1 := by simp [ind, h1]
      rcases ind01 D (y - x) with h2 | h2 <;> omega
    · have e2 : ind D (y - x) = 1 := by simp [ind, h1]
      rcases ind01 S (x + y) with h2 | h2 <;> omega
  · have e1 : ind A x = 0 := by simp [ind, hx]
    rcases ind01 S (x + y) with h1 | h1 <;> rcases ind01 D (y - x) with h2 | h2 <;> omega

private theorem otkl_neotr {A B S D : Finset ℤ} (h : Nakryto A B S D) {p : ℤ} (hp : p ∈ B) (x : ℤ) :
    0 ≤ otkl A S D p x := by
  have := nakr h hp x
  unfold otkl; linarith

/-- Единица, если число равно данному. -/
private def e (y c : ℤ) : ℤ := if y = c then 1 else 0

/-- Перебор: `s0 s1 s2` это суммы в x, x+m, x+2m, а `d0 d1 d2` разности в x, x-m, x-2m. -/
private theorem perebor {s0 s1 s2 d0 d1 d2 c : ℤ} (h1 : s0 = 0 ∨ s0 = 1) (h2 : s1 = 0 ∨ s1 = 1)
    (h3 : s2 = 0 ∨ s2 = 1) (h4 : d0 = 0 ∨ d0 = 1) (h5 : d1 = 0 ∨ d1 = 1) (h6 : d2 = 0 ∨ d2 = 1)
    (h7 : c = 0 ∨ c = 1) (hp : c ≤ s0 + d0) (hq : c ≤ s1 + d1) :
    c ≤ e (s1 - d0) (-1) + e (s0 - d1) 1 + (e (s2 - d0) (-1) + e (s0 - d2) 1) + (s0 + d0 - c)
      + ((s1 - d0 + d0 * s1 * (s2 - d1)) - (s0 - d1 + d1 * s0 * (s1 - d2))) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl <;>
    rcases h7 with rfl | rfl <;> revert hp hq <;> decide

/-- Потенциал места. -/
private def Psi (S D : Finset ℤ) (p m x : ℤ) : ℤ :=
  ind S (x + (p + m)) - ind D (p - x)
    + ind D (p - x) * ind S (x + (p + m)) * (ind S (x + (p + 2 * m)) - ind D (p + m - x))

private theorem Psi_abs (S D : Finset ℤ) (p m x : ℤ) : |Psi S D p m x| ≤ 1 := by
  unfold Psi
  rcases ind01 S (x + (p + m)) with h1 | h1 <;> rcases ind01 D (p - x) with h2 | h2 <;>
    rcases ind01 S (x + (p + 2 * m)) with h3 | h3 <;> rcases ind01 D (p + m - x) with h4 | h4 <;>
    rw [h1, h2, h3, h4] <;> decide

/-- Неравенство в одной точке. -/
private theorem tochka {A B S D : Finset ℤ} (h : Nakryto A B S D) {p m : ℤ} (hp : p ∈ B) (hq : p + m ∈ B)
    (x : ℤ) :
    ind A x ≤ e (razn S D p (p + m) x) (-1) + e (razn S D p (p + m) (x - m)) 1
      + (e (razn S D p (p + 2 * m) x) (-1) + e (razn S D p (p + 2 * m) (x - 2 * m)) 1)
      + otkl A S D p x + (Psi S D p m x - Psi S D p m (x - m)) := by
  have a1 : x - m + (p + m) = x + p := by ring
  have a2 : p - (x - m) = p + m - x := by ring
  have a3 : x - 2 * m + (p + 2 * m) = x + p := by ring
  have a4 : p - (x - 2 * m) = p + 2 * m - x := by ring
  have a5 : x - m + (p + 2 * m) = x + (p + m) := by ring
  have a6 : p + m - (x - m) = p + 2 * m - x := by ring
  have := perebor (ind01 S (x + p)) (ind01 S (x + (p + m))) (ind01 S (x + (p + 2 * m)))
    (ind01 D (p - x)) (ind01 D (p + m - x)) (ind01 D (p + 2 * m - x)) (ind01 A x)
    (nakr h hp x) (nakr h hq x)
  simpa only [razn, otkl, Psi, a1, a2, a3, a4, a5, a6] using this

/-- Сумма шагов на `m` не больше `2m`: остаются только концы. -/
private theorem teleskop (G : ℤ → ℤ) (hG : ∀ x, |G x| ≤ 1) (a b m : ℤ) (hm : 0 ≤ m) :
    ∑ w ∈ Ioo a b, (G w - G (w - m)) ≤ 2 * m := by
  have e1 : ∑ w ∈ Ioo a b, G (w - m) = ∑ w ∈ Ioo (a - m) (b - m), G w := by
    apply sum_nbij' (fun w => w - m) (fun w => w + m)
    · intro y hy; rw [mem_Ioo] at hy ⊢; omega
    · intro y hy; rw [mem_Ioo] at hy ⊢; omega
    · intro y _; ring
    · intro y _; ring
    · intro y _; rfl
  rw [sum_sub_distrib, e1, ← sum_sdiff_sub_sum_sdiff]
  have konets : ∀ (T : Finset ℤ) (c : ℤ), T ⊆ Ico c (c + m) → |∑ w ∈ T, G w| ≤ m := by
    intro T c hT
    calc |∑ w ∈ T, G w| ≤ ∑ w ∈ T, |G w| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ T, 1 := sum_le_sum fun w _ => hG w
      _ = (T.card : ℤ) := by simp
      _ ≤ ((Ico c (c + m)).card : ℤ) := by exact_mod_cast card_le_card hT
      _ = m := by rw [Int.card_Ico]; omega
  have k1 := (abs_le.mp (konets (Ioo a b \ Ioo (a - m) (b - m)) (b - m) (by
    intro y hy; rw [mem_sdiff, mem_Ioo, mem_Ioo] at hy; rw [mem_Ico]; omega))).2
  have k2 := (abs_le.mp (konets (Ioo (a - m) (b - m) \ Ioo a b) (a - m + 1) (by
    intro y hy; rw [mem_sdiff, mem_Ioo, mem_Ioo] at hy; rw [mem_Ico]; omega))).1
  linarith

private theorem summa_e (M : Finset ℤ) (g : ℤ → ℤ) (c : ℤ) :
    ∑ x ∈ M, e (g x) c = ((M.filter fun x => g x = c).card : ℤ) := by
  unfold e; rw [← sum_filter]; simp

/-- Лемма 20', пункт 1, сильнее: множитель при потерях 1, потери только в середине. -/
theorem lemma_trojka_ravnye_sil : ∀ (k : ℕ) (A B S D : Finset ℤ) (a b p m : ℤ), Nakryto A B S D →
    p ∈ B → p + m ∈ B → 0 ≤ m →
    ((seredina k A a b).card : ℤ) ≤ dve k S D a b p m + dve k S D a b p (2 * m)
      + 2 * m + ∑ x ∈ Ioo (a + k) (b - k), otkl A S D p x := by
  intro k A B S D a b p m hN hp hq hm
  have h0 : ((seredina k A a b).card : ℤ) = ∑ x ∈ Ioo (a + k) (b - k), ind A x := by
    unfold ind
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext x
    simp only [seredina, mem_filter, mem_Ioo]
    tauto
  have h1 := sum_le_sum fun x (_ : x ∈ Ioo (a + (k : ℤ)) (b - k)) => tochka hN hp hq x
  simp only [sum_add_distrib] at h1
  rw [summa_e _ (fun x => razn S D p (p + m) x), summa_e _ (fun x => razn S D p (p + m) (x - m)),
    summa_e _ (fun x => razn S D p (p + 2 * m) x),
    summa_e _ (fun x => razn S D p (p + 2 * m) (x - 2 * m))] at h1
  have h2 := teleskop _ (Psi_abs S D p m) (a + k) (b - k) m hm
  simp only [dve]
  push_cast
  linarith

/-- Лемма 20', пункт 1. -/
theorem lemma_trojka_ravnye : LemmaTrojkaRavnye := by
  intro k A B S D a b p m hN _ hp hq hm _
  have h := lemma_trojka_ravnye_sil k A B S D a b p m hN hp hq (by omega)
  have h0 : 0 ≤ ∑ x ∈ Icc a b, otkl A S D p x := sum_nonneg fun x _ => otkl_neotr hN hp x
  have h1 : ∑ x ∈ Ioo (a + (k : ℤ)) (b - k), otkl A S D p x ≤ ∑ x ∈ Icc a b, otkl A S D p x := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx; rw [mem_Ioo] at hx; rw [mem_Icc]; omega
    · intro x _ _; exact otkl_neotr hN hp x
  linarith

#print axioms lemma_trojka_ravnye_sil
#print axioms lemma_trojka_ravnye

end Granica.Porog
