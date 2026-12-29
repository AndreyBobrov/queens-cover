import Granica.Tsentr
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Наборы линий с повторами

Набор линий одного семейства это `Q.val.map f`: по одной линии на каждого ферзя, с повторами.
Если линии из конечного множества `F` заняты все, набор равен `F` плюс лишние.
Здесь же множества `chet a` (чётные |z| < 2a) и `nech b` (нечётные |z| < 2b), их число, сумма
и сумма квадратов.
-/

namespace Granica

open Finset

/-- Обязательные линии и лишние. -/
theorem lishnie {α : Type*} (Q : Finset α) (f : α → ℤ) (F : Finset ℤ)
    (h : ∀ z ∈ F, ∃ q ∈ Q, f q = z) :
    ∃ E : Multiset ℤ, Q.val.map f = F.val + E ∧ F.card + Multiset.card E = Q.card := by
  have hle : F.val ≤ Q.val.map f := by
    rw [Multiset.le_iff_subset F.nodup]
    intro z hz
    obtain ⟨q, hq, rfl⟩ := h z hz
    exact Multiset.mem_map_of_mem f hq
  obtain ⟨E, hE⟩ := Multiset.le_iff_exists_add.mp hle
  refine ⟨E, hE, ?_⟩
  have := congrArg Multiset.card hE
  simp only [Multiset.card_map, Multiset.card_add] at this
  exact this.symm

/-- Сумма по ферзям, записанная через набор линий: обязательные плюс лишние. -/
theorem sum_po_liniyam {α : Type*} {Q : Finset α} {f : α → ℤ} {F : Finset ℤ} {E : Multiset ℤ}
    (h : Q.val.map f = F.val + E) {M : Type*} [AddCommMonoid M] (g : ℤ → M) :
    ∑ q ∈ Q, g (f q) = ∑ z ∈ F, g z + (E.map g).sum := by
  have h1 : ∑ q ∈ Q, g (f q) = ((Q.val.map f).map g).sum := by rw [Multiset.map_map]; rfl
  rw [h1, h, Multiset.map_add, Multiset.sum_add]; rfl

/-- Чётные z с |z| < 2a. -/
def chet (a : ℕ) : Finset ℤ := (Ioo (-(a : ℤ)) a).image (fun i => 2 * i)

/-- Нечётные z с |z| < 2b. -/
def nech (b : ℕ) : Finset ℤ := (Ico (-(b : ℤ)) b).image (fun i => 2 * i + 1)

theorem mem_chet {a : ℕ} {z : ℤ} : z ∈ chet a ↔ z % 2 = 0 ∧ |z| < 2 * (a : ℤ) := by
  simp only [chet, mem_image, mem_Ioo, abs_lt]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨z / 2, by omega, by omega⟩

theorem mem_nech {b : ℕ} {z : ℤ} : z ∈ nech b ↔ z % 2 = 1 ∧ |z| < 2 * (b : ℤ) := by
  simp only [nech, mem_image, mem_Ico, abs_lt]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨z / 2, by omega, by omega⟩

theorem card_chet (a : ℕ) : (chet a).card = 2 * a - 1 := by
  rw [chet, card_image_of_injective _ (fun x y h => by simpa using h), Int.card_Ioo]; omega

theorem card_nech (b : ℕ) : (nech b).card = 2 * b := by
  rw [nech, card_image_of_injective _ (fun x y h => by simpa using h), Int.card_Ico]; omega

theorem disj_chet_nech (a b : ℕ) : Disjoint (chet a) (nech b) := by
  rw [Finset.disjoint_left]; intro z h1 h2
  rw [mem_chet] at h1; rw [mem_nech] at h2; omega

theorem chet_succ (a : ℕ) : chet (a + 2) = insert (2 * (a + 1 : ℤ)) (insert (-(2 * (a + 1 : ℤ))) (chet (a + 1))) := by
  ext z; simp only [mem_insert, mem_chet, abs_lt]; push_cast; omega

theorem nech_succ (b : ℕ) : nech (b + 1) = insert (2 * (b : ℤ) + 1) (insert (-(2 * (b : ℤ) + 1)) (nech b)) := by
  ext z; simp only [mem_insert, mem_nech, abs_lt]; push_cast; omega

/-- Сумма любой функции по `chet`, шаг. -/
theorem sum_chet_succ {M : Type*} [AddCommMonoid M] (f : ℤ → M) (a : ℕ) :
    ∑ z ∈ chet (a + 2), f z
      = f (2 * (a + 1 : ℤ)) + (f (-(2 * (a + 1 : ℤ))) + ∑ z ∈ chet (a + 1), f z) := by
  rw [chet_succ, sum_insert, sum_insert]
  · simp only [mem_chet, abs_lt]; push_cast; omega
  · simp only [mem_insert, mem_chet, abs_lt]; push_cast; omega

theorem sum_nech_succ {M : Type*} [AddCommMonoid M] (f : ℤ → M) (b : ℕ) :
    ∑ z ∈ nech (b + 1), f z
      = f (2 * (b : ℤ) + 1) + (f (-(2 * (b : ℤ) + 1)) + ∑ z ∈ nech b, f z) := by
  rw [nech_succ, sum_insert, sum_insert]
  · simp only [mem_nech, abs_lt]; omega
  · simp only [mem_insert, mem_nech, abs_lt]; omega

theorem chet_zero : chet 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro z hz
  rw [mem_chet, abs_lt] at hz; omega

theorem chet_one : chet 1 = {0} := by
  ext z; simp only [mem_chet, abs_lt, mem_singleton]; push_cast; omega

theorem nech_zero : nech 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro z hz
  rw [mem_nech, abs_lt] at hz; omega

theorem sum_chet (a : ℕ) : ∑ z ∈ chet a, z = 0 := by
  match a with
  | 0 => rw [chet_zero, sum_empty]
  | 1 => rw [chet_one, sum_singleton]
  | a + 2 => rw [sum_chet_succ, sum_chet (a + 1)]; ring

theorem sum_nech (b : ℕ) : ∑ z ∈ nech b, z = 0 := by
  induction b with
  | zero => rw [nech_zero, sum_empty]
  | succ b ih => rw [sum_nech_succ, ih]; ring

/-- Трижды сумма квадратов чётных |z| < 2a. -/
theorem sq_chet (a : ℕ) : 3 * ∑ z ∈ chet a, z ^ 2 = 4 * ((a : ℤ) - 1) * a * (2 * a - 1) := by
  match a with
  | 0 => rw [chet_zero, sum_empty]; simp
  | 1 => rw [chet_one, sum_singleton]; simp
  | a + 2 =>
    have ih := sq_chet (a + 1)
    rw [sum_chet_succ]; push_cast at ih ⊢; linear_combination ih

/-- Трижды сумма квадратов нечётных |z| < 2b. -/
theorem sq_nech (b : ℕ) : 3 * ∑ z ∈ nech b, z ^ 2 = 2 * (b : ℤ) * (4 * b ^ 2 - 1) := by
  induction b with
  | zero => rw [nech_zero, sum_empty]; simp
  | succ b ih => rw [sum_nech_succ]; push_cast at ih ⊢; linear_combination ih

end Granica
