import Granica.Opredeleniya
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Prod

/-!
# Центральные координаты и три вида

Начало координат переносится в центр доски n = 4k+1, номера идут от -2k до 2k.
Если ферзей меньше 2k+1, добавляем лишних: накрытие от этого не портится.
Остаются виды 00, 11 и 10 (вид 01 получается из 10 отражением).
-/

namespace Granica

/-- Ровно 2k+1 ферзей на доске 4k+1 с началом координат в центре, накрыто всё. -/
structure Rasstanovka (k : ℕ) (Q : Finset Kletka) : Prop where
  chislo : Q.card = 2 * k + 1
  doska : ∀ q ∈ Q, |q.1| ≤ 2 * (k : ℤ) ∧ |q.2| ≤ 2 * (k : ℤ)
  nakryto : ∀ x y : ℤ, |x| ≤ 2 * (k : ℤ) → |y| ≤ 2 * (k : ℤ) →
    ∃ q ∈ Q, q.1 = x ∨ q.2 = y ∨ q.2 - q.1 = y - x ∨ q.1 + q.2 = x + y

/-- Заняты все столбцы чётности p. -/
def StolbtsyChetnosti (k : ℕ) (Q : Finset Kletka) (p : ℤ) : Prop :=
  ∀ x : ℤ, |x| ≤ 2 * (k : ℤ) → x % 2 = p → ∃ q ∈ Q, q.1 = x

/-- Заняты все строки чётности p. -/
def StrokiChetnosti (k : ℕ) (Q : Finset Kletka) (p : ℤ) : Prop :=
  ∀ y : ℤ, |y| ≤ 2 * (k : ℤ) → y % 2 = p → ∃ q ∈ Q, q.2 = y

/-- Отражение относительно главной диагонали. -/
theorem Rasstanovka.otrazit {k : ℕ} {Q : Finset Kletka} (h : Rasstanovka k Q) :
    Rasstanovka k (Q.image Prod.swap) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Prod.swap_injective, h.chislo]
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(h.doska r hr).2, (h.doska r hr).1⟩
  · intro x y hx hy
    obtain ⟨q, hq, hl⟩ := h.nakryto y x hy hx
    refine ⟨q.swap, Finset.mem_image_of_mem _ hq, ?_⟩
    simp only [Prod.fst_swap, Prod.snd_swap]
    omega

/-- Клеток на доске хватает, чтобы дополнить набор до 2k+1 ферзей. -/
theorem dopolnit (k : ℕ) (C : Finset Kletka) (hC : ∀ c ∈ C, NaDoske (4 * k + 1) c)
    (hn : C.card ≤ 2 * k + 1) :
    ∃ B : Finset Kletka, C ⊆ B ∧ (∀ c ∈ B, NaDoske (4 * k + 1) c) ∧ B.card = 2 * k + 1 := by
  let D : Finset Kletka := Finset.Ico (0 : ℤ) (4 * k + 1 : ℕ) ×ˢ Finset.Ico (0 : ℤ) (4 * k + 1 : ℕ)
  have hmem : ∀ c, c ∈ D ↔ NaDoske (4 * k + 1) c := by
    intro c; simp only [D, Finset.mem_product, Finset.mem_Ico, NaDoske]; tauto
  have hD : 2 * k + 1 ≤ D.card := by
    simp only [D, Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]; nlinarith
  obtain ⟨B, h1, h2, h3⟩ :=
    Finset.exists_subsuperset_card_eq (fun c hc => (hmem c).mpr (hC c hc)) hn hD
  exact ⟨B, h1, fun c hc => (hmem c).mp (h2 hc), h3⟩

/-- Теорема сводится к трём видам в центральных координатах. -/
theorem svedenie (N : ℕ)
    (h00 : ∀ k Q, N < k → Rasstanovka k Q → StolbtsyChetnosti k Q 0 → StrokiChetnosti k Q 0 → False)
    (h11 : ∀ k Q, N < k → Rasstanovka k Q → StolbtsyChetnosti k Q 1 → StrokiChetnosti k Q 1 → False)
    (h10 : ∀ k Q, N < k → Rasstanovka k Q → StolbtsyChetnosti k Q 1 → StrokiChetnosti k Q 0 → False)
    (k : ℕ) (C : Finset Kletka) (hk : N < k) (h : SUsloviemO (4 * k + 1) C) :
    2 * k + 1 < C.card := by
  by_contra hn
  obtain ⟨⟨hb, hcov⟩, p, q, hp, hq⟩ := h
  obtain ⟨B, hCB, hB, hBn⟩ := dopolnit k C hb (not_lt.mp hn)
  let f : Kletka → Kletka := fun z => (z.1 - 2 * k, z.2 - 2 * k)
  have hf : Function.Injective f := by
    intro a b hab
    simp only [f, Prod.mk.injEq] at hab
    exact Prod.ext (by omega) (by omega)
  have hQ : Rasstanovka k (B.image f) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hf, hBn]
    · intro r hr
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
      have := hB c hc
      simp only [NaDoske] at this
      push_cast at this
      simp only [f, abs_le]
      omega
    · intro x y hx hy
      rw [abs_le] at hx hy
      obtain ⟨c, hc, hl⟩ := hcov (x + 2 * k, y + 2 * k)
        (by simp only [NaDoske]; push_cast; omega)
      refine ⟨f c, Finset.mem_image_of_mem _ (hCB hc), ?_⟩
      simp only [ObshchayaLiniya] at hl
      simp only [f]
      omega
  have hcol : StolbtsyChetnosti k (B.image f) p.val := by
    intro x hx hxp
    rw [abs_le] at hx
    obtain ⟨c, hc, hl⟩ := hp (x + 2 * k) (by omega) (by push_cast; omega) (by omega)
    exact ⟨f c, Finset.mem_image_of_mem _ (hCB hc), by simp only [f]; omega⟩
  have hrow : StrokiChetnosti k (B.image f) q.val := by
    intro x hx hxp
    rw [abs_le] at hx
    obtain ⟨c, hc, hl⟩ := hq (x + 2 * k) (by omega) (by push_cast; omega) (by omega)
    exact ⟨f c, Finset.mem_image_of_mem _ (hCB hc), by simp only [f]; omega⟩
  have hp2 := p.isLt
  have hq2 := q.isLt
  rcases (show p.val = 0 ∨ p.val = 1 by omega) with hp0 | hp0 <;>
    rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq0 <;>
    rw [hp0] at hcol <;> rw [hq0] at hrow
  · exact h00 k _ hk hQ hcol hrow
  · refine h10 k _ hk hQ.otrazit ?_ ?_
    · intro x hx hxp
      obtain ⟨c, hc, hl⟩ := hrow x hx (by simpa using hxp)
      exact ⟨c.swap, Finset.mem_image_of_mem _ hc, hl⟩
    · intro x hx hxp
      obtain ⟨c, hc, hl⟩ := hcol x hx (by simpa using hxp)
      exact ⟨c.swap, Finset.mem_image_of_mem _ hc, hl⟩
  · exact h10 k _ hk hQ hcol hrow
  · exact h11 k _ hk hQ hcol hrow

end Granica
