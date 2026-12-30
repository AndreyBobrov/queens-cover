import Granica.Porog.Osnova2
import Granica.Porog.Polovina

/-!
# Леммы 9 и 10 (`LemmaLishnie`, `LemmaDalyokie`)

Текст для людей: `dokazatelstva/kraya.md`. Обе леммы применяют факт 1 (`zapas_neotr`):
в лемме 9 к набору без лишних прямых, в лемме 10 к четырём углам прямоугольника.
-/

namespace Granica.Porog

open Finset

/-- Факт 1 для непустых множеств, края называть не нужно. -/
private lemma fakt1 {E F U V : Finset ℤ} (hN : Nakryto E F U V) (hE : E.Nonempty)
    (hF : F.Nonempty) : E.card + F.card ≤ U.card + V.card + 2 :=
  zapas_neotr hN ⟨E.min'_mem hE, E.max'_mem hE, fun x hx => ⟨E.min'_le x hx, E.le_max' x hx⟩⟩
    ⟨F.min'_mem hF, F.max'_mem hF, fun x hx => ⟨F.min'_le x hx, F.le_max' x hx⟩⟩

/-! ## Лемма 9 -/

/-- Клетка на сумме с малым отступом: её разность центральная, и отступ разности велик. -/
private lemma summa_mala {a₁ a₂ b₁ b₂ R x y : ℤ} (hx : a₁ ≤ x ∧ x ≤ a₂) (hy : b₁ ≤ y ∧ y ≤ b₂)
    (h3 : |(a₂ - a₁) - (b₂ - b₁)| ≤ 3) (hR : 2 * R ≤ a₂ - a₁)
    (h : 2 * min (x + y - a₁ - b₁) (a₂ + b₂ - (x + y)) < 2 * R - 3) :
    |2 * (y - x) - (b₁ + b₂ - a₁ - a₂)| < 2 * R ∧
      ¬ 2 * min (y - x - b₁ + a₂) (b₂ - a₁ - (y - x)) < 2 * R - 3 := by
  rw [abs_le] at h3
  rw [abs_lt]
  omega

/-- То же для клетки на разности с малым отступом. -/
private lemma raznost_mala {a₁ a₂ b₁ b₂ R x y : ℤ} (hx : a₁ ≤ x ∧ x ≤ a₂) (hy : b₁ ≤ y ∧ y ≤ b₂)
    (h3 : |(a₂ - a₁) - (b₂ - b₁)| ≤ 3) (hR : 2 * R ≤ a₂ - a₁)
    (h : 2 * min (y - x - b₁ + a₂) (b₂ - a₁ - (y - x)) < 2 * R - 3) :
    |2 * (x + y) - (a₁ + a₂ + b₁ + b₂)| < 2 * R ∧
      ¬ 2 * min (x + y - a₁ - b₁) (a₂ + b₂ - (x + y)) < 2 * R - 3 := by
  rw [abs_le] at h3
  rw [abs_lt]
  omega

/-- Лемма 9: лишних прямых не больше запаса. -/
theorem lemma_lishnie : LemmaLishnie := by
  intro A B S D a₁ a₂ b₁ b₂ R hN hA hB _ _ h3 hR hS hD
  have hN' : Nakryto A B
      (S.filter fun s => ¬ 2 * min (s - a₁ - b₁) (a₂ + b₂ - s) < 2 * R - 3)
      (D.filter fun d => ¬ 2 * min (d - b₁ + a₂) (b₂ - a₁ - d) < 2 * R - 3) := by
    intro x hx y hy
    have hx' := hA.mezhdu x hx
    have hy' := hB.mezhdu y hy
    rcases hN x hx y hy with h | h
    · by_cases hm : 2 * min (x + y - a₁ - b₁) (a₂ + b₂ - (x + y)) < 2 * R - 3
      · obtain ⟨h1, h2⟩ := summa_mala hx' hy' h3 hR hm
        exact Or.inr (mem_filter.2 ⟨hD _ h1, h2⟩)
      · exact Or.inl (mem_filter.2 ⟨h, hm⟩)
    · by_cases hm : 2 * min (y - x - b₁ + a₂) (b₂ - a₁ - (y - x)) < 2 * R - 3
      · obtain ⟨h1, h2⟩ := raznost_mala hx' hy' h3 hR hm
        exact Or.inl (mem_filter.2 ⟨hS _ h1, h2⟩)
      · exact Or.inr (mem_filter.2 ⟨h, hm⟩)
  have h1 := zapas_neotr hN' hA hB
  have h2 := card_filter_add_card_filter_not (s := S)
    (fun s => 2 * min (s - a₁ - b₁) (a₂ + b₂ - s) < 2 * R - 3)
  have h4 := card_filter_add_card_filter_not (s := D)
    (fun d => 2 * min (d - b₁ + a₂) (b₂ - a₁ - d) < 2 * R - 3)
  unfold zapas
  omega

/-! ## Лемма 10 -/

/-- Занятые и пустые места отрезка из k+1 чисел. -/
private lemma kraj_schet (k : ℕ) (A : Finset ℤ) (u v : ℤ) (h : v = u + k) :
    (A ∩ Icc u v).card + (Icc u v \ A).card = k + 1 := by
  have h1 := card_sdiff_add_card_inter (Icc u v) A
  rw [inter_comm (Icc u v) A, Int.card_Icc] at h1
  omega

/-- Прямые делятся на близкие, далёкие справа и далёкие слева от центра `c/2`. -/
private lemma tri_chasti (S : Finset ℤ) (c r : ℤ) (hr : 0 ≤ r) :
    (S.filter fun s => |2 * s - c| ≤ r).card + (S.filter fun s => r < 2 * s - c).card
        + (S.filter fun s => 2 * s - c < -r).card = S.card ∧
      (S.filter fun s => r < |2 * s - c|).card
        = (S.filter fun s => r < 2 * s - c).card + (S.filter fun s => 2 * s - c < -r).card := by
  have h1 := card_filter_add_card_filter_not (s := S) (fun s => |2 * s - c| ≤ r)
  simp only [not_le] at h1
  have h2 : (S.filter fun s => r < |2 * s - c|)
      = (S.filter fun s => r < 2 * s - c) ∪ (S.filter fun s => 2 * s - c < -r) := by
    ext s
    simp only [mem_filter, mem_union, lt_abs]
    constructor
    · rintro ⟨hs, h | h⟩
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, by omega⟩
    · rintro (⟨hs, h⟩ | ⟨hs, h⟩)
      · exact ⟨hs, Or.inl h⟩
      · exact ⟨hs, Or.inr (by omega)⟩
  have h3 : Disjoint (S.filter fun s => r < 2 * s - c) (S.filter fun s => 2 * s - c < -r) := by
    rw [disjoint_left]
    intro s hs hs'
    have h4 := (mem_filter.1 hs).2
    have h5 := (mem_filter.1 hs').2
    omega
  have h4 := card_union_of_disjoint h3
  rw [← h2] at h4
  omega

/-- Факт 1 для угла `I × J`: достаточно прямых с условиями `p` и `q`. -/
private lemma ugol {A B S D I J : Finset ℤ} (hN : Nakryto A B S D) (p q : ℤ → Prop)
    [DecidablePred p] [DecidablePred q] {a b : ℤ} (ha : a ∈ A) (hb : b ∈ B) (haI : a ∈ I)
    (hbJ : b ∈ J) (hp : ∀ x ∈ I, ∀ y ∈ J, p (x + y)) (hq : ∀ x ∈ I, ∀ y ∈ J, q (y - x)) :
    (A ∩ I).card + (B ∩ J).card ≤ (S.filter p).card + (D.filter q).card + 2 := by
  refine fakt1 ?_ ⟨a, mem_inter.2 ⟨ha, haI⟩⟩ ⟨b, mem_inter.2 ⟨hb, hbJ⟩⟩
  intro x hx y hy
  obtain ⟨hxA, hxI⟩ := mem_inter.1 hx
  obtain ⟨hyB, hyJ⟩ := mem_inter.1 hy
  rcases hN x hxA y hyB with h | h
  · exact Or.inl (mem_filter.2 ⟨h, hp x hxI y hyJ⟩)
  · exact Or.inr (mem_filter.2 ⟨h, hq x hxI y hyJ⟩)

/-- Лемма 10: далёких прямых не больше `2E + 4`. -/
theorem lemma_dalyokie : LemmaDalyokie := by
  intro k A B S D a₁ a₂ b₁ b₂ hL hA hB h3 hWH
  have hN := hL.nakryto
  have hSk := hL.razS
  have hDk := hL.razD
  clear hL
  rw [abs_le] at h3
  -- четыре угла: левый верхний, правый нижний, левый нижний, правый верхний
  have u1 := ugol hN (I := Icc a₁ (a₁ + k)) (J := Icc (b₂ - k) b₂)
    (fun s => |2 * s - (a₁ + a₂ + b₁ + b₂)| ≤ 2 * (k + 2 : ℤ))
    (fun d => 2 * (k + 2 : ℤ) < 2 * d - (b₁ + b₂ - a₁ - a₂)) hA.levyj hB.pravyj
    (mem_Icc.2 (by omega)) (mem_Icc.2 (by omega))
    (fun x hx y hy => by rw [mem_Icc] at hx hy; rw [abs_le]; omega)
    (fun x hx y hy => by rw [mem_Icc] at hx hy; omega)
  have u2 := ugol hN (I := Icc (a₂ - k) a₂) (J := Icc b₁ (b₁ + k))
    (fun s => |2 * s - (a₁ + a₂ + b₁ + b₂)| ≤ 2 * (k + 2 : ℤ))
    (fun d => 2 * d - (b₁ + b₂ - a₁ - a₂) < -(2 * (k + 2 : ℤ))) hA.pravyj hB.levyj
    (mem_Icc.2 (by omega)) (mem_Icc.2 (by omega))
    (fun x hx y hy => by rw [mem_Icc] at hx hy; rw [abs_le]; omega)
    (fun x hx y hy => by rw [mem_Icc] at hx hy; omega)
  have u3 := ugol hN (I := Icc a₁ (a₁ + k)) (J := Icc b₁ (b₁ + k))
    (fun s => 2 * s - (a₁ + a₂ + b₁ + b₂) < -(2 * (k + 2 : ℤ)))
    (fun d => |2 * d - (b₁ + b₂ - a₁ - a₂)| ≤ 2 * (k + 2 : ℤ)) hA.levyj hB.levyj
    (mem_Icc.2 (by omega)) (mem_Icc.2 (by omega))
    (fun x hx y hy => by rw [mem_Icc] at hx hy; omega)
    (fun x hx y hy => by rw [mem_Icc] at hx hy; rw [abs_le]; omega)
  have u4 := ugol hN (I := Icc (a₂ - k) a₂) (J := Icc (b₂ - k) b₂)
    (fun s => 2 * (k + 2 : ℤ) < 2 * s - (a₁ + a₂ + b₁ + b₂))
    (fun d => |2 * d - (b₁ + b₂ - a₁ - a₂)| ≤ 2 * (k + 2 : ℤ)) hA.pravyj hB.pravyj
    (mem_Icc.2 (by omega)) (mem_Icc.2 (by omega))
    (fun x hx y hy => by rw [mem_Icc] at hx hy; omega)
    (fun x hx y hy => by rw [mem_Icc] at hx hy; rw [abs_le]; omega)
  have e1 := kraj_schet k A a₁ (a₁ + k) rfl
  have e2 := kraj_schet k A (a₂ - k) a₂ (by omega)
  have e3 := kraj_schet k B b₁ (b₁ + k) rfl
  have e4 := kraj_schet k B (b₂ - k) b₂ (by omega)
  have tS := tri_chasti S (a₁ + a₂ + b₁ + b₂) (2 * (k + 2 : ℤ)) (by omega)
  have tD := tri_chasti D (b₁ + b₂ - a₁ - a₂) (2 * (k + 2 : ℤ)) (by omega)
  unfold pustye pustyeKraya
  clear hN hA hB h3 hWH
  omega

end Granica.Porog

#print axioms Granica.Porog.lemma_lishnie
#print axioms Granica.Porog.lemma_dalyokie
