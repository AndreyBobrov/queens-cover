import Granica.Porog.Osnova

/-!
# Край прямоугольника: попадания диагоналей и точный баланс (porog.md, лемма 2.1)
-/

namespace Granica.Porog

open Finset

/-! ## Попадания -/

lemma v_granitse {a b c t x y : ℤ} : (x, y) ∈ granitsa a b c t ↔
    ((a ≤ x ∧ x ≤ b) ∧ c ≤ y ∧ y ≤ t) ∧ (x = a ∨ x = b ∨ y = c ∨ y = t) := by
  simp [granitsa]

/-- Нет точек на диагонали. -/
lemma popad_net {G : Finset (ℤ × ℤ)} {p : ℤ × ℤ → Prop} [DecidablePred p]
    (h : ∀ x y, (x, y) ∈ G → ¬p (x, y)) : ((G.filter p).card : ℤ) = 0 := by
  have : G.filter p = ∅ := by
    ext ⟨x, y⟩
    simpa using h x y
  simp [this]

/-- Ровно одна точка. -/
lemma popad_odna {G : Finset (ℤ × ℤ)} {p : ℤ × ℤ → Prop} [DecidablePred p] (u v : ℤ)
    (h : ∀ x y, ((x, y) ∈ G ∧ p (x, y)) ↔ (x = u ∧ y = v)) : ((G.filter p).card : ℤ) = 1 := by
  have : G.filter p = {(u, v)} := by
    ext ⟨x, y⟩
    simpa using h x y
  simp [this]

/-- Ровно две точки. -/
lemma popad_dve {G : Finset (ℤ × ℤ)} {p : ℤ × ℤ → Prop} [DecidablePred p] (u v u' v' : ℤ)
    (hr : u ≠ u' ∨ v ≠ v')
    (h : ∀ x y, ((x, y) ∈ G ∧ p (x, y)) ↔ ((x = u ∧ y = v) ∨ (x = u' ∧ y = v'))) :
    ((G.filter p).card : ℤ) = 2 := by
  have e : G.filter p = {(u, v), (u', v')} := by
    ext ⟨x, y⟩
    simpa using h x y
  have n : (u, v) ≠ (u', v') := by
    intro k
    rw [Prod.mk.injEq] at k
    omega
  rw [e, card_pair n]
  rfl

lemma popadS_znach {a b c t s : ℤ} (hab : a < b) (hct : c < t) :
    popadS a b c t s =
      if s < a + c ∨ b + t < s then 0 else if s = a + c ∨ s = b + t then 1 else 2 := by
  unfold popadS
  split_ifs with h1 h2
  · exact popad_net fun x y => by rw [v_granitse]; dsimp only; omega
  · rcases h2 with h2 | h2
    · exact popad_odna a c fun x y => by rw [v_granitse]; dsimp only; omega
    · exact popad_odna b t fun x y => by rw [v_granitse]; dsimp only; omega
  · -- нижняя правая точка и верхняя левая
    rcases le_or_gt (s - c) b with k | k <;> rcases le_or_gt a (s - t) with l | l
    · exact popad_dve (s - c) c (s - t) t (by omega) fun x y => by
        rw [v_granitse]; dsimp only; omega
    · exact popad_dve (s - c) c a (s - a) (by omega) fun x y => by
        rw [v_granitse]; dsimp only; omega
    · exact popad_dve b (s - b) (s - t) t (by omega) fun x y => by
        rw [v_granitse]; dsimp only; omega
    · exact popad_dve b (s - b) a (s - a) (by omega) fun x y => by
        rw [v_granitse]; dsimp only; omega

lemma popadD_znach {a b c t d : ℤ} (hab : a < b) (hct : c < t) :
    popadD a b c t d =
      if d < c - b ∨ t - a < d then 0 else if d = c - b ∨ d = t - a then 1 else 2 := by
  unfold popadD
  split_ifs with h1 h2
  · exact popad_net fun x y => by rw [v_granitse]; dsimp only; omega
  · rcases h2 with h2 | h2
    · exact popad_odna b c fun x y => by rw [v_granitse]; dsimp only; omega
    · exact popad_odna a t fun x y => by rw [v_granitse]; dsimp only; omega
  · -- нижняя левая точка и верхняя правая
    rcases le_or_gt a (c - d) with k | k <;> rcases le_or_gt (t - d) b with l | l
    · exact popad_dve (c - d) c (t - d) t (by omega) fun x y => by
        rw [v_granitse]; dsimp only; omega
    · exact popad_dve (c - d) c b (b + d) (by omega) fun x y => by
        rw [v_granitse]; dsimp only; omega
    · exact popad_dve a (a + d) (t - d) t (by omega) fun x y => by
        rw [v_granitse]; dsimp only; omega
    · exact popad_dve a (a + d) b (b + d) (by omega) fun x y => by
        rw [v_granitse]; dsimp only; omega

/-- Число попаданий диагонали в край. -/
theorem popadaniya : Popadaniya := fun _ _ _ _ _ hab hct =>
  ⟨popadS_znach hab hct, popadD_znach hab hct⟩

/-! ## Баланс -/

/-- Перестановка суммирования: точки, чья диагональ занята, считаем по диагоналям. -/
lemma summa_po_diagonalyam (G : Finset (ℤ × ℤ)) (W : Finset ℤ) (f : ℤ × ℤ → ℤ) :
    ∑ P ∈ G, ind W (f P) = ∑ s ∈ W, ((G.filter fun P => f P = s).card : ℤ) := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_ite_eq]
  rfl

/-- Точки края из E × F: низ и верх целиком, левая и правая стороны без углов. -/
lemma kray_kuski {E F : Finset ℤ} {a b c t : ℤ} (hE : Kraya E a b) (hF : Kraya F c t) :
    ((granitsa a b c t).filter fun P => P.1 ∈ E ∧ P.2 ∈ F) =
      E ×ˢ {c, t} ∪ {a, b} ×ˢ (F \ {c, t}) := by
  ext ⟨x, y⟩
  rw [mem_filter, v_granitse]
  simp only [mem_union, mem_product, mem_insert, mem_singleton, mem_sdiff]
  constructor
  · tauto
  · rintro (⟨hx, hy⟩ | ⟨hx, hy, -⟩)
    · have hyF : y ∈ F := by
        rcases hy with rfl | rfl
        exacts [hF.levyj, hF.pravyj]
      exact ⟨⟨⟨hE.mezhdu x hx, hF.mezhdu y hyF⟩, Or.inr (Or.inr hy)⟩, hx, hyF⟩
    · have hxE : x ∈ E := by
        rcases hx with rfl | rfl
        exacts [hE.levyj, hE.pravyj]
      refine ⟨⟨⟨hE.mezhdu x hxE, hF.mezhdu y hy⟩, ?_⟩, hxE, hy⟩
      tauto

/-- Точек края из E × F ровно 2|E| + 2|F| - 4. -/
lemma kray_schet {E F : Finset ℤ} {a b c t : ℤ} (hE : Kraya E a b) (hF : Kraya F c t)
    (hab : a < b) (hct : c < t) :
    (((granitsa a b c t).filter fun P => P.1 ∈ E ∧ P.2 ∈ F).card : ℤ)
      = 2 * E.card + 2 * F.card - 4 := by
  have hd : Disjoint (E ×ˢ ({c, t} : Finset ℤ)) (({a, b} : Finset ℤ) ×ˢ (F \ {c, t})) := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    exact (mem_sdiff.1 (mem_product.1 h2).2).2 (mem_product.1 h1).2
  have hs : ({c, t} : Finset ℤ) ⊆ F := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact hF.levyj
    · rw [mem_singleton.1 hy]; exact hF.pravyj
  have hk := card_le_card hs
  rw [card_pair hct.ne] at hk
  rw [kray_kuski hE hF, card_union_of_disjoint hd, card_product, card_product,
    card_sdiff_of_subset hs, card_pair hct.ne, card_pair hab.ne]
  omega

lemma ind_proizv (E F : Finset ℤ) (x y : ℤ) :
    ind E x * ind F y = if x ∈ E ∧ y ∈ F then 1 else 0 := by
  unfold ind
  split_ifs <;> simp_all

/-- Точный баланс на краю. -/
theorem kray_ravenstvo : KrayRavenstvo := by
  intro E F U V a b c t hE hF hab hct
  have hU : ∑ P ∈ granitsa a b c t, ind U (P.1 + P.2) = ∑ s ∈ U, popadS a b c t s :=
    summa_po_diagonalyam _ U fun P => P.1 + P.2
  have hV : ∑ P ∈ granitsa a b c t, ind V (P.2 - P.1) = ∑ d ∈ V, popadD a b c t d :=
    summa_po_diagonalyam _ V fun P => P.2 - P.1
  have hEF : ∑ P ∈ granitsa a b c t, ind E P.1 * ind F P.2 = 2 * E.card + 2 * F.card - 4 := by
    rw [← kray_schet hE hF hab hct, card_filter]
    push_cast
    exact sum_congr rfl fun P _ => ind_proizv E F P.1 P.2
  simp only [poterya, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [hU, hV, hEF]
  unfold zapas
  ring

end Granica.Porog

#print axioms Granica.Porog.popadaniya
#print axioms Granica.Porog.kray_ravenstvo
