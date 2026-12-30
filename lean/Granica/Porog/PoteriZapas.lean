import Granica.Porog.Osnova7
import Granica.Porog.Klassy16

/-!
# «Минус L» для левой стороны и запас из равномерности (porog400.md, разделы 1 и 2)

`lemma_poteri_sleva`: часть края из низа, верха и левой стороны на пустых строках.
`zapas_iz_pustyh`: если пустых классов не больше одной восьмой и 7m + 20 < k, то запас неотрицателен
для всех пар классов. Отсюда `lemma_zapas_iz_ravnomernosti`.
-/

namespace Granica.Porog

open Finset

/-! ## Потери слева -/

/-- Низ `p`, верх `t` и левая сторона на строках строго между `l` и `r`, где `F` пусто. -/
private theorem levaya_storona (h1 : KrayChast) {E F U V : Finset ℤ} {a b p t l r : ℤ}
    (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F p t) (hab : a < b) (hpt : p < t)
    (hl : p ≤ l) (hr : r ≤ t) (hno : ∀ y ∈ F, ¬(l < y ∧ y < r)) :
    levyeS U a l r + levyeD V a l r + ∑ x ∈ Icc a b, otkl E U V p x + ∑ x ∈ Icc a b, otkl E U V t x
      ≤ 2 * zapas E F U V := by
  have hT : ({a} ×ˢ Ioo l r ∪ Icc a b ×ˢ {p}) ∪ Icc a b ×ˢ {t} ⊆ granitsa a b p t := by
    rintro ⟨x, y⟩ h
    simp only [granitsa, mem_union, mem_product, mem_singleton, mem_Ioo, mem_Icc, mem_filter] at h ⊢
    omega
  have h5 := (h1 E F U V a b p t hN hE hF hab hpt).2 _ hT
  have d1 : Disjoint ({a} ×ˢ Ioo l r) (Icc a b ×ˢ {p}) := by
    rw [disjoint_left]; rintro ⟨x, y⟩ h h'
    simp only [mem_product, mem_singleton, mem_Ioo] at h h'; omega
  have d2 : Disjoint ({a} ×ˢ Ioo l r ∪ Icc a b ×ˢ {p}) (Icc a b ×ˢ {t}) := by
    rw [disjoint_left]; rintro ⟨x, y⟩ h h'
    simp only [mem_union, mem_product, mem_singleton, mem_Ioo] at h h'; omega
  have bok : ∑ y ∈ Ioo l r, poterya E F U V (a, y) = levyeS U a l r + levyeD V a l r := by
    unfold levyeS levyeD
    rw [natCast_card_filter, natCast_card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    have h0 : y ∉ F := fun h => hno y h (mem_Ioo.1 hy)
    simp only [poterya, ind, h0, ite_false, mul_zero, sub_zero]
  have niz : ∀ y ∈ F, ∑ x ∈ Icc a b, poterya E F U V (x, y) = ∑ x ∈ Icc a b, otkl E U V y x := by
    intro y hy
    refine sum_congr rfl fun x _ => ?_
    simp only [poterya, otkl, ind, hy, ite_true, mul_one]
  rw [sum_union d2, sum_union d1] at h5
  simp only [sum_product, sum_singleton] at h5
  rwa [bok, niz p hF.levyj, niz t hF.pravyj] at h5

/-- «Минус L» для левой стороны. -/
theorem lemma_poteri_sleva (h1 : KrayChast) : LemmaPoteriSleva := by
  intro E F U V a b c t p l r hN hE hF hab hp hpt hl hr hno
  have hcp : c ≤ p := (hF.mezhdu p hp).1
  refine ⟨?_, levaya_storona h1 hN hE hF hab (hcp.trans_lt hpt) (hcp.trans hl) hr hno⟩
  have hK : Kraya (F.filter (p ≤ ·)) p t :=
    ⟨mem_filter.2 ⟨hp, le_rfl⟩, mem_filter.2 ⟨hF.pravyj, hpt.le⟩,
      fun x hx => ⟨(mem_filter.1 hx).2, (hF.mezhdu x (mem_filter.1 hx).1).2⟩⟩
  have h := levaya_storona h1 (fun x hx y hy => hN x hx y (mem_filter.1 hy).1) hE hK hab hpt hl hr
    fun y hy => hno y (mem_filter.1 hy).1
  have hz : zapas E (F.filter (p ≤ ·)) U V = zapas E F U V + (F.filter (· < p)).card := by
    have h := card_filter_add_card_filter_not (s := F) (p ≤ ·)
    simp only [not_le] at h
    unfold zapas
    rw [← h]; push_cast; ring
  rwa [hz] at h

/-! ## Запас из равномерности -/

/-- Пустых классов не больше одной восьмой и `7m + 20 < k`: запас неотрицателен для всех пар. -/
theorem zapas_iz_pustyh {k : ℕ} {A B S D : Finset ℤ} (h : Linii k A B S D) {m : ℤ} (hm : 1 ≤ m)
    (hmk : 7 * m + 20 < k) (ha : 8 * (pustyhKlassov A m : ℤ) ≤ m)
    (hb : 8 * (pustyhKlassov B m : ℤ) ≤ m) : ZapasNeotr A B S D m := by
  intro r t hr hr' ht ht'
  have ost : ∀ x : ℤ, x % m ∈ Ico 0 m := fun x =>
    mem_Ico.2 ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
  have hs := (klassy_niz h hm ha hb (ost (r + t))).1
  have hd := (klassy_niz h hm ha hb (ost (t - r))).2
  have hA := (klassy_verh h hm ha hb (mem_Ico.2 ⟨hr, hr'⟩)).1
  have hB := (klassy_verh h hm ha hb (mem_Ico.2 ⟨ht, ht'⟩)).2
  -- один класс прямых не больше суммы двух классов диагоналей и ещё 2
  have dve : ∀ c : ℤ, 7 * m * c ≤ 16 * k + 16 + 14 * m →
      c ≤ (klass S m ((r + t) % m)).card + (klass D m ((t - r) % m)).card + 2 := by
    intro c hc
    have h7 : 0 < m * ((klass S m ((r + t) % m)).card + (klass D m ((t - r) % m)).card + 2 - c + 1) := by
      linarith
    have h8 := (mul_pos_iff_of_pos_left (by omega : 0 < m)).1 h7
    omega
  rcases (klass A m r).eq_empty_or_nonempty with ha0 | ha0
  · have := dve _ hB
    unfold zapasKlassov
    rw [ha0, card_empty]
    push_cast; linarith
  rcases (klass B m t).eq_empty_or_nonempty with hb0 | hb0
  · have := dve _ hA
    unfold zapasKlassov
    rw [hb0, card_empty]
    push_cast; linarith
  exact zapas_nepustyh h.nakryto ha0 hb0

/-- Из равномерности до `c/10000` следует неотрицательность запаса до той же границы. -/
theorem lemma_zapas_iz_ravnomernosti (h1 : Svedenie2) : LemmaZapasIzRavnomernosti := by
  intro c hc hR k C m hk hC hm hmk
  obtain ⟨ha, hb⟩ := hR k C m hk hC hm hmk
  have h2 : c * (4 * k + 1) ≤ 107 * (4 * (k : ℤ) + 1) := mul_le_mul_of_nonneg_right hc (by positivity)
  exact zapas_iz_pustyh (h1 k C (by omega) hC.1 hC.2.1 hC.2.2) hm (by omega) ha hb

end Granica.Porog

#print axioms Granica.Porog.lemma_poteri_sleva
#print axioms Granica.Porog.lemma_zapas_iz_ravnomernosti
