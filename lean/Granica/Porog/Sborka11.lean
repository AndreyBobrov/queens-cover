import Granica.Porog.Osnova12
import Granica.Porog.PoteriZapas

/-!
# Край не решётка: сборка (`dokazatelstva/reshetka.md`, пункт 5)
-/

namespace Granica.Porog

open Finset

/-- Потери свободной строки неотрицательны. -/
theorem potStr_neotr {E F U V : Finset ℤ} (h : Nakryto E F U V) (a b : ℤ) {y : ℤ} (hy : y ∈ F) :
    0 ≤ potStr E U V a b y := by
  refine sum_nonneg fun x _ => ?_
  have := fun hx => h x hx y hy
  unfold otkl ind
  by_cases h1 : x + y ∈ U <;> by_cases h2 : y - x ∈ V <;> by_cases h3 : x ∈ E <;> simp_all

/-- Потери строки не больше удвоенного запаса прямоугольника, где она нижняя. -/
theorem potStr_niz (h7 : LemmaPoteriKraya) {E F U V : Finset ℤ} (h : Nakryto E F U V) {a b c t : ℤ}
    (hA : Kraya E a b) (hB : Kraya F c t) (hab : a < b) (hct : c < t) :
    potStr E U V a b c ≤ 2 * zapas E F U V := by
  have := (h7 E F U V a b c t h hA hB hab hct).1
  have := potStr_neotr h a b hB.pravyj
  omega

/-- Места с разностями: внутренние куски, хвосты вне класса `a` и класс `a`. -/
theorem mesta_na_chasti (V : Finset ℤ) (a b c d : ℤ) :
    (mestaRaz V a b c).card ≤ (vnutr V a b c d).card
      + ((mestaRaz V a b c \ vnutr V a b c d).filter fun x => (x - a) % d ≠ 0).card
      + (mestaKlassa V a b c d).card := by
  refine (card_le_card (t := (vnutr V a b c d ∪ (mestaRaz V a b c \ vnutr V a b c d).filter fun x => (x - a) % d ≠ 0)
    ∪ mestaKlassa V a b c d) fun x hx => ?_).trans ((card_union_le _ _).trans ?_)
  · by_cases h1 : x ∈ vnutr V a b c d
    · simp [h1]
    · by_cases h2 : (x - a) % d = 0
      · exact mem_union_right _ (mem_filter.2 ⟨hx, h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hx, h1⟩, h2⟩))
  · have := card_union_le (vnutr V a b c d)
      ((mestaRaz V a b c \ vnutr V a b c d).filter fun x => (x - a) % d ≠ 0)
    omega

theorem reshetka_587 (h1 : Svedenie2) (h2 : LemmaRaznostiNiza) (h3 : LemmaKuskiShag) (h4 : LemmaHvosty)
    (h5 : LemmaMestaKlassa) (h6 : LemmaNetPustyh) (h7 : LemmaPoteriKraya) : ReshetkaDo 587 := by
  intro k C a b c t d hk hC hA hB hd2 hd60 hcd hc2d hdyr hmezh hpost
  have L := h1 k C (by omega) hC.1 hC.2.1 hC.2.2
  have hz := zapas_linii L (by omega)
  set E := svobStolbtsy k C
  set F := svobStroki k C
  set U := zanSummy k C
  set V := zanRaznosti C
  have hN := L.nakryto
  have eA := L.razA
  have eB := L.razB
  have hct : c + 2 * d ≤ t := (hB.mezhdu _ hc2d).2
  have hab : a < b := by
    by_contra hc
    have : E ⊆ {a} := fun x hx => by
      have := hA.mezhdu x hx; rw [mem_singleton]; omega
    have := card_le_card this
    rw [card_singleton] at this
    omega
  have p1 : potStr E U V a b c ≤ 8 := (potStr_niz h7 hN hA hB hab (by omega)).trans (by omega)
  -- строка c+d: ниже неё не больше трёх свободных
  have p2 : potStr E U V a b (c + d) ≤ 14 := by
    have hN' : Nakryto E (F.filter fun y => c + d ≤ y) U V := fun x hx y hy => hN x hx y (mem_filter.1 hy).1
    have hB' : Kraya (F.filter fun y => c + d ≤ y) (c + d) t :=
      ⟨mem_filter.2 ⟨hcd, le_rfl⟩, mem_filter.2 ⟨hB.pravyj, by omega⟩, fun y hy =>
        ⟨(mem_filter.1 hy).2, (hB.mezhdu y (mem_filter.1 hy).1).2⟩⟩
    have q := potStr_niz h7 hN' hA hB' hab (by omega)
    have hc : F.card ≤ (F.filter fun y => c + d ≤ y).card + 3 := by
      have : F ⊆ (F.filter fun y => c + d ≤ y) ∪ (insert c (F.filter fun y => c < y ∧ y < c + d)) := fun y hy => by
        have := hB.mezhdu y hy
        simp only [mem_union, mem_filter, mem_insert, hy, true_and]
        omega
      have := (card_le_card this).trans (card_union_le _ _)
      have := card_insert_le c (F.filter fun y => c < y ∧ y < c + d)
      omega
    unfold zapas at q hz
    omega
  have q1 := h2 k E F U V a b c t hN hA hB eA eB L.razS L.razD
  have q2 := h3 E F U V a b c d hN hA (by omega) hB.levyj hcd hc2d hdyr p1 p2
  have q3 := h4 E F U V a b c d hN hB.levyj (by omega) p1 hpost
  have q4 := h5 k E F U V a b c t d L (by omega) hA hB (by omega)
  have q5 := mesta_na_chasti V a b c d
  have q6 := q4.1
  have q7 : d ≤ 5 → (potStr E U V a b c ≤ 8 → d * (mestaKlassa V a b c d).card ≤ 2 * k + 2 + 10 * d) ∧
      (d = 2 → 2 * ((mestaKlassa V a b c d).card : ℤ) ≤ k + 26) := fun hd5 => by
    have e := h6 k C d hk hC hd2 hd5
    refine q4.2 fun r s r0 r1 s0 s1 => ?_
    exact zapas_iz_pustyh L (by omega) (by omega) (by rw [e.1]; push_cast; omega) (by rw [e.2]; push_cast; omega)
      r s r0 r1 s0 s1
  have q8 := fun hd5 => (q7 hd5).1 p1
  have q9 := fun hd5 => (q7 hd5).2
  clear q4 q7 hpost hmezh hdyr
  generalize ((mestaRaz V a b c).card) = N at *
  generalize ((mestaKlassa V a b c d).card) = K at *
  generalize ((vnutr V a b c d).card) = M at *
  interval_cases d <;> omega

end Granica.Porog

#print axioms Granica.Porog.reshetka_587
