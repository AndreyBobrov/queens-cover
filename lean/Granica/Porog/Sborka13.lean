import Granica.Porog.Sborka11
import Granica.Porog.NetPustyh
import Granica.Porog.KuskiShag
import Granica.Porog.Hvosty
import Granica.Porog.PoteriKraya
import Granica.Porog.Svedenie2

/-!
# Край не решётка: теорема без допущений (`dokazatelstva/reshetka.md`)

`net_reshetki`: свободные линии у угла не могут идти с шагом d ≥ 2, даже с пятью дырами и несколькими посторонними
линиями. Шаг любой: из-за условия на дыры он сам не больше k/6.
-/

namespace Granica.Porog

open Finset

theorem reshetka587 : ReshetkaDo 587 :=
  reshetka_587 svedenie2 lemma_raznosti_niza lemma_kuski_shag lemma_hvosty lemma_mesta_klassa
    (lemma_net_pustyh svedenie2) lemma_poteri_kraya

/-- Арифметика при d ≥ 6: `K` мест класса `a`, остальных не больше 144 + d. -/
private theorem bolshoj_shag {k d K : ℤ} (hk : 587 ≤ k) (hd : 6 ≤ d) (hdk : 6 * d ≤ k) (h1 : d * K ≤ 4 * k + d)
    (h2 : k - 4 ≤ K + (144 + d)) : False := by
  have h3 : d * (k - 148 - d) ≤ d * K := mul_le_mul_of_nonneg_left (by omega) (by omega)
  rcases le_total d 400 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 h), mul_nonneg (by omega : 0 ≤ d - 4) (sub_nonneg.2 hk)]
  · nlinarith [mul_nonneg (by omega : 0 ≤ d - 4) (sub_nonneg.2 hdk)]

/-- **Край не решётка.** Пусть n = 4k+1 ≥ 2349 и 2k+1 ферзей накрывают доску n×n, но заняты не все столбцы одной чётности
или не все строки одной чётности. `a`, `c` крайние свободные столбец и строка, d ≥ 2. Тогда не может быть сразу:
строки c+d и c+2d свободны, среди c+3d, ..., c+29d не больше пяти занятых; между c и c+d не больше двух свободных строк;
среди столбцов от a до a+26d не больше четырёх свободных вне прогрессии a, a+d, ..., накрытых на строке c разностями.
English: for n = 4k+1 ≥ 2349, if 2k+1 queens dominate the board without the parity condition, then near a corner the empty
lines cannot form an arithmetic progression with difference d ≥ 2, even with a few holes and stray lines.
No unproved hypotheses. -/
theorem net_reshetki (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : C.card = 2 * k + 1)
    (hN : Nakryvaet (4 * k + 1) C) (hO : ¬ SUsloviemO (4 * k + 1) C) (a b c t d : ℤ)
    (hA : Kraya (svobStolbtsy k C) a b) (hB : Kraya (svobStroki k C) c t) (hd : 2 ≤ d)
    (hcd : c + d ∈ svobStroki k C) (hc2d : c + 2 * d ∈ svobStroki k C)
    (hdyr : ((Icc (3 : ℤ) 29).filter fun j => c + j * d ∉ svobStroki k C).card ≤ 5)
    (hmezh : ((svobStroki k C).filter fun y => c < y ∧ y < c + d).card ≤ 2)
    (hpost : ((svobStolbtsy k C).filter fun x =>
      a ≤ x ∧ x < a + 26 * d ∧ (x - a) % d ≠ 0 ∧ c - x ∈ zanRaznosti C).card ≤ 4) : False := by
  have hNar : Narushitel k C := ⟨hC, hN, hO⟩
  rcases le_total d 60 with h60 | h60
  · exact reshetka587 k C a b c t d hk hNar hA hB hd h60 hcd hc2d hdyr hmezh hpost
  have L := svedenie2 k C (by omega) hC hN hO
  have hz := zapas_linii L (by omega)
  set E := svobStolbtsy k C
  set F := svobStroki k C
  set U := zanSummy k C
  set V := zanRaznosti C
  have eA := L.razA
  have eB := L.razB
  have hct := (hB.mezhdu _ hc2d).2
  have hab : a < b := by
    by_contra hc
    have : E ⊆ {a} := fun x hx => by
      have := hA.mezhdu x hx; rw [mem_singleton]; omega
    have := card_le_card this
    rw [card_singleton] at this
    omega
  -- шаг не больше k/6: среди строк c+24d, ..., c+29d есть свободная
  have hdk : 6 * d ≤ k := by
    by_contra hc
    have : Icc (24 : ℤ) 29 ⊆ (Icc (3 : ℤ) 29).filter fun j => c + j * d ∉ F := fun j hj => by
      have hj := mem_Icc.1 hj
      refine mem_filter.2 ⟨mem_Icc.2 (by omega), fun h => ?_⟩
      have h1 := L.doskaB _ h
      have h2 := L.doskaB _ hB.levyj
      have h3 : 24 * d ≤ j * d := mul_le_mul_of_nonneg_right hj.1 (by omega)
      omega
    have := (card_le_card this).trans hdyr
    simp at this
  have p1 : potStr E U V a b c ≤ 8 :=
    (potStr_niz lemma_poteri_kraya L.nakryto hA hB hab (by omega)).trans (by omega)
  have p2 : potStr E U V a b (c + d) ≤ 14 := by
    have hN' : Nakryto E (F.filter fun y => c + d ≤ y) U V := fun x hx y hy => L.nakryto x hx y (mem_filter.1 hy).1
    have hB' : Kraya (F.filter fun y => c + d ≤ y) (c + d) t :=
      ⟨mem_filter.2 ⟨hcd, le_rfl⟩, mem_filter.2 ⟨hB.pravyj, by omega⟩, fun y hy =>
        ⟨(mem_filter.1 hy).2, (hB.mezhdu y (mem_filter.1 hy).1).2⟩⟩
    have q := potStr_niz lemma_poteri_kraya hN' hA hB' hab (by omega)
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
  have q1 := lemma_raznosti_niza k E F U V a b c t L.nakryto hA hB eA eB L.razS L.razD
  have q2 := kuski_shag (a := a) (b := b) L.nakryto (by omega) hB.levyj hcd hc2d hdyr (by omega)
  have q3 := lemma_hvosty E F U V a b c d L.nakryto hB.levyj (by omega) p1 hpost
  have q4 := (lemma_mesta_klassa k E F U V a b c t d L (by omega) hA hB (by omega)).1
  have q5 := mesta_na_chasti V a b c d
  exact bolshoj_shag (k := k) (K := (mestaKlassa V a b c d).card) (by exact_mod_cast hk) (by omega) hdk q4 (by omega)

end Granica.Porog

#print axioms Granica.Porog.net_reshetki
