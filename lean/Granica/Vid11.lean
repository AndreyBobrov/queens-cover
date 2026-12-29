import Granica.Klassy
import Granica.Vid00
import Mathlib.Tactic.Linarith

/-!
# Вид 11: заняты все нечётные столбцы и строки

Лишний столбец α и лишняя строка β, оба от -2k до 2k. Клетки свободных строк и столбцов
чётно-чётные, их половинные номера D = (y - x)/2, S = (x + y)/2 одной чётности.
Два класса: D, S чётные (`chet`) и D, S нечётные (`nech`).
Исключения: клетки на столбце α (S - D = α) и на строке β (S + D = β).
-/

namespace Granica

open Finset

/-- Разность 2D занята. -/
def ZanD (Q : Finset Kletka) (D : ℤ) : Prop := ∃ q ∈ Q, q.2 - q.1 = 2 * D
/-- Сумма 2S занята. -/
def ZanS (Q : Finset Kletka) (S : ℤ) : Prop := ∃ q ∈ Q, q.1 + q.2 = 2 * S
/-- Клетка (D, S) стоит на столбце α или на строке β. -/
def Iskl (α β D S : ℤ) : Prop := S - D = α ∨ S + D = β
/-- Ферзи на чётных диагоналях. -/
def chetDiag (Q : Finset Kletka) : Finset Kletka := Q.filter (fun q => (q.2 - q.1) % 2 = 0)

/-- Столбцы и строки вида 11. -/
structure Vid11 (k : ℕ) (Q : Finset Kletka) (α β : ℤ) : Prop where
  rasst : Rasstanovka k Q
  modA : |α| ≤ 2 * (k : ℤ)
  modB : |β| ≤ 2 * (k : ℤ)
  stolb : Q.val.map Prod.fst = (nech k).val + {α}
  strok : Q.val.map Prod.snd = (nech k).val + {β}

section
variable {k : ℕ} {Q : Finset Kletka} {α β : ℤ}

theorem vid11 (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 1) (hr : StrokiChetnosti k Q 1) :
    ∃ α β, Vid11 k Q α β := by
  obtain ⟨E, hE, nE⟩ := lishnie Q Prod.fst (nech k) (by
    intro z hz; rw [mem_nech] at hz; exact hc z hz.2.le hz.1)
  obtain ⟨G, hG, nG⟩ := lishnie Q Prod.snd (nech k) (by
    intro z hz; rw [mem_nech] at hz; exact hr z hz.2.le hz.1)
  rw [card_nech, h.chislo] at nE nG
  obtain ⟨α, rfl⟩ := Multiset.card_eq_one.mp (show Multiset.card E = 1 by omega)
  obtain ⟨β, rfl⟩ := Multiset.card_eq_one.mp (show Multiset.card G = 1 by omega)
  refine ⟨α, β, h, ?_, ?_, hE, hG⟩
  · have : α ∈ Q.val.map Prod.fst := by rw [hE]; simp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
    exact (h.doska q hq).1
  · have : β ∈ Q.val.map Prod.snd := by rw [hG]; simp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
    exact (h.doska q hq).2

theorem Vid11.x (h : Vid11 k Q α β) {q : Kletka} (hq : q ∈ Q) : q.1 % 2 = 1 ∨ q.1 = α := by
  have : q.1 ∈ Q.val.map Prod.fst := Multiset.mem_map_of_mem _ hq
  rw [h.stolb, Multiset.mem_add, Multiset.mem_singleton] at this
  exact this.imp_left fun h => (mem_nech.mp h).1

theorem Vid11.y (h : Vid11 k Q α β) {q : Kletka} (hq : q ∈ Q) : q.2 % 2 = 1 ∨ q.2 = β := by
  have : q.2 ∈ Q.val.map Prod.snd := Multiset.mem_map_of_mem _ hq
  rw [h.strok, Multiset.mem_add, Multiset.mem_singleton] at this
  exact this.imp_left fun h => (mem_nech.mp h).1

/-- Сумма любой функции по столбцам ферзей. -/
theorem Vid11.sumX (h : Vid11 k Q α β) (g : ℤ → ℤ) :
    ∑ q ∈ Q, g q.1 = ∑ z ∈ nech k, g z + g α := by
  rw [sum_po_liniyam h.stolb g, Multiset.map_singleton, Multiset.sum_singleton]

theorem Vid11.sumY (h : Vid11 k Q α β) (g : ℤ → ℤ) :
    ∑ q ∈ Q, g q.2 = ∑ z ∈ nech k, g z + g β := by
  rw [sum_po_liniyam h.strok g, Multiset.map_singleton, Multiset.sum_singleton]

/-- Отражение: столбцы и строки меняются местами. -/
theorem Vid11.otrazit (h : Vid11 k Q α β) : Vid11 k (Q.image Prod.swap) β α := by
  have hi : (Q.image Prod.swap).val = Q.val.map Prod.swap :=
    image_val_of_injOn Prod.swap_injective.injOn
  refine ⟨h.rasst.otrazit, h.modB, h.modA, ?_, ?_⟩
  · rw [hi, Multiset.map_map]; exact h.strok
  · rw [hi, Multiset.map_map]; exact h.stolb

/-- Клетка чётно-чётная на доске: занята разность, сумма или это исключение. -/
theorem Vid11.kletka (h : Vid11 k Q α β) (D S : ℤ) (hp : (D + S) % 2 = 0)
    (hb : |D| + |S| ≤ 2 * (k : ℤ)) : ZanD Q D ∨ ZanS Q S ∨ Iskl α β D S := by
  have b1 := le_abs_self D
  have b2 := neg_abs_le D
  have b3 := le_abs_self S
  have b4 := neg_abs_le S
  obtain ⟨q, hq, hl⟩ := h.rasst.nakryto (S - D) (D + S) (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
  have hx := h.x hq
  have hy := h.y hq
  rcases hl with hl | hl | hl | hl
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inl ⟨q, hq, by omega⟩
  · exact Or.inr (Or.inl ⟨q, hq, by omega⟩)

/-- Строение обоих классов. -/
theorem Vid11.klassy (h : Vid11 k Q α β) :
    (∃ mD mS XD XS, Klass chet k (k + 1) (ZanD Q) (ZanS Q) (Iskl α β) mD mS XD XS) ∧
    ∃ mD mS XD XS, Klass nech k k (ZanD Q) (ZanS Q) (Iskl α β) mD mS XD XS := by
  constructor
  · exact klass (fun z => z % 2 = 0) chet 0 k (k + 1) (by omega) (by omega)
      (fun m z => mem_chet) (fun z hz => by rw [Int.abs_eq_natAbs]; omega) _ _ _
      (fun D S h1 h2 h3 => h.kletka D S (by omega) h3)
  · exact klass (fun z => z % 2 = 1) nech 1 k k (by omega) (by omega)
      (fun m z => mem_nech) (fun z hz => by rw [Int.abs_eq_natAbs]; omega) _ _ _
      (fun D S h1 h2 h3 => h.kletka D S (by omega) h3)

/-! ## Обязательные линии с пропусками -/

/-- Обязательные линии двух классов без пропусков `X` и `Y`. -/
def obyazBez (a : ℕ) (X : Finset ℤ) (b : ℕ) (Y : Finset ℤ) : Finset ℤ := obyaz a b \ (X ∪ Y)

theorem disj_XY {a b : ℕ} {X Y : Finset ℤ} (hX : X ⊆ chet a) (hY : Y ⊆ nech b) : Disjoint X Y :=
  disjoint_of_subset_left hX (disjoint_of_subset_right hY (disj_chet_nech a b))

theorem sub_XY {a b : ℕ} {X Y : Finset ℤ} (hX : X ⊆ chet a) (hY : Y ⊆ nech b) :
    X ∪ Y ⊆ obyaz a b := by
  intro z hz
  rw [mem_obyaz]
  exact (mem_union.mp hz).imp (fun h => hX h) (fun h => hY h)

theorem card_obyazBez {a b : ℕ} {X Y : Finset ℤ} (hX : X ⊆ chet a) (hY : Y ⊆ nech b) :
    (obyazBez a X b Y).card + X.card + Y.card = (2 * a - 1) + 2 * b := by
  have h1 := card_sdiff_add_card_eq_card (sub_XY hX hY)
  rw [card_union_of_disjoint (disj_XY hX hY), card_obyaz] at h1
  unfold obyazBez; omega

theorem sum_obyazBez {a b : ℕ} {X Y : Finset ℤ} (hX : X ⊆ chet a) (hY : Y ⊆ nech b) (g : ℤ → ℤ) :
    ∑ z ∈ obyazBez a X b Y, g z = ∑ z ∈ obyaz a b, g z - ∑ z ∈ X, g z - ∑ z ∈ Y, g z := by
  rw [obyazBez, summa_bez _ _ (sub_XY hX hY), sum_union (disj_XY hX hY)]; ring

theorem zanyaty_obyazBez {P : ℤ → Prop} {a b : ℕ} {X Y : Finset ℤ}
    (h1 : ∀ z ∈ chet a, z ∉ X → P z) (h2 : ∀ z ∈ nech b, z ∉ Y → P z) :
    ∀ z ∈ obyazBez a X b Y, P z := by
  intro z hz
  obtain ⟨h3, h4⟩ := mem_sdiff.mp hz
  rw [mem_union, not_or] at h4
  exact (mem_obyaz.mp h3).elim (fun h => h1 z h h4.1) (fun h => h2 z h h4.2)

theorem obyazBez_pusto (a b : ℕ) : obyazBez a ∅ b ∅ = obyaz a b := by simp [obyazBez]

/-! ## Ферзи на чётных диагоналях -/

theorem mem_chetDiag {q : Kletka} : q ∈ chetDiag Q ↔ q ∈ Q ∧ (q.2 - q.1) % 2 = 0 := mem_filter

theorem dva_polD {q : Kletka} (hq : q ∈ chetDiag Q) : 2 * polD q = q.2 - q.1 := by
  have := (mem_chetDiag.mp hq).2; unfold polD; omega

theorem dva_polS {q : Kletka} (hq : q ∈ chetDiag Q) : 2 * polS q = q.1 + q.2 := by
  have := (mem_chetDiag.mp hq).2; unfold polS; omega

theorem lishnieD (F : Finset ℤ) (h : ∀ z ∈ F, ZanD Q z) :
    ∃ E : Multiset ℤ, (chetDiag Q).val.map polD = F.val + E ∧
      F.card + Multiset.card E = (chetDiag Q).card :=
  lishnie _ polD F fun z hz => by
    obtain ⟨q, hq, h1⟩ := h z hz
    exact ⟨q, mem_chetDiag.mpr ⟨hq, by omega⟩, by unfold polD; omega⟩

theorem lishnieS (F : Finset ℤ) (h : ∀ z ∈ F, ZanS Q z) :
    ∃ E : Multiset ℤ, (chetDiag Q).val.map polS = F.val + E ∧
      F.card + Multiset.card E = (chetDiag Q).card :=
  lishnie _ polS F fun z hz => by
    obtain ⟨q, hq, h1⟩ := h z hz
    exact ⟨q, mem_chetDiag.mpr ⟨hq, by omega⟩, by unfold polS; omega⟩

/-- Суммы и квадраты половинных номеров через столбцы и строки тех же ферзей. -/
theorem summy_chetDiag (Q : Finset Kletka) :
    2 * ∑ q ∈ chetDiag Q, polD q = ∑ q ∈ chetDiag Q, q.2 - ∑ q ∈ chetDiag Q, q.1 ∧
    2 * ∑ q ∈ chetDiag Q, polS q = ∑ q ∈ chetDiag Q, q.1 + ∑ q ∈ chetDiag Q, q.2 ∧
    2 * (∑ q ∈ chetDiag Q, polD q ^ 2 + ∑ q ∈ chetDiag Q, polS q ^ 2)
      = ∑ q ∈ chetDiag Q, q.1 ^ 2 + ∑ q ∈ chetDiag Q, q.2 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_sum, sum_congr rfl (fun q hq => dva_polD hq), sum_sub_distrib]
  · rw [mul_sum, sum_congr rfl (fun q hq => dva_polS hq), sum_add_distrib]
  · rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have e1 := dva_polD hq
    have e2 := dva_polS hq
    have hx : q.1 = polS q - polD q := by omega
    have hy : q.2 = polS q + polD q := by omega
    rw [hx, hy]; ring

theorem kvadraty_neotr (E : Multiset ℤ) : 0 ≤ (E.map (fun z => z ^ 2)).sum :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg y

theorem kvadrat_do {a : ℤ} (h : |a| ≤ 2 * (k : ℤ)) : a ^ 2 ≤ 4 * (k : ℤ) ^ 2 := by
  have h1 := abs_le.mp h
  have h2 := mul_nonneg (sub_nonneg.mpr h1.2) (show 0 ≤ a + 2 * (k : ℤ) by omega)
  linarith [show (2 * (k : ℤ) - a) * (a + 2 * k) = 4 * (k : ℤ) ^ 2 - a ^ 2 by ring]

/-- Все чётные номера до 2k вместе дают слишком большую сумму квадратов. -/
theorem massa_chet {k C : ℤ} (hk : 1 ≤ k) (hC : 3 * C = 4 * (k + 1 - 1) * (k + 1) * (2 * (k + 1) - 1))
    (h : C ≤ 4 * k ^ 2) : False := by
  have h1 : 0 < k * k := by positivity
  have h2 : 0 < k * k * k := by positivity
  linarith [show 4 * (k + 1 - 1) * (k + 1) * (2 * (k + 1) - 1)
    = 8 * (k * k * k) + 12 * (k * k) + 4 * k by ring, show 4 * k ^ 2 = 4 * (k * k) by ring]

/-! ## Случай 1: α и β нечётны -/

/-- Оба класса обычные, лишних линий две. -/
theorem Vid11.nechetnye (hk : 1 ≤ k) (h : Vid11 k Q α β) (ha : α % 2 = 1) (hb : β % 2 = 1) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ k ∧ b ≤ k ∧ ∃ E G : Multiset ℤ,
      Q.val.map polD = (obyaz a b).val + E ∧
      Q.val.map polS = (obyaz (k + 1 - a) (k - b)).val + G ∧
      2 * a + 2 * b + Multiset.card E = 2 * k + 2 ∧ Multiset.card E + Multiset.card G = 2 ∧
      2 * E.sum = β - α ∧ 2 * G.sum = α + β ∧
      2 * ((E.map (· ^ 2)).sum + (G.map (· ^ 2)).sum
        + ∑ z ∈ obyaz a b, z ^ 2 + ∑ z ∈ obyaz (k + 1 - a) (k - b), z ^ 2)
        = 2 * ∑ z ∈ nech k, z ^ 2 + α ^ 2 + β ^ 2 := by
  have hQ : chetDiag Q = Q := filter_true_of_mem fun q hq => by
    have := h.x hq; have := h.y hq; omega
  obtain ⟨⟨a, a', X, X', K0⟩, b, b', Y, Y', K1⟩ := h.klassy
  -- особых классов нет: исключение требует чётных α или β
  have t0 : X = ∅ ∧ X' = ∅ ∧ a + a' = k + 1 := by
    refine K0.tip.resolve_right ?_
    rintro ⟨D0, hD, S0, hS, _, _, _, _, _, h1, _⟩
    have e1 := (mem_chet.mp (K0.subD hD)).1
    have e2 := (mem_chet.mp (K0.subS hS)).1
    rcases (h1 D0 hD).1 with e | e <;> omega
  have t1 : Y = ∅ ∧ Y' = ∅ ∧ b + b' = k := by
    refine K1.tip.resolve_right ?_
    rintro ⟨D0, hD, S0, hS, _, _, _, _, _, h1, _⟩
    have e1 := (mem_nech.mp (K1.subD hD)).1
    have e2 := (mem_nech.mp (K1.subS hS)).1
    rcases (h1 D0 hD).1 with e | e <;> omega
  obtain ⟨rfl, rfl, haa⟩ := t0
  obtain ⟨rfl, rfl, hbb⟩ := t1
  obtain rfl : a' = k + 1 - a := by omega
  obtain rfl : b' = k - b := by omega
  obtain ⟨E, hE, nE⟩ := lishnieD (Q := Q) (obyaz a b) (fun z hz =>
    (mem_obyaz.mp hz).elim (fun h => K0.zanD z h (by simp)) (fun h => K1.zanD z h (by simp)))
  obtain ⟨G, hG, nG⟩ := lishnieS (Q := Q) (obyaz (k + 1 - a) (k - b)) (fun z hz =>
    (mem_obyaz.mp hz).elim (fun h => K0.zanS z h (by simp)) (fun h => K1.zanS z h (by simp)))
  obtain ⟨s1, s2, s3⟩ := summy_chetDiag Q
  rw [hQ] at hE hG nE nG s1 s2 s3
  rw [card_obyaz, h.rasst.chislo] at nE nG
  have X1 := h.sumX (fun z => z)
  have Y1 := h.sumY (fun z => z)
  have X2 := h.sumX (fun z => z ^ 2)
  have Y2 := h.sumY (fun z => z ^ 2)
  have E1 := sum_po_liniyam hE (fun z => z)
  have G1 := sum_po_liniyam hG (fun z => z)
  have E2 := sum_po_liniyam hE (fun z => z ^ 2)
  have G2 := sum_po_liniyam hG (fun z => z ^ 2)
  simp only [sum_nech, sum_obyaz, Multiset.map_id'] at X1 Y1 E1 G1
  -- центральная диагональ занята: иначе сумма квадратов слишком велика
  have qE := kvadraty_neotr E
  have qG := kvadraty_neotr G
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have qa := kvadrat_do h.modA
  have qb := kvadrat_do h.modB
  have q3 := sq_chet (k + 1)
  push_cast at q3
  have kray : ¬(a = 0 ∧ b = k) ∧ ¬(a = k + 1 ∧ b = 0) := by
    have e1 : ∑ z ∈ obyaz 0 k, z ^ 2 = ∑ z ∈ nech k, z ^ 2 := by
      rw [obyaz, sum_disjUnion, chet_zero, sum_empty, zero_add]
    have e2 : ∑ z ∈ obyaz (k + 1) 0, z ^ 2 = ∑ z ∈ chet (k + 1), z ^ 2 := by
      rw [obyaz, sum_disjUnion, nech_zero, sum_empty, add_zero]
    constructor
    · rintro ⟨rfl, rfl⟩
      rw [Nat.sub_zero, Nat.sub_self] at G2
      exact massa_chet hk' q3 (by linarith)
    · rintro ⟨rfl, rfl⟩
      rw [Nat.sub_zero, Nat.sub_self] at G2
      exact massa_chet hk' q3 (by linarith)
  refine ⟨a, b, by omega, by omega, by omega, E, G, hE, hG, by omega, by omega,
    by linarith, by linarith, by linarith⟩

end

end Granica
