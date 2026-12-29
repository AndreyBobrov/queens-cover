import Granica.Klassy
import Mathlib.Tactic.Linarith

/-!
# Вид 10: заняты все нечётные столбцы и все чётные строки

Лишний столбец α. Клетки свободных строк и столбцов: чётный столбец (не α) и нечётная строка,
обе диагонали d = y - x и s = x + y нечётны и с одним остатком от деления на 4.
Два класса: остаток 1 и остаток 3. В каждом классе номера 1, 3, 5, ... встречаются по модулю
ровно по одному разу. Исключения: клетки на столбце α, то есть s - d = 2α.
-/

namespace Granica

open Finset

/-- Номера z с остатком c по модулю 4 и |z| < 2m. -/
def ost (c : ℤ) (m : ℕ) : Finset ℤ := (Ioo (-(2 * m : ℤ)) (2 * m)).filter (fun z => z % 4 = c)

theorem mem_ost {c : ℤ} {m : ℕ} {z : ℤ} : z ∈ ost c m ↔ z % 4 = c ∧ |z| < 2 * (m : ℤ) := by
  simp only [ost, mem_filter, mem_Ioo, abs_lt]; tauto

/-- Номер с модулем 2m+1 и остатком c. -/
def nomer (c : ℤ) (m : ℕ) : ℤ := if (2 * (m : ℤ) + 1) % 4 = c then 2 * m + 1 else -(2 * m + 1)

theorem ost_zero (c : ℤ) : ost c 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro z hz
  rw [mem_ost, abs_lt] at hz; omega

theorem ost_succ {c : ℤ} (hc : c = 1 ∨ c = 3) (m : ℕ) : ost c (m + 1) = insert (nomer c m) (ost c m) := by
  ext z; rw [mem_insert, mem_ost, mem_ost, abs_lt, abs_lt]; unfold nomer; push_cast
  split_ifs <;> omega

theorem sum_ost_succ {M : Type*} [AddCommMonoid M] {c : ℤ} (hc : c = 1 ∨ c = 3) (f : ℤ → M) (m : ℕ) :
    ∑ z ∈ ost c (m + 1), f z = f (nomer c m) + ∑ z ∈ ost c m, f z := by
  rw [ost_succ hc, sum_insert]
  rw [mem_ost, abs_lt]; unfold nomer; split_ifs <;> omega

theorem card_ost {c : ℤ} (hc : c = 1 ∨ c = 3) (m : ℕ) : (ost c m).card = m := by
  induction m with
  | zero => rw [ost_zero, card_empty]
  | succ m ih => rw [card_eq_sum_ones, sum_ost_succ hc, ← card_eq_sum_ones, ih]; ring

/-- Сумма номеров класса это ±m. -/
theorem sum_ost {c : ℤ} (hc : c = 1 ∨ c = 3) (m : ℕ) :
    ∑ z ∈ ost c m, z = if ((m : ℤ) % 2 = 1 ↔ c = 1) then (m : ℤ) else -m := by
  induction m with
  | zero => rw [ost_zero, sum_empty]; simp
  | succ m ih =>
    rw [sum_ost_succ hc, ih]; unfold nomer; push_cast
    rcases hc with rfl | rfl <;> split_ifs <;> omega

/-- Трижды сумма квадратов класса. -/
theorem sq_ost {c : ℤ} (hc : c = 1 ∨ c = 3) (m : ℕ) :
    3 * ∑ z ∈ ost c m, z ^ 2 = (m : ℤ) * (4 * m ^ 2 - 1) := by
  induction m with
  | zero => rw [ost_zero, sum_empty]; simp
  | succ m ih =>
    have h : nomer c m ^ 2 = (2 * (m : ℤ) + 1) ^ 2 := by unfold nomer; split_ifs <;> ring
    rw [sum_ost_succ hc, h]; push_cast; linear_combination ih

theorem disj_ost (a b : ℕ) : Disjoint (ost 1 a) (ost 3 b) := by
  rw [Finset.disjoint_left]; intro z h1 h2
  rw [mem_ost] at h1 h2; omega

/-- Обязательные линии двух классов без пропусков. -/
def obyaz10 (a : ℕ) (X : Finset ℤ) (b : ℕ) (Y : Finset ℤ) : Finset ℤ := (ost 1 a \ X) ∪ (ost 3 b \ Y)

theorem disj_obyaz10 (a b : ℕ) (X Y : Finset ℤ) : Disjoint (ost 1 a \ X) (ost 3 b \ Y) :=
  disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset (disj_ost a b))

theorem card_obyaz10 {a b : ℕ} {X Y : Finset ℤ} (hX : X ⊆ ost 1 a) (hY : Y ⊆ ost 3 b) :
    (obyaz10 a X b Y).card + X.card + Y.card = a + b := by
  have h1 := card_sdiff_add_card_eq_card hX
  have h2 := card_sdiff_add_card_eq_card hY
  rw [card_ost (Or.inl rfl)] at h1
  rw [card_ost (Or.inr rfl)] at h2
  rw [obyaz10, card_union_of_disjoint (disj_obyaz10 a b X Y)]; omega

theorem sum_obyaz10 {a b : ℕ} {X Y : Finset ℤ} (hX : X ⊆ ost 1 a) (hY : Y ⊆ ost 3 b) (g : ℤ → ℤ) :
    ∑ z ∈ obyaz10 a X b Y, g z
      = ∑ z ∈ ost 1 a, g z + ∑ z ∈ ost 3 b, g z - ∑ z ∈ X, g z - ∑ z ∈ Y, g z := by
  rw [obyaz10, sum_union (disj_obyaz10 a b X Y), summa_bez _ _ hX, summa_bez _ _ hY]; ring

theorem zanyaty10 {P : ℤ → Prop} {a b : ℕ} {X Y : Finset ℤ}
    (h1 : ∀ z ∈ ost 1 a, z ∉ X → P z) (h2 : ∀ z ∈ ost 3 b, z ∉ Y → P z) :
    ∀ z ∈ obyaz10 a X b Y, P z := by
  intro z hz
  rcases mem_union.mp hz with h | h
  · exact h1 z (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  · exact h2 z (mem_sdiff.mp h).1 (mem_sdiff.mp h).2

/-- Разность d занята. -/
def ZanDn (Q : Finset Kletka) (d : ℤ) : Prop := ∃ q ∈ Q, q.2 - q.1 = d
/-- Сумма s занята. -/
def ZanSn (Q : Finset Kletka) (s : ℤ) : Prop := ∃ q ∈ Q, q.1 + q.2 = s
/-- Клетка (d, s) стоит на столбце α. -/
def Iskl10 (α d s : ℤ) : Prop := s - d = 2 * α

/-- Столбцы и строки вида 10. -/
structure Vid10 (k : ℕ) (Q : Finset Kletka) (α : ℤ) : Prop where
  rasst : Rasstanovka k Q
  modA : |α| ≤ 2 * (k : ℤ)
  stolb : Q.val.map Prod.fst = (nech k).val + {α}
  strok : Q.val.map Prod.snd = (chet (k + 1)).val + 0

section
variable {k : ℕ} {Q : Finset Kletka} {α : ℤ}

theorem vid10 (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 1) (hr : StrokiChetnosti k Q 0) :
    ∃ α, Vid10 k Q α := by
  obtain ⟨E, hE, nE⟩ := lishnie Q Prod.fst (nech k) (by
    intro z hz; rw [mem_nech] at hz; exact hc z hz.2.le hz.1)
  obtain ⟨G, hG, nG⟩ := lishnie Q Prod.snd (chet (k + 1)) (by
    intro z hz; rw [mem_chet] at hz
    have h2 := abs_lt.mp hz.2; push_cast at h2
    exact hr z (abs_le.mpr (by omega)) hz.1)
  rw [card_nech, h.chislo] at nE
  rw [card_chet, h.chislo] at nG
  obtain ⟨α, rfl⟩ := Multiset.card_eq_one.mp (show Multiset.card E = 1 by omega)
  obtain rfl := Multiset.card_eq_zero.mp (show Multiset.card G = 0 by omega)
  refine ⟨α, h, ?_, hE, hG⟩
  have : α ∈ Q.val.map Prod.fst := by rw [hE]; simp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp this
  exact (h.doska q hq).1

theorem Vid10.x (h : Vid10 k Q α) {q : Kletka} (hq : q ∈ Q) : q.1 % 2 = 1 ∨ q.1 = α := by
  have : q.1 ∈ Q.val.map Prod.fst := Multiset.mem_map_of_mem _ hq
  rw [h.stolb, Multiset.mem_add, Multiset.mem_singleton] at this
  exact this.imp_left fun h => (mem_nech.mp h).1

theorem Vid10.y (h : Vid10 k Q α) {q : Kletka} (hq : q ∈ Q) : q.2 % 2 = 0 := by
  have : q.2 ∈ Q.val.map Prod.snd := Multiset.mem_map_of_mem _ hq
  rw [h.strok, add_zero] at this
  exact (mem_chet.mp this).1

theorem Vid10.sumX (h : Vid10 k Q α) (g : ℤ → ℤ) :
    ∑ q ∈ Q, g q.1 = ∑ z ∈ nech k, g z + g α := by
  rw [sum_po_liniyam h.stolb g, Multiset.map_singleton, Multiset.sum_singleton]

theorem Vid10.sumY (h : Vid10 k Q α) (g : ℤ → ℤ) :
    ∑ q ∈ Q, g q.2 = ∑ z ∈ chet (k + 1), g z := by
  rw [sum_po_liniyam h.strok g, Multiset.map_zero, Multiset.sum_zero, add_zero]

theorem Vid10.kletka (h : Vid10 k Q α) (d s : ℤ) (h2 : d % 2 = 1) (hp : d % 4 = s % 4)
    (hb : |d| + |s| ≤ 2 * ((2 * k : ℕ) : ℤ)) : ZanDn Q d ∨ ZanSn Q s ∨ Iskl10 α d s := by
  have b1 := le_abs_self d
  have b2 := neg_abs_le d
  have b3 := le_abs_self s
  have b4 := neg_abs_le s
  push_cast at hb
  obtain ⟨q, hq, hl⟩ := h.rasst.nakryto ((s - d) / 2) ((d + s) / 2)
    (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
  have hx := h.x hq
  have hy := h.y hq
  rcases hl with hl | hl | hl | hl
  · exact Or.inr (Or.inr (by unfold Iskl10; omega))
  · omega
  · exact Or.inl ⟨q, hq, by omega⟩
  · exact Or.inr (Or.inl ⟨q, hq, by omega⟩)

/-- Строение класса с остатком c. -/
theorem Vid10.klass (h : Vid10 k Q α) {c : ℤ} (hc : c = 1 ∨ c = 3) :
    ∃ mD mS X X', Klass (ost c) (2 * k) (2 * k) (ZanDn Q) (ZanSn Q) (Iskl10 α) mD mS X X' :=
  Granica.klass (fun z => z % 4 = c) (ost c) 1 (2 * k) (2 * k) (by omega) (by omega)
    (fun m z => mem_ost) (fun z hz => by rw [Int.abs_eq_natAbs]; omega) _ _ _
    (fun d s h1 h2 h3 => h.kletka d s (by omega) (by omega) h3)

/-- Класс обычный или особый: в особом один пропуск с каждой стороны. -/
theorem klass10 {c : ℤ} {mD mS : ℕ} {X X' : Finset ℤ}
    (hK : Klass (ost c) (2 * k) (2 * k) (ZanDn Q) (ZanSn Q) (Iskl10 α) mD mS X X') :
    (X = ∅ ∧ X' = ∅ ∧ mD + mS = 2 * k) ∨
    ∃ (d0 : ℤ) (h : ℕ), X = {d0} ∧ X' = {d0 + 2 * α} ∧
      |d0| + |d0 + 2 * α| + 2 * h = 4 * (k : ℤ) ∧ mD + mS = 2 * k + h + 1 := by
  refine hK.tip.imp_right ?_
  rintro ⟨d0, hD, s0, hS, h, e1, e2, -, -, h1, h2⟩
  have e3 := (h1 d0 hD).1
  unfold Iskl10 at e3
  obtain rfl : s0 = d0 + 2 * α := by omega
  refine ⟨d0, h, ?_, ?_, by push_cast at e1; omega, e2⟩
  · refine eq_singleton_iff_unique_mem.mpr ⟨hD, fun d hd => ?_⟩
    have := (h1 d hd).1; unfold Iskl10 at this; omega
  · refine eq_singleton_iff_unique_mem.mpr ⟨hS, fun s hs => ?_⟩
    have := (h2 s hs).1; unfold Iskl10 at this; omega

/-- Суммы d, s и их квадраты через столбцы и строки. -/
theorem summy_diag (B : Finset Kletka) :
    ∑ q ∈ B, (q.2 - q.1) = ∑ q ∈ B, q.2 - ∑ q ∈ B, q.1 ∧
    ∑ q ∈ B, (q.1 + q.2) = ∑ q ∈ B, q.1 + ∑ q ∈ B, q.2 ∧
    ∑ q ∈ B, (q.2 - q.1) ^ 2 + ∑ q ∈ B, (q.1 + q.2) ^ 2
      = 2 * ∑ q ∈ B, q.1 ^ 2 + 2 * ∑ q ∈ B, q.2 ^ 2 := by
  refine ⟨sum_sub_distrib _ _, sum_add_distrib, ?_⟩
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun q _ => by ring

/-- **Вид 10, α нечётно.** Все диагонали нечётны, оба класса обычные, лишних линий две. -/
theorem Vid10.nechetnyj (h : Vid10 k Q α) (ha : α % 2 = 1) :
    ∃ a b : ℕ, a ≤ 2 * k ∧ b ≤ 2 * k ∧ ∃ E G : Multiset ℤ,
      Q.val.map (fun q => q.2 - q.1) = (obyaz10 a ∅ b ∅).val + E ∧
      Q.val.map (fun q => q.1 + q.2) = (obyaz10 (2 * k - a) ∅ (2 * k - b) ∅).val + G ∧
      a + b + Multiset.card E = 2 * k + 1 ∧ Multiset.card E + Multiset.card G = 2 ∧
      ∑ z ∈ obyaz10 a ∅ b ∅, z + E.sum = -α ∧
      ∑ z ∈ obyaz10 (2 * k - a) ∅ (2 * k - b) ∅, z + G.sum = α ∧
      ∑ z ∈ obyaz10 a ∅ b ∅, z ^ 2 + (E.map (· ^ 2)).sum
        + (∑ z ∈ obyaz10 (2 * k - a) ∅ (2 * k - b) ∅, z ^ 2 + (G.map (· ^ 2)).sum)
        = 2 * (∑ z ∈ nech k, z ^ 2 + α ^ 2) + 2 * ∑ z ∈ chet (k + 1), z ^ 2 := by
  obtain ⟨a, a', X, X', K0⟩ := h.klass (Or.inl rfl)
  obtain ⟨b, b', Y, Y', K1⟩ := h.klass (Or.inr rfl)
  have t0 : X = ∅ ∧ X' = ∅ ∧ a + a' = 2 * k := by
    refine (klass10 K0).resolve_right ?_
    rintro ⟨d0, _, rfl, rfl, _⟩
    have e1 := (mem_ost.mp (K0.subD (mem_singleton_self _))).1
    have e2 := (mem_ost.mp (K0.subS (mem_singleton_self _))).1
    omega
  have t1 : Y = ∅ ∧ Y' = ∅ ∧ b + b' = 2 * k := by
    refine (klass10 K1).resolve_right ?_
    rintro ⟨d0, _, rfl, rfl, _⟩
    have e1 := (mem_ost.mp (K1.subD (mem_singleton_self _))).1
    have e2 := (mem_ost.mp (K1.subS (mem_singleton_self _))).1
    omega
  obtain ⟨rfl, rfl, haa⟩ := t0
  obtain ⟨rfl, rfl, hbb⟩ := t1
  obtain rfl : a' = 2 * k - a := by omega
  obtain rfl : b' = 2 * k - b := by omega
  obtain ⟨E, hE, nE⟩ := lishnie Q (fun q => q.2 - q.1) _ (zanyaty10 K0.zanD K1.zanD)
  obtain ⟨G, hG, nG⟩ := lishnie Q (fun q => q.1 + q.2) _ (zanyaty10 K0.zanS K1.zanS)
  have cD := card_obyaz10 K0.subD K1.subD
  have cS := card_obyaz10 K0.subS K1.subS
  rw [h.rasst.chislo] at nE nG
  simp only [card_empty] at cD cS
  obtain ⟨s1, s2, s3⟩ := summy_diag Q
  have X1 := h.sumX (fun z => z)
  have Y1 := h.sumY (fun z => z)
  have X2 := h.sumX (fun z => z ^ 2)
  have Y2 := h.sumY (fun z => z ^ 2)
  have E1 := sum_po_liniyam hE (fun z => z)
  have G1 := sum_po_liniyam hG (fun z => z)
  have E2 := sum_po_liniyam hE (fun z => z ^ 2)
  have G2 := sum_po_liniyam hG (fun z => z ^ 2)
  rw [sum_nech] at X1
  rw [sum_chet] at Y1
  rw [Multiset.map_id'] at E1 G1
  exact ⟨a, b, by omega, by omega, E, G, hE, hG, by omega, by omega, by linarith only [s1, X1, Y1, E1],
    by linarith only [s2, X1, Y1, G1], by linarith only [s3, X2, Y2, E2, G2]⟩

/-- **Вид 10, α чётно.** На столбце α один ферзь q0, у остальных 2k ферзей диагонали нечётны.
Лишних не больше двух, а если |α| < 2k, лишних нет. -/
theorem Vid10.chetnyj (h : Vid10 k Q α) (ha : α % 2 = 0) :
    ∃ q0 ∈ Q, q0.1 = α ∧ q0.2 % 2 = 0 ∧ ∃ a a' X X' b b' Y Y',
      Klass (ost 1) (2 * k) (2 * k) (ZanDn Q) (ZanSn Q) (Iskl10 α) a a' X X' ∧
      Klass (ost 3) (2 * k) (2 * k) (ZanDn Q) (ZanSn Q) (Iskl10 α) b b' Y Y' ∧
      ∃ E G : Multiset ℤ,
        (Q.erase q0).val.map (fun q => q.2 - q.1) = (obyaz10 a X b Y).val + E ∧
        (Q.erase q0).val.map (fun q => q.1 + q.2) = (obyaz10 a' X' b' Y').val + G ∧
        (obyaz10 a X b Y).card + Multiset.card E = 2 * k ∧
        (obyaz10 a' X' b' Y').card + Multiset.card G = 2 * k ∧
        Multiset.card E + Multiset.card G ≤ 2 ∧ (|α| < 2 * (k : ℤ) → E = 0 ∧ G = 0) ∧
        ∑ z ∈ obyaz10 a X b Y, z + E.sum = -q0.2 ∧
        ∑ z ∈ obyaz10 a' X' b' Y', z + G.sum = -q0.2 ∧
        ∑ z ∈ obyaz10 a X b Y, z ^ 2 + (E.map (· ^ 2)).sum
          + (∑ z ∈ obyaz10 a' X' b' Y', z ^ 2 + (G.map (· ^ 2)).sum)
          = 2 * ∑ z ∈ nech k, z ^ 2 + 2 * ∑ z ∈ chet (k + 1), z ^ 2 - 2 * q0.2 ^ 2 := by
  -- единственный ферзь на чётном столбце
  obtain ⟨q0, hq0, hA, hun⟩ : ∃ q0 ∈ Q, q0.1 = α ∧ ∀ q ∈ Q, q.1 % 2 = 0 → q = q0 := by
    have h1 := h.sumX (fun z => if z % 2 = 0 then 1 else 0)
    rw [sum_eq_zero (s := nech k) (fun z hz => by
      have := (mem_nech.mp hz).1; exact ite_eq_right (by omega)), ite_eq_left ha, zero_add] at h1
    have h2 : (Q.filter (fun q => q.1 % 2 = 0)).card = 1 := by
      have h3 := card_filter (fun q : Kletka => q.1 % 2 = 0) Q
      zify at h3 ⊢; rw [h3]; simpa using h1
    obtain ⟨q0, hq0⟩ := card_eq_one.mp h2
    have h4 : q0 ∈ Q.filter (fun q => q.1 % 2 = 0) := by rw [hq0]; exact mem_singleton_self _
    obtain ⟨h5, h6⟩ := mem_filter.mp h4
    refine ⟨q0, h5, (h.x h5).resolve_left (by omega), fun q hq h7 => ?_⟩
    have : q ∈ Q.filter (fun q => q.1 % 2 = 0) := mem_filter.mpr ⟨hq, h7⟩
    rw [hq0] at this; exact mem_singleton.mp this
  have hy0 := h.y hq0
  obtain ⟨a, a', X, X', K0⟩ := h.klass (Or.inl rfl)
  obtain ⟨b, b', Y, Y', K1⟩ := h.klass (Or.inr rfl)
  have t0 := klass10 K0
  have t1 := klass10 K1
  -- нечётные линии заняты ферзями, отличными от q0
  have bezD : ∀ z, z % 2 = 1 → ZanDn Q z → ∃ q ∈ Q.erase q0, q.2 - q.1 = z := by
    rintro z hz ⟨q, hq, e⟩
    exact ⟨q, mem_erase.mpr ⟨fun e2 => by rw [e2] at e; omega, hq⟩, e⟩
  have bezS : ∀ z, z % 2 = 1 → ZanSn Q z → ∃ q ∈ Q.erase q0, q.1 + q.2 = z := by
    rintro z hz ⟨q, hq, e⟩
    exact ⟨q, mem_erase.mpr ⟨fun e2 => by rw [e2] at e; omega, hq⟩, e⟩
  have nech10 : ∀ {a b : ℕ} {X Y : Finset ℤ}, ∀ z ∈ obyaz10 a X b Y, z % 2 = 1 := by
    intro a b X Y z hz
    rcases mem_union.mp hz with e | e <;>
    · have := (mem_ost.mp (mem_sdiff.mp e).1).1; omega
  obtain ⟨E, hE, nE⟩ := lishnie (Q.erase q0) (fun q => q.2 - q.1) (obyaz10 a X b Y)
    (fun z hz => bezD z (nech10 z hz) (zanyaty10 K0.zanD K1.zanD z hz))
  obtain ⟨G, hG, nG⟩ := lishnie (Q.erase q0) (fun q => q.1 + q.2) (obyaz10 a' X' b' Y')
    (fun z hz => bezS z (nech10 z hz) (zanyaty10 K0.zanS K1.zanS z hz))
  have cD := card_obyaz10 K0.subD K1.subD
  have cS := card_obyaz10 K0.subS K1.subS
  rw [card_erase_of_mem hq0, h.rasst.chislo, Nat.add_sub_cancel] at nE nG
  refine ⟨q0, hq0, hA, hy0, a, a', X, X', b, b', Y, Y', K0, K1, E, G, hE, hG, nE, nG, ?_, ?_, ?_⟩
  · rcases t0 with ⟨rfl, rfl, e0⟩ | ⟨d0, h0, rfl, rfl, e1, e0⟩ <;>
      rcases t1 with ⟨rfl, rfl, f0⟩ | ⟨d1, h1, rfl, rfl, f1, f0⟩ <;>
      simp only [card_empty, card_singleton] at cD cS <;> omega
  · -- |α| < 2k: пропуск у самого края невозможен
    intro hlt
    have kray : ∀ (d : ℤ) (j : ℕ), d % 2 = 1 → |d| + |d + 2 * α| + 2 * j = 4 * (k : ℤ) → 1 ≤ j := by
      intro d j h1 h2
      by_contra h3
      obtain rfl : j = 0 := by omega
      simp only [Int.abs_eq_natAbs] at h2 hlt
      omega
    have : Multiset.card E = 0 ∧ Multiset.card G = 0 := by
      rcases t0 with ⟨rfl, rfl, e0⟩ | ⟨d0, h0, rfl, rfl, e1, e0⟩ <;>
        rcases t1 with ⟨rfl, rfl, f0⟩ | ⟨d1, h1, rfl, rfl, f1, f0⟩ <;>
        simp only [card_empty, card_singleton] at cD cS
      · omega
      · have := kray d1 h1 (by have := (mem_ost.mp (K1.subD (mem_singleton_self _))).1; omega) f1
        omega
      · have := kray d0 h0 (by have := (mem_ost.mp (K0.subD (mem_singleton_self _))).1; omega) e1
        omega
      · have := kray d1 h1 (by have := (mem_ost.mp (K1.subD (mem_singleton_self _))).1; omega) f1
        have := kray d0 h0 (by have := (mem_ost.mp (K0.subD (mem_singleton_self _))).1; omega) e1
        omega
    exact ⟨Multiset.card_eq_zero.mp this.1, Multiset.card_eq_zero.mp this.2⟩
  · obtain ⟨s1, s2, s3⟩ := summy_diag (Q.erase q0)
    have u1 := add_sum_erase Q (fun q => q.1) hq0
    have u2 := add_sum_erase Q (fun q => q.2) hq0
    have u3 := add_sum_erase Q (fun q => q.1 ^ 2) hq0
    have u4 := add_sum_erase Q (fun q => q.2 ^ 2) hq0
    have X1 := h.sumX (fun z => z)
    have Y1 := h.sumY (fun z => z)
    have X2 := h.sumX (fun z => z ^ 2)
    have Y2 := h.sumY (fun z => z ^ 2)
    have E1 := sum_po_liniyam hE (fun z => z)
    have G1 := sum_po_liniyam hG (fun z => z)
    have E2 := sum_po_liniyam hE (fun z => z ^ 2)
    have G2 := sum_po_liniyam hG (fun z => z ^ 2)
    rw [sum_nech] at X1
    rw [sum_chet] at Y1
    rw [Multiset.map_id'] at E1 G1
    simp only [hA] at u1 u3
    exact ⟨by linarith only [s1, X1, Y1, E1, u1, u2], by linarith only [s2, X1, Y1, G1, u1, u2],
      by linarith only [s3, X2, Y2, E2, G2, u3, u4]⟩

end

end Granica
