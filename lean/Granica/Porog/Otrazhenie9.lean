import Granica.Porog.Osnova9
import Granica.Porog.Klassy16

/-!
# Отражение столбцов x ↦ -x

Суммы и разности меняются местами, класс `r` переходит в класс `(-r) % m`. Леммы `otr_...` переводят
величины отражённой доски в исходную. `lemma_otrazhenie`, `lemma_pereliv_svyaz`: формулировки из `Osnova9`.
-/

namespace Granica.Porog

open Finset

/-! ## Остатки -/

/-- Отражённый остаток снова остаток. -/
lemma otr_ost_mem (r : ℤ) {m : ℤ} (hm : 1 ≤ m) : (-r) % m ∈ Ico 0 m :=
  mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-- Остаток внутри разности можно раскрыть. -/
lemma otr_ost (c r m : ℤ) : (c - (-r) % m) % m = (c + r) % m := by
  rw [Int.sub_emod_emod, sub_neg_eq_add]

/-- Двойное отражение остатка. -/
lemma otr_ost_ost {r m : ℤ} (hr : r ∈ Ico 0 m) : (-((-r) % m)) % m = r := by
  have h := otr_ost 0 r m
  rw [zero_sub, zero_add] at h
  rw [h, Int.emod_eq_of_lt (mem_Ico.1 hr).1 (mem_Ico.1 hr).2]

/-- Число `x` лежит в классе `(-r) % m`, когда `-x` лежит в классе `r`. -/
lemma otr_ost_iff {r m : ℤ} (hr : r ∈ Ico 0 m) (x : ℤ) : (-x) % m = r ↔ x % m = (-r) % m := by
  constructor
  · rintro rfl
    have h := otr_ost 0 x m
    rw [zero_sub, zero_add] at h
    exact h.symm
  · intro h
    have h1 := otr_ost 0 (-x) m
    rw [zero_sub, zero_add, neg_neg, h] at h1
    rw [← h1, otr_ost_ost hr]

/-- Отражение набора классов: лежит в `Ico 0 m`. -/
lemma otr_klassy_sub (T : Finset ℤ) {m : ℤ} (hm : 1 ≤ m) : (T.image fun r => (-r) % m) ⊆ Ico 0 m := by
  intro r hr
  obtain ⟨t, _, rfl⟩ := mem_image.1 hr
  exact otr_ost_mem t hm

private lemma klassy_inj {T : Finset ℤ} {m : ℤ} (hT : T ⊆ Ico 0 m) :
    Set.InjOn (fun r : ℤ => (-r) % m) T := by
  intro r hr t ht h
  rw [← otr_ost_ost (hT hr), ← otr_ost_ost (hT ht)]
  exact congrArg (fun z => (-z) % m) h

/-- Отражение набора классов: столько же классов. -/
lemma otr_klassy_card {T : Finset ℤ} {m : ℤ} (hT : T ⊆ Ico 0 m) :
    (T.image fun r => (-r) % m).card = T.card := card_image_of_injOn (klassy_inj hT)

/-- Отражение набора классов: сумма по нему. -/
lemma otr_klassy_sum {M : Type*} [AddCommMonoid M] {T : Finset ℤ} {m : ℤ} (hT : T ⊆ Ico 0 m) (f : ℤ → M) :
    ∑ r ∈ T.image (fun r => (-r) % m), f r = ∑ r ∈ T, f ((-r) % m) := sum_image (klassy_inj hT)

/-! ## Множества -/

lemma otr_mem {A : Finset ℤ} {x : ℤ} : x ∈ otr A ↔ -x ∈ A := by
  unfold otr
  rw [mem_image]
  exact ⟨fun ⟨y, hy, h⟩ => by rwa [← h, neg_neg], fun h => ⟨-x, h, neg_neg x⟩⟩

lemma otr_otr (A : Finset ℤ) : otr (otr A) = A := by
  ext x
  rw [otr_mem, otr_mem, neg_neg]

lemma otr_card (A : Finset ℤ) : (otr A).card = A.card := card_image_of_injective A neg_injective

/-- Сумма по отражённому множеству. -/
lemma otr_sum {M : Type*} [AddCommMonoid M] (A : Finset ℤ) (f : ℤ → M) :
    ∑ x ∈ otr A, f x = ∑ x ∈ A, f (-x) := sum_image fun _ _ _ _ h => neg_injective h

lemma otr_Icc (a b : ℤ) : Icc (-b) (-a) = otr (Icc a b) := by
  ext x
  rw [otr_mem, mem_Icc, mem_Icc]
  omega

lemma otr_nakryto {A B S D : Finset ℤ} (h : Nakryto A B S D) : Nakryto (otr A) B D S := by
  intro x hx y hy
  rcases h (-x) (otr_mem.1 hx) y hy with h | h
  · right; rwa [show y - x = -x + y by ring]
  · left; rwa [show x + y = y - -x by ring]

lemma otr_kraya {A : Finset ℤ} {a b : ℤ} (h : Kraya A a b) : Kraya (otr A) (-b) (-a) where
  levyj := otr_mem.2 (by rw [neg_neg]; exact h.pravyj)
  pravyj := otr_mem.2 (by rw [neg_neg]; exact h.levyj)
  mezhdu := fun x hx => by
    have := h.mezhdu (-x) (otr_mem.1 hx)
    omega

/-! ## Отклонения и разность двух строк -/

lemma otr_ind (A : Finset ℤ) (x : ℤ) : ind (otr A) x = ind A (-x) := by
  unfold ind
  simp only [otr_mem]

lemma otr_otkl (A S D : Finset ℤ) (y x : ℤ) : otkl (otr A) D S y (-x) = otkl A S D y x := by
  unfold otkl
  rw [otr_ind, neg_neg, show -x + y = y - x by ring, show y - -x = x + y by ring]
  ring

lemma otr_razn (S D : Finset ℤ) (p m x : ℤ) :
    razn D S p (p + m) (-x) = -razn S D p (p + m) (x - m) := by
  unfold razn
  rw [show -x + (p + m) = p - (x - m) by ring, show p - -x = x - m + (p + m) by ring]
  ring

/-- Минус отражённой доски это плюс исходной. -/
lemma otr_razn_iff (S D : Finset ℤ) (p m x : ℤ) :
    razn D S p (p + m) (-x) = -1 ↔ razn S D p (p + m) (x - m) = 1 := by
  rw [otr_razn]; omega

/-- Плюс отражённой доски (со сдвигом) это минус исходной. -/
lemma otr_razn_iff' (S D : Finset ℤ) (p m x : ℤ) :
    razn D S p (p + m) (-x - m) = 1 ↔ razn S D p (p + m) x = -1 := by
  have h := otr_razn S D p m (x + m)
  rw [show -(x + m) = -x - m by ring, show x + m - m = x by ring] at h
  rw [h]; omega

/-! ## Классы и места -/

lemma otr_klass (A : Finset ℤ) {m r : ℤ} (hr : r ∈ Ico 0 m) :
    klass (otr A) m r = otr (klass A m ((-r) % m)) := by
  ext x
  unfold klass
  rw [otr_mem, mem_filter, mem_filter, otr_mem, ← otr_ost_iff hr, neg_neg]

lemma otr_klass_card (A : Finset ℤ) {m r : ℤ} (hr : r ∈ Ico 0 m) :
    (klass (otr A) m r).card = (klass A m ((-r) % m)).card := by
  rw [otr_klass A hr, otr_card]

lemma otr_klass_nonempty (A : Finset ℤ) {m r : ℤ} (hr : r ∈ Ico 0 m) :
    (klass (otr A) m r).Nonempty ↔ (klass A m ((-r) % m)).Nonempty := by
  rw [← card_pos, ← card_pos, otr_klass_card A hr]

lemma otr_nedost (k : ℕ) (A : Finset ℤ) {m r : ℤ} (hr : r ∈ Ico 0 m) :
    nedost k (otr A) m r = nedost k A m ((-r) % m) := by
  unfold nedost
  rw [otr_klass_card A hr]

lemma otr_izbyt (k : ℕ) (A : Finset ℤ) {m r : ℤ} (hr : r ∈ Ico 0 m) :
    izbyt k (otr A) m r = izbyt k A m ((-r) % m) := by
  unfold izbyt
  rw [otr_klass_card A hr]

lemma otr_sverhN (k : ℕ) (A : Finset ℤ) {m : ℤ} (hm : 1 ≤ m) : sverhN k (otr A) m = sverhN k A m := by
  unfold sverhN
  rw [← ostatki_otrazh (fun r => max 0 (2 * (k : ℤ) - m * (klass A m r).card - (4 * m + 10))) 0 hm]
  exact sum_congr rfl fun r hr => by rw [otr_klass_card A hr, zero_sub]

lemma otr_sverhI (k : ℕ) (A : Finset ℤ) {m : ℤ} (hm : 1 ≤ m) : sverhI k (otr A) m = sverhI k A m := by
  unfold sverhI
  rw [← ostatki_otrazh (fun r => max 0 (m * (klass A m r).card - 2 * (k : ℤ) - (4 * m + 10))) 0 hm]
  exact sum_congr rfl fun r hr => by rw [otr_klass_card A hr, zero_sub]

lemma otr_mesta (a b : ℤ) {m r : ℤ} (hr : r ∈ Ico 0 m) :
    mesta (-b) (-a) m r = otr (mesta a b m ((-r) % m)) := by
  have h := otr_klass (Icc a b) hr
  rwa [← otr_Icc] at h

/-- Минусы отражённой доски это отражённые плюсы исходной. -/
lemma otr_minusy (S D : Finset ℤ) (a b p : ℤ) {m r : ℤ} (hr : r ∈ Ico 0 m) :
    minusy D S (-b) (-a) p m r
      = otr ((mesta a b m ((-r) % m)).filter fun x => razn S D p (p + m) (x - m) = 1) := by
  ext x
  unfold minusy
  rw [otr_mesta a b hr, otr_mem, mem_filter, mem_filter, otr_mem, ← otr_razn_iff, neg_neg]

lemma otr_minusy_card (S D : Finset ℤ) (a b p : ℤ) {m r : ℤ} (hr : r ∈ Ico 0 m) :
    (minusy D S (-b) (-a) p m r).card
      = ((mesta a b m ((-r) % m)).filter fun x => razn S D p (p + m) (x - m) = 1).card := by
  rw [otr_minusy S D a b p hr, otr_card]

/-- Потери строки в одном классе. -/
lemma otr_otkl_mesta (A S D : Finset ℤ) (a b p : ℤ) {m r : ℤ} (hr : r ∈ Ico 0 m) :
    ∑ x ∈ mesta (-b) (-a) m r, otkl (otr A) D S p x = ∑ x ∈ mesta a b m ((-r) % m), otkl A S D p x := by
  rw [otr_mesta a b hr, otr_sum]
  exact sum_congr rfl fun x _ => otr_otkl A S D p x

/-- Потери строки на всём отрезке. -/
lemma otr_otkl_Icc (A S D : Finset ℤ) (a b p : ℤ) :
    ∑ x ∈ Icc (-b) (-a), otkl (otr A) D S p x = ∑ x ∈ Icc a b, otkl A S D p x := by
  rw [otr_Icc, otr_sum]
  exact sum_congr rfl fun x _ => otr_otkl A S D p x

/-! ## Две формулировки из `Osnova9` -/

theorem lemma_otrazhenie : LemmaOtrazhenie := fun k A _ S D _ _ p m hm =>
  ⟨otr_nakryto, otr_kraya, otr_otkl A S D, otr_razn S D p m,
    fun _ h0 h1 => otr_klass_card A (mem_Ico.2 ⟨h0, h1⟩), otr_sverhN k A hm, otr_otr A⟩

/-- Общая часть: класс чист от самого места `x` до правого края. -/
lemma otr_pereliv {k : ℕ} {A S D : Finset ℤ} {a b p m P Psi : ℤ} (hm : 1 ≤ m)
    (h : PerelivMinus k (otr A) D S (-b) (-a) p m P) (hP : P < 2 * m * (Psi + 1)) (X : Finset ℤ)
    (hX : ∀ x ∈ X, a ≤ x ∧ x < b - k ∧ (∀ z, x ≤ z → z ≤ b → z % m = x % m → otkl A S D p z = 0) ∧
      x + p ∈ S ∧ p + m - x ∉ D) : (X.card : ℤ) ≤ Psi := by
  have h1 := h (otr X) ∅ (empty_subset _) (by
    intro y hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hX (-y) (otr_mem.1 hy)
    refine ⟨by omega, by omega, ?_, ?_, notMem_empty _⟩
    · intro z hz hz' hzm
      have h6 := h3 (-z) (by omega) (by omega) (Int.ModEq.neg hzm)
      rwa [← otr_otkl, neg_neg] at h6
    · unfold razn ind
      rw [ite_eq_right (by rwa [show y + (p + m) = p + m - -y by ring]),
        ite_eq_left (by rwa [show p - y = -y + p by ring])]
      norm_num)
  rw [otr_card, sum_empty, mul_zero, add_zero] at h1
  have h2 := lt_of_mul_lt_mul_left (h1.trans_lt hP) (by omega : (0 : ℤ) ≤ 2 * m)
  omega

theorem lemma_pereliv_svyaz : LemmaPerelivSvyaz := by
  intro k A S D a b p m P Psi hm h hP
  refine ⟨fun X hX => otr_pereliv hm h hP X fun x hx => ?_, fun X hX => otr_pereliv hm h hP X fun x hx => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hX x hx
    exact ⟨h1, h2, fun z hz hz' hzm => h3 z (by omega) hz' hzm, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hX x hx
    exact ⟨h1, h2, fun z hz hz' hzm => h3 z (by omega) hz' hzm, h4⟩

end Granica.Porog

#print axioms Granica.Porog.lemma_otrazhenie
#print axioms Granica.Porog.lemma_pereliv_svyaz
#print axioms Granica.Porog.otr_minusy
#print axioms Granica.Porog.otr_otkl_mesta
#print axioms Granica.Porog.otr_otkl_Icc
#print axioms Granica.Porog.otr_klass_nonempty
