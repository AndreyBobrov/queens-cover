import Granica.Porog.Osnova

/-!
# Две строки (porog12.md, лемма A1)

`G = razn U V p q`, `δ = q - p`. Вес места `x` из `[a,b]`: `|G x - G (x-δ)|`, ещё 1, если место
первое в своём классе и `G (x-δ) ≠ 0`, и ещё 1, если оно последнее и `G x ≠ 0`.
В плохом классе вес не меньше 2, а весь вес не больше 4(g + номер строки q).
-/

namespace Granica.Porog

open Finset

/-- Шаг разности между строками равен разности отклонений. -/
theorem razn_shag : ∀ (E U V : Finset ℤ) (p q x : ℤ),
    razn U V p q x - razn U V p q (x - (q - p)) = otkl E U V q x - otkl E U V p x := by
  intro E U V p q x
  have e1 : x - (q - p) + q = x + p := by ring
  have e2 : p - (x - (q - p)) = q - x := by ring
  simp only [razn, otkl, e1, e2]
  ring

private theorem ind_neotr (S : Finset ℤ) (x : ℤ) : 0 ≤ ind S x := by
  unfold ind; split_ifs <;> norm_num

/-! ## Улики в одном классе -/

/-- Вес перемены. -/
private def vesS (G : ℤ → ℤ) (d x : ℤ) : ℤ := |G x - G (x - d)|

/-- Вес первого места класса. -/
private def vesL (G : ℤ → ℤ) (d a x : ℤ) : ℤ := if x - d < a ∧ G (x - d) ≠ 0 then 1 else 0

/-- Вес последнего места класса. -/
private def vesR (G : ℤ → ℤ) (d b x : ℤ) : ℤ := if b < x + d ∧ G x ≠ 0 then 1 else 0

private theorem vesS_neotr (G : ℤ → ℤ) (d x : ℤ) : 0 ≤ vesS G d x := abs_nonneg _

private theorem vesL_neotr (G : ℤ → ℤ) (d a x : ℤ) : 0 ≤ vesL G d a x := by
  unfold vesL; split_ifs <;> norm_num

private theorem vesR_neotr (G : ℤ → ℤ) (d b x : ℤ) : 0 ≤ vesR G d b x := by
  unfold vesR; split_ifs <;> norm_num

private theorem vesS_odin {G : ℤ → ℤ} {d x : ℤ} (h : G x ≠ G (x - d)) : 1 ≤ vesS G d x :=
  Int.one_le_abs (sub_ne_zero.mpr h)

/-- Улика слева от ненулевого места (само место тоже годится). -/
private theorem ulika_sleva (G : ℤ → ℤ) (d a : ℤ) (hd : 0 < d) : ∀ (n : ℕ) (x : ℤ), x - a ≤ n → a ≤ x →
    G x ≠ 0 → ∃ z, a ≤ z ∧ z ≤ x ∧ z % d = x % d ∧ (1 ≤ vesS G d z ∨ 1 ≤ vesL G d a z) := by
  intro n
  induction n with
  | zero =>
    intro x hn hx hG
    refine ⟨x, hx, le_rfl, rfl, ?_⟩
    by_cases h : G (x - d) = 0
    · left; exact vesS_odin (by rw [h]; exact hG)
    · right
      have : x - d < a := by push_cast at hn; omega
      simp [vesL, this, h]
  | succ n ih =>
    intro x hn hx hG
    by_cases h : G (x - d) = 0
    · exact ⟨x, hx, le_rfl, rfl, Or.inl (vesS_odin (by rw [h]; exact hG))⟩
    · by_cases h2 : x - d < a
      · exact ⟨x, hx, le_rfl, rfl, Or.inr (by simp [vesL, h2, h])⟩
      · obtain ⟨z, z1, z2, z3, z4⟩ := ih (x - d) (by push_cast at hn; omega) (by omega) h
        exact ⟨z, z1, by omega, by rw [z3, Int.sub_emod_right], z4⟩

/-- Улика справа от ненулевого места: перемена строго правее или последнее место. -/
private theorem ulika_sprava (G : ℤ → ℤ) (d b : ℤ) (hd : 0 < d) : ∀ (n : ℕ) (x : ℤ), b - x ≤ n → x ≤ b →
    G x ≠ 0 → ∃ z, x ≤ z ∧ z ≤ b ∧ z % d = x % d ∧
      ((x < z ∧ 1 ≤ vesS G d z) ∨ 1 ≤ vesR G d b z) := by
  intro n
  induction n with
  | zero =>
    intro x hn hx hG
    refine ⟨x, le_rfl, hx, rfl, Or.inr ?_⟩
    have : b < x + d := by push_cast at hn; omega
    simp [vesR, this, hG]
  | succ n ih =>
    intro x hn hx hG
    by_cases h2 : b < x + d
    · exact ⟨x, le_rfl, hx, rfl, Or.inr (by simp [vesR, h2, hG])⟩
    · by_cases h : G (x + d) = G x
      · obtain ⟨z, z1, z2, z3, z4⟩ :=
          ih (x + d) (by push_cast at hn; omega) (by omega) (by rw [h]; exact hG)
        refine ⟨z, by omega, z2, by rw [z3, Int.add_emod_right], ?_⟩
        rcases z4 with ⟨z5, z6⟩ | z6
        · exact Or.inl ⟨by omega, z6⟩
        · exact Or.inr z6
      · refine ⟨x + d, by omega, by omega, Int.add_emod_right .., Or.inl ⟨by omega, ?_⟩⟩
        apply vesS_odin
        rw [add_sub_cancel_right]; exact h

/-- Три неотрицательных веса: две разные улики дают сумму не меньше 2. -/
private theorem dve_uliki (C : Finset ℤ) (S L R : ℤ → ℤ) (hS : ∀ x, 0 ≤ S x) (hL : ∀ x, 0 ≤ L x)
    (hR : ∀ x, 0 ≤ R x) (u v : ℤ) (hu : u ∈ C) (hv : v ∈ C)
    (h1 : 1 ≤ S u ∨ 1 ≤ L u) (h2 : (u ≠ v ∧ 1 ≤ S v) ∨ 1 ≤ R v) :
    2 ≤ ∑ x ∈ C, (S x + L x + R x) := by
  rw [sum_add_distrib, sum_add_distrib]
  have s0 : 0 ≤ ∑ x ∈ C, S x := sum_nonneg fun x _ => hS x
  have l0 : 0 ≤ ∑ x ∈ C, L x := sum_nonneg fun x _ => hL x
  have r0 : 0 ≤ ∑ x ∈ C, R x := sum_nonneg fun x _ => hR x
  have su : S u ≤ ∑ x ∈ C, S x := single_le_sum (fun x _ => hS x) hu
  have sv : S v ≤ ∑ x ∈ C, S x := single_le_sum (fun x _ => hS x) hv
  have lu : L u ≤ ∑ x ∈ C, L x := single_le_sum (fun x _ => hL x) hu
  have rv : R v ≤ ∑ x ∈ C, R x := single_le_sum (fun x _ => hR x) hv
  rcases h1 with h1 | h1
  · rcases h2 with ⟨ne, h2⟩ | h2
    · have : S u + S v ≤ ∑ x ∈ C, S x := by
        rw [← sum_pair ne]
        exact sum_le_sum_of_subset_of_nonneg
          (by intro z hz; rcases mem_insert.mp hz with rfl | hz
              · exact hu
              · rw [mem_singleton.mp hz]; exact hv) (fun x _ _ => hS x)
      linarith
    · linarith
  · rcases h2 with ⟨_, h2⟩ | h2 <;> linarith

/-- Полный вес места. -/
private def ves (G : ℤ → ℤ) (d a b x : ℤ) : ℤ := vesS G d x + vesL G d a x + vesR G d b x

private theorem ves_neotr (G : ℤ → ℤ) (d a b x : ℤ) : 0 ≤ ves G d a b x :=
  add_nonneg (add_nonneg (vesS_neotr ..) (vesL_neotr ..)) (vesR_neotr ..)

/-- В плохом классе вес не меньше 2. -/
private theorem ves_klassa (G : ℤ → ℤ) (d a b x : ℤ) (hd : 0 < d) (hx : x ∈ Icc a b)
    (h : G x ≠ 0 ∨ G (x - d) ≠ 0) :
    2 ≤ ∑ z ∈ (Icc a b).filter (fun z => z % d = x % d), ves G d a b z := by
  -- класс с ненулевым местом внутри [a,b]
  have glavn : ∀ y ∈ Icc a b, G y ≠ 0 → y % d = x % d →
      2 ≤ ∑ z ∈ (Icc a b).filter (fun z => z % d = x % d), ves G d a b z := by
    intro y hy hG hyx
    rw [mem_Icc] at hy
    obtain ⟨u, u1, u2, u3, u4⟩ := ulika_sleva G d a hd (y - a).toNat y (by omega) hy.1 hG
    obtain ⟨v, v1, v2, v3, v4⟩ := ulika_sprava G d b hd (b - y).toNat y (by omega) hy.2 hG
    refine dve_uliki _ (vesS G d) (vesL G d a) (vesR G d b) (vesS_neotr G d) (vesL_neotr G d a)
      (vesR_neotr G d b) u v ?_ ?_ u4 ?_
    · rw [mem_filter, mem_Icc]; exact ⟨⟨u1, by omega⟩, u3.trans hyx⟩
    · rw [mem_filter, mem_Icc]; exact ⟨⟨by omega, v2⟩, v3.trans hyx⟩
    · rcases v4 with ⟨v5, v6⟩ | v6
      · exact Or.inl ⟨by omega, v6⟩
      · exact Or.inr v6
  by_cases h0 : G x = 0
  · have h1 : G (x - d) ≠ 0 := h.resolve_left (not_not.mpr h0)
    have hx' := mem_Icc.mp hx
    by_cases h2 : x - d < a
    · -- место перед первым не ноль, на первом ноль: улики L и S в одном месте
      have hS : 1 ≤ vesS G d x := vesS_odin (by rw [h0]; exact h1.symm)
      have hL : 1 ≤ vesL G d a x := by simp [vesL, h2, h1]
      have hv : 2 ≤ ves G d a b x := by
        have := vesR_neotr G d b x
        unfold ves; linarith
      exact hv.trans (single_le_sum (f := ves G d a b) (fun z _ => ves_neotr G d a b z)
        (mem_filter.mpr ⟨hx, rfl⟩))
    · exact glavn (x - d) (mem_Icc.mpr ⟨by omega, by omega⟩) h1 (Int.sub_emod_right ..)
  · exact glavn x hx h0 rfl

/-- Плохих классов вдвое меньше, чем весь вес. -/
private theorem klassy_ves (G : ℤ → ℤ) (d a b : ℤ) (hd : 0 < d) :
    2 * ((((Icc a b).filter fun x => G x ≠ 0 ∨ G (x - d) ≠ 0).image (· % d)).card : ℤ)
      ≤ ∑ x ∈ Icc a b, ves G d a b x := by
  set B := ((Icc a b).filter fun x => G x ≠ 0 ∨ G (x - d) ≠ 0).image (· % d) with hB
  have h1 : ∑ r ∈ B, (2 : ℤ) ≤
      ∑ r ∈ B, ∑ z ∈ (Icc a b).filter (fun z => z % d = r), ves G d a b z := by
    apply sum_le_sum
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact ves_klassa G d a b x hd hx1 hx2
  have h2 : ∑ r ∈ B, ∑ z ∈ (Icc a b).filter (fun z => z % d = r), ves G d a b z
      ≤ ∑ x ∈ Icc a b, ves G d a b x :=
    sum_fiberwise_le_sum_of_sum_fiber_nonneg
      (fun r _ => sum_nonneg fun z _ => ves_neotr G d a b z)
  rw [sum_const, nsmul_eq_mul] at h1
  linarith

/-! ## Оценка сумм -/

/-- Перемены: не больше суммы отклонений двух строк. -/
private theorem summa_S (E U V : Finset ℤ) (p q a b : ℤ) (hp : ∀ x ∈ Icc a b, 0 ≤ otkl E U V p x)
    (hq : ∀ x ∈ Icc a b, 0 ≤ otkl E U V q x) :
    ∑ x ∈ Icc a b, vesS (razn U V p q) (q - p) x
      ≤ ∑ x ∈ Icc a b, otkl E U V p x + ∑ x ∈ Icc a b, otkl E U V q x := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have h1 := hp x hx
  have h2 := hq x hx
  unfold vesS
  rw [razn_shag E, abs_le]
  constructor <;> linarith

/-- Ненулевая разность стоит не меньше одной занятой диагонали. -/
private theorem razn_ne (U V : Finset ℤ) (p q x : ℤ) (h : razn U V p q x ≠ 0) :
    1 ≤ ind U (x + q) + ind V (p - x) := by
  unfold razn ind at h
  unfold ind
  split_ifs at h ⊢ <;> simp_all

/-- Отражение промежутка между строками. -/
private theorem otrazh (f : ℤ → ℤ) (p q : ℤ) : ∑ y ∈ Ioo p q, f (p + q - y) = ∑ y ∈ Ioo p q, f y := by
  apply sum_nbij' (fun y => p + q - y) (fun y => p + q - y)
  · intro y hy; rw [mem_Ioo] at hy ⊢; omega
  · intro y hy; rw [mem_Ioo] at hy ⊢; omega
  · intro y _; ring
  · intro y _; ring
  · intro y _; rfl

/-- Сумма по местам со сдвигом: место `k` стоит не больше 1, остальные ложатся на высоты из (p,q). -/
private theorem summa_sdvig (A : Finset ℤ) (w h : ℤ → ℤ) (p q k c : ℤ) (hh : ∀ y, 0 ≤ h y)
    (hw : ∀ x ∈ A, w x ≤ (if x = k then 1 else 0) + (if x + c ∈ Ioo p q then h (x + c) else 0)) :
    ∑ x ∈ A, w x ≤ 1 + ∑ y ∈ Ioo p q, h y := by
  refine (sum_le_sum hw).trans ?_
  rw [sum_add_distrib]
  apply add_le_add
  · rw [sum_ite_eq' A k (fun _ => (1 : ℤ))]
    split_ifs <;> norm_num
  · rw [← sum_filter]
    have inj : Set.InjOn (fun x : ℤ => x + c) (A.filter fun x => x + c ∈ Ioo p q) := by
      intro x _ y _ hxy
      exact add_right_cancel hxy
    rw [← sum_image (f := h) inj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro y _ _; exact hh y

/-- Занятые диагонали на стороне `x = e` между строками, разности отражены. -/
private theorem summa_storona (U V : Finset ℤ) (p q e : ℤ) :
    ∑ y ∈ Ioo p q, (ind U (e + y) + ind V (p + q - y - e))
      = ∑ y ∈ Ioo p q, (ind U (e + y) + ind V (y - e)) := by
  rw [sum_add_distrib, sum_add_distrib, otrazh (fun y => ind V (y - e))]

/-- Первые места классов. -/
private theorem summa_L (U V : Finset ℤ) (p q a b : ℤ) :
    ∑ x ∈ Icc a b, vesL (razn U V p q) (q - p) a x
      ≤ 1 + ∑ y ∈ Ioo p q, (ind U (a + y) + ind V (y - a)) := by
  rw [← summa_storona]
  apply summa_sdvig (Icc a b) _ (fun y => ind U (a + y) + ind V (p + q - y - a)) p q a (p - a)
  · intro y; exact add_nonneg (ind_neotr ..) (ind_neotr ..)
  · intro x hx
    rw [mem_Icc] at hx
    have e1 : a + (x + (p - a)) = x - (q - p) + q := by ring
    have e2 : p + q - (x + (p - a)) - a = p - (x - (q - p)) := by ring
    simp only [e1, e2]
    have n1 := ind_neotr U (x - (q - p) + q)
    have n2 := ind_neotr V (p - (x - (q - p)))
    unfold vesL
    split_ifs with h1 h2 h3 h3 <;> try linarith
    · have := razn_ne _ _ _ _ _ h1.2; linarith
    · exfalso; apply h3; rw [mem_Ioo]
      have := h1.1; clear h1 h3 n1 n2 e1 e2
      omega

/-- Последние места классов. -/
private theorem summa_R (U V : Finset ℤ) (p q a b : ℤ) :
    ∑ x ∈ Icc a b, vesR (razn U V p q) (q - p) b x
      ≤ 1 + ∑ y ∈ Ioo p q, (ind U (b + y) + ind V (y - b)) := by
  rw [← summa_storona]
  apply summa_sdvig (Icc a b) _ (fun y => ind U (b + y) + ind V (p + q - y - b)) p q b (q - b)
  · intro y; exact add_nonneg (ind_neotr ..) (ind_neotr ..)
  · intro x hx
    rw [mem_Icc] at hx
    have e1 : b + (x + (q - b)) = x + q := by ring
    have e2 : p + q - (x + (q - b)) - b = p - x := by ring
    simp only [e1, e2]
    have n1 := ind_neotr U (x + q)
    have n2 := ind_neotr V (p - x)
    unfold vesR
    split_ifs with h1 h2 h3 h3 <;> try linarith
    · have := razn_ne _ _ _ _ _ h1.2; linarith
    · exfalso; apply h3; rw [mem_Ioo]
      have := h1.1; clear h1 h3 n1 n2 e1 e2
      omega

/-! ## Прямоугольник строк от p вверх -/

private theorem ind_da {S : Finset ℤ} {x : ℤ} (h : x ∈ S) : ind S x = 1 := by simp [ind, h]

/-- Сумма единиц по промежутку это число строк в нём. -/
private theorem summa_ind (F : Finset ℤ) (p q : ℤ) :
    ∑ y ∈ Ioo p q, ind F y = ((F.filter fun y => p < y ∧ y < q).card : ℤ) := by
  unfold ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext y
  simp only [mem_filter, mem_Ioo]
  tauto

/-- Номер строки q: строки ниже p, сама p и строки между. -/
private theorem nomer (F : Finset ℤ) (p q : ℤ) (hp : p ∈ F) (hpq : p < q) :
    ((F.filter (· < q)).card : ℤ)
      = (F.filter (· < p)).card + 1 + (F.filter fun y => p < y ∧ y < q).card := by
  have h : F.filter (· < q)
      = (F.filter (· < p) ∪ {p}) ∪ F.filter (fun y => p < y ∧ y < q) := by
    ext y
    simp only [mem_filter, mem_union, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy y p with h3 | h3 | h3
      · exact Or.inl (Or.inl ⟨h1, h3⟩)
      · exact Or.inl (Or.inr h3)
      · exact Or.inr ⟨h1, h3, h2⟩
    · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, _, h3⟩)
      · exact ⟨h1, h2.trans hpq⟩
      · exact ⟨hp, hpq⟩
      · exact ⟨h1, h3⟩
  rw [h, card_union_of_disjoint, card_union_of_disjoint, card_singleton]
  · push_cast; ring
  · rw [disjoint_singleton_right, mem_filter]; exact fun h => lt_irrefl _ h.2
  · rw [disjoint_left]
    intro y hy hy'
    have h2 := (mem_filter.mp hy').2.1
    rcases mem_union.mp hy with h1 | h1
    · exact lt_asymm h2 (mem_filter.mp h1).2
    · rw [mem_singleton.mp h1] at h2; exact lt_irrefl _ h2

/-- Без строк ниже p запас растёт на их число. -/
private theorem zapas_vverh (E F U V : Finset ℤ) (p : ℤ) :
    zapas E (F.filter (p ≤ ·)) U V = zapas E F U V + (F.filter (· < p)).card := by
  have h := card_filter_add_card_filter_not (s := F) (p ≤ ·)
  simp only [not_le] at h
  unfold zapas
  rw [← h]; push_cast; ring

/-- Левая, правая и нижняя стороны прямоугольника строк от p вверх. -/
private theorem tri_storony (h1 : KrayChast) (E F U V : Finset ℤ) (a b p q : ℤ) (hN : Nakryto E F U V)
    (hE : Kraya E a b) (hab : a < b) (hp : p ∈ F) (hz : ∃ z ∈ F, q < z) (hpq : p < q) :
    (∀ x ∈ Icc a b, 0 ≤ otkl E U V p x) ∧
    ∑ y ∈ Ioo p q, (ind U (a + y) + ind V (y - a)) + ∑ y ∈ Ioo p q, (ind U (b + y) + ind V (y - b))
      + ∑ x ∈ Icc a b, otkl E U V p x
      ≤ 2 * (zapas E F U V + (F.filter (· < p)).card)
        + 2 * (F.filter fun y => p < y ∧ y < q).card := by
  set F' := F.filter (p ≤ ·) with hF'
  have hpF : p ∈ F' := mem_filter.mpr ⟨hp, le_rfl⟩
  set t := F'.max' ⟨p, hpF⟩ with ht
  obtain ⟨z, hzF, hqz⟩ := hz
  have hzt : z ≤ t := le_max' _ _ (mem_filter.mpr ⟨hzF, (hpq.trans hqz).le⟩)
  have hqt : q < t := hqz.trans_le hzt
  have hK : Kraya F' p t :=
    ⟨hpF, max'_mem _ _, fun x hx => ⟨(mem_filter.mp hx).2, le_max' _ _ hx⟩⟩
  have hN' : Nakryto E F' U V := fun x hx y hy => hN x hx y (mem_filter.mp hy).1
  obtain ⟨k1, k2⟩ := h1 E F' U V a b p t hN' hE hK hab (hpq.trans hqt)
  -- точки трёх сторон
  have pN : ∀ x, poterya E F' U V (x, p) = otkl E U V p x := by
    intro x; unfold poterya otkl; rw [ind_da hpF, mul_one]
  have pB : ∀ e ∈ E, ∀ y ∈ Ioo p q,
      poterya E F' U V (e, y) = ind U (e + y) + ind V (y - e) - ind F y := by
    intro e he y hy
    have h3 : ind F' y = ind F y := by
      unfold ind; rw [hF']
      simp only [mem_filter, (mem_Ioo.mp hy).1.le, and_true]
    unfold poterya; rw [ind_da he, one_mul]
    simp only [h3]
  have gN : ∀ x ∈ Icc a b, (x, p) ∈ granitsa a b p t := by
    intro x hx
    rw [granitsa, mem_filter, mem_product]
    exact ⟨⟨hx, mem_Icc.mpr ⟨le_rfl, (hpq.trans hqt).le⟩⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  have gB : ∀ e, (e = a ∨ e = b) → ∀ y ∈ Ioo p q, (e, y) ∈ granitsa a b p t := by
    intro e he y hy
    rw [mem_Ioo] at hy
    rw [granitsa, mem_filter, mem_product]
    refine ⟨⟨mem_Icc.mpr ?_, mem_Icc.mpr ⟨hy.1.le, (hy.2.trans hqt).le⟩⟩, ?_⟩
    · rcases he with rfl | rfl
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
    · rcases he with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  refine ⟨fun x hx => by rw [← pN]; exact k1 _ (gN x hx), ?_⟩
  set A := (Ioo p q).image fun y => (a, y) with hA
  set B := (Ioo p q).image fun y => (b, y) with hB
  set N := (Icc a b).image fun x => (x, p) with hNN
  have dAB : Disjoint A B := by
    rw [disjoint_left]
    intro P h2 h3
    obtain ⟨y, _, rfl⟩ := mem_image.mp h2
    obtain ⟨y', _, h4⟩ := mem_image.mp h3
    exact hab.ne' (congrArg Prod.fst h4)
  have dN : Disjoint (A ∪ B) N := by
    rw [disjoint_left]
    intro P h2 h3
    obtain ⟨x, _, rfl⟩ := mem_image.mp h3
    rcases mem_union.mp h2 with h2 | h2 <;>
    · obtain ⟨y, hy, h4⟩ := mem_image.mp h2
      exact (mem_Ioo.mp hy).1.ne' (congrArg Prod.snd h4)
  have hT : (A ∪ B) ∪ N ⊆ granitsa a b p t := by
    intro P hP
    rcases mem_union.mp hP with hP | hP
    · rcases mem_union.mp hP with hP | hP
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hP; exact gB a (Or.inl rfl) y hy
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hP; exact gB b (Or.inr rfl) y hy
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hP; exact gN x hx
  have h5 := k2 _ hT
  rw [sum_union dN, sum_union dAB, hA, hB, hNN,
    sum_image (fun x _ y _ h => congrArg Prod.snd h),
    sum_image (fun x _ y _ h => congrArg Prod.snd h),
    sum_image (fun x _ y _ h => congrArg Prod.fst h),
    sum_congr rfl (pB a hE.levyj), sum_congr rfl (pB b hE.pravyj),
    sum_congr rfl (fun x _ => pN x), sum_sub_distrib, sum_sub_distrib, summa_ind,
    zapas_vverh] at h5
  linarith

/-- Лемма A1. -/
theorem lemma_dve_stroki (h1 : KrayChast) (h2 : LemmaStroka) : LemmaDveStroki := by
  intro E F U V a b p q hN hE hab hp hq hpq hz
  obtain ⟨t1, t2⟩ := tri_storony h1 E F U V a b p q hN hE hab hp hz hpq
  obtain ⟨s1, s2⟩ := h2 E F U V a b q hN hE hab hq hz
  have k := klassy_ves (razn U V p q) (q - p) a b (sub_pos.mpr hpq)
  have kS := summa_S E U V p q a b t1 s1
  have kL := summa_L U V p q a b
  have kR := summa_R U V p q a b
  have kn := nomer F p q hp hpq
  simp only [ves, sum_add_distrib] at k
  linarith

end Granica.Porog

#print axioms Granica.Porog.razn_shag
#print axioms Granica.Porog.lemma_dve_stroki
