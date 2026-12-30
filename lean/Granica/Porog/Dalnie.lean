import Granica.Porog.Osnova6
import Granica.Porog.DveStroki

/-!
# Далёкие строки и лемма A1 с потерями верха (porog400.md, лемма 3)

`G = razn U V p q`, `m = q - p`. Конец класса: место перед первым или последнее место, где `G ≠ 0`.
Вес концов вместе с потерями строк `p` и `t` не больше 2(g + номер строки q).
Места середины с `G x ≠ 0` и места с `G (x-m) ≠ 0` считаются сразу вместе.
-/

namespace Granica.Porog

open Finset

/-! ## Простые оценки -/

private theorem ind_gr (S : Finset ℤ) (x : ℤ) : 0 ≤ ind S x ∧ ind S x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

/-- На свободной строке потери неотрицательны (хватает накрытия). -/
private theorem otkl_neotr {E F U V : Finset ℤ} (hN : Nakryto E F U V) {y : ℤ} (hy : y ∈ F) (x : ℤ) :
    0 ≤ otkl E U V y x := by
  have h := hN x
  unfold otkl ind
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> norm_num
  rcases h h3 y hy with h4 | h4 <;> contradiction

private theorem razn_abs (U V : Finset ℤ) (p q x : ℤ) :
    |razn U V p q x| ≤ ind U (x + q) + ind V (p - x) ∧ |razn U V p q x| ≤ 1 := by
  unfold razn ind
  split_ifs <;> norm_num

/-! ## Концы классов -/

/-- Вес концов в месте `x`: место перед первым и последнее место класса. -/
private def konets (G : ℤ → ℤ) (m a b x : ℤ) : ℤ :=
  (if x - m < a then |G (x - m)| else 0) + (if b < x + m then |G x| else 0)

private theorem konets_neotr (G : ℤ → ℤ) (m a b x : ℤ) : 0 ≤ konets G m a b x := by
  unfold konets
  apply add_nonneg <;> split_ifs <;> first | exact abs_nonneg _ | exact le_rfl

/-- Одно место `e` стоит не больше 1, остальные не дороже `g` на промежутке. -/
private theorem summa_promezh (A : Finset ℤ) (w g : ℤ → ℤ) (e l u : ℤ) (hg : ∀ x, 0 ≤ g x)
    (hw : ∀ x ∈ A, w x ≤ (if x = e then 1 else 0) + (if x ∈ Ioo l u then g x else 0)) :
    ∑ x ∈ A, w x ≤ 1 + ∑ x ∈ Ioo l u, g x := by
  refine (sum_le_sum hw).trans ?_
  rw [sum_add_distrib]
  apply add_le_add
  · rw [sum_ite_eq' A e (fun _ => (1 : ℤ))]
    split_ifs <;> norm_num
  · rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) (fun x _ _ => hg x)

/-- Замена места: сдвиг. -/
private theorem sdvig (f g : ℤ → ℤ) (l u l' u' c : ℤ) (h1 : l' = l + c) (h2 : u' = u + c)
    (h : ∀ x, f x = g (x + c)) : ∑ x ∈ Ioo l u, f x = ∑ y ∈ Ioo l' u', g y := by
  apply sum_nbij' (fun x => x + c) (fun y => y - c) <;> intro x hx <;>
    first | (rw [mem_Ioo] at hx ⊢; omega) | exact h x | ring

/-- Замена места: отражение. -/
private theorem otrazhenie (f g : ℤ → ℤ) (l u l' u' c : ℤ) (h1 : l' = c - u) (h2 : u' = c - l)
    (h : ∀ x, f x = g (c - x)) : ∑ x ∈ Ioo l u, f x = ∑ y ∈ Ioo l' u', g y := by
  apply sum_nbij' (fun x => c - x) (fun y => c - y) <;> intro x hx <;>
    first | (rw [mem_Ioo] at hx ⊢; omega) | exact h x | ring

/-- Концов не больше, чем занятых диагоналей на боковых сторонах, и ещё 2. -/
private theorem summa_kontsov (U V : Finset ℤ) (p q a b : ℤ) :
    ∑ x ∈ Icc a b, konets (razn U V p q) (q - p) a b x
      ≤ 2 + ∑ y ∈ Ioo p q, (ind U (a + y) + ind V (y - a))
        + ∑ y ∈ Ioo p q, (ind U (b + y) + ind V (y - b)) := by
  have hL := summa_promezh (Icc a b)
    (fun x => if x - (q - p) < a then |razn U V p q (x - (q - p))| else 0)
    (fun x => ind U (x + p) + ind V (q - x)) a a (a + (q - p))
    (fun x => add_nonneg (ind_gr ..).1 (ind_gr ..).1) (by
      intro x hx
      rw [mem_Icc] at hx
      obtain ⟨g1, g2⟩ := razn_abs U V p q (x - (q - p))
      have e1 : x - (q - p) + q = x + p := by ring
      have e2 : p - (x - (q - p)) = q - x := by ring
      rw [e1, e2] at g1
      have n1 := (ind_gr U (x + p)).1
      have n2 := (ind_gr V (q - x)).1
      simp only [mem_Ioo]
      split_ifs <;> first | linarith | omega)
  have hR := summa_promezh (Icc a b)
    (fun x => if b < x + (q - p) then |razn U V p q x| else 0)
    (fun x => ind U (x + q) + ind V (p - x)) b (b - (q - p)) b
    (fun x => add_nonneg (ind_gr ..).1 (ind_gr ..).1) (by
      intro x hx
      rw [mem_Icc] at hx
      obtain ⟨g1, g2⟩ := razn_abs U V p q x
      have n1 := (ind_gr U (x + q)).1
      have n2 := (ind_gr V (p - x)).1
      simp only [mem_Ioo]
      split_ifs <;> first | linarith | omega)
  -- суммы по местам равны суммам по высотам
  have s1 := sdvig (fun x => ind U (x + p)) (fun y => ind U (a + y)) a (a + (q - p)) p q (p - a)
    (by ring) (by ring) (fun x => by congr 1; ring)
  have s2 := otrazhenie (fun x => ind V (q - x)) (fun y => ind V (y - a)) a (a + (q - p)) p q (q + a)
    (by ring) (by ring) (fun x => by congr 1; ring)
  have s3 := sdvig (fun x => ind U (x + q)) (fun y => ind U (b + y)) (b - (q - p)) b p q (q - b)
    (by ring) (by ring) (fun x => by congr 1; ring)
  have s4 := otrazhenie (fun x => ind V (p - x)) (fun y => ind V (y - b)) (b - (q - p)) b p q (p + b)
    (by ring) (by ring) (fun x => by congr 1; ring)
  unfold konets
  simp only [sum_add_distrib] at *
  linarith

/-! ## Четыре стороны прямоугольника от строки p до верхней строки t -/

/-- Номер строки `q`: строки ниже `p`, сама `p` и строки между. -/
private theorem nomer_stroki {F : Finset ℤ} {p q : ℤ} (hp : p ∈ F) (hpq : p < q) :
    ((F.filter (· < q)).card : ℤ) = (F.filter (· < p)).card + 1 + ∑ y ∈ Ioo p q, ind F y := by
  have h1 : ∑ y ∈ F, (if y = p then (1 : ℤ) else 0) = 1 := by rw [sum_ite_eq' F p]; simp [hp]
  have h2 : ∑ y ∈ Ioo p q, ind F y = ∑ y ∈ F, (if p < y ∧ y < q then (1 : ℤ) else 0) := by
    unfold ind
    rw [← sum_filter, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext y; simp only [mem_filter, mem_Ioo]; tauto
  rw [h2, ← h1, card_filter, card_filter]
  push_cast
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split_ifs <;> omega

/-- Боковые стороны строго между `p` и `q`, низ и верх. -/
private theorem storony (h1 : KrayChast) {E F U V : Finset ℤ} {a b c t p q : ℤ}
    (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t) (hab : a < b) (hp : p ∈ F)
    (hpq : p < q) (hqt : q ≤ t) :
    ∑ y ∈ Ioo p q, (ind U (a + y) + ind V (y - a)) + ∑ y ∈ Ioo p q, (ind U (b + y) + ind V (y - b))
      + ∑ x ∈ Icc a b, otkl E U V p x + ∑ x ∈ Icc a b, otkl E U V t x + 2
      ≤ 2 * (zapas E F U V + (F.filter (· < q)).card) := by
  have hN' : Nakryto E (F.filter (p ≤ ·)) U V := fun x hx y hy => hN x hx y (mem_filter.mp hy).1
  have hpt : p < t := hpq.trans_le hqt
  have hK : Kraya (F.filter (p ≤ ·)) p t :=
    ⟨mem_filter.mpr ⟨hp, le_rfl⟩, mem_filter.mpr ⟨hF.pravyj, hpt.le⟩,
      fun x hx => ⟨(mem_filter.mp hx).2, (hF.mezhdu x (mem_filter.mp hx).1).2⟩⟩
  have indF : ∀ y, p ≤ y → ind (F.filter (p ≤ ·)) y = ind F y := by
    intro y hy; unfold ind; simp only [mem_filter, hy, and_true]
  have indE : ∀ e ∈ E, ind E e = 1 := by intro e he; simp [ind, he]
  have ip : ind F p = 1 := by simp [ind, hp]
  have it : ind F t = 1 := by simp [ind, hF.pravyj]
  set T : Finset (ℤ × ℤ) := (({a} ×ˢ Ioo p q ∪ {b} ×ˢ Ioo p q) ∪ Icc a b ×ˢ {p}) ∪ Icc a b ×ˢ {t} with hT
  have hTg : T ⊆ granitsa a b p t := by
    rintro ⟨x, y⟩ h
    simp only [hT, granitsa, mem_union, mem_product, mem_singleton, mem_Ioo, mem_Icc, mem_filter] at h ⊢
    omega
  have h5 := (h1 E _ U V a b p t hN' hE hK hab hpt).2 T hTg
  have d1 : Disjoint ({a} ×ˢ Ioo p q) ({b} ×ˢ Ioo p q) := by
    rw [disjoint_left]; rintro ⟨x, y⟩ h h'
    simp only [mem_product, mem_singleton] at h h'; omega
  have d2 : Disjoint ({a} ×ˢ Ioo p q ∪ {b} ×ˢ Ioo p q) (Icc a b ×ˢ {p}) := by
    rw [disjoint_left]; rintro ⟨x, y⟩ h h'
    simp only [mem_union, mem_product, mem_singleton, mem_Ioo] at h h'; omega
  have d3 : Disjoint (({a} ×ˢ Ioo p q ∪ {b} ×ˢ Ioo p q) ∪ Icc a b ×ˢ {p}) (Icc a b ×ˢ {t}) := by
    rw [disjoint_left]; rintro ⟨x, y⟩ h h'
    simp only [mem_union, mem_product, mem_singleton, mem_Ioo] at h h'; omega
  have bok : ∀ e ∈ E, ∑ y ∈ Ioo p q, poterya E (F.filter (p ≤ ·)) U V (e, y)
      = ∑ y ∈ Ioo p q, (ind U (e + y) + ind V (y - e)) - ∑ y ∈ Ioo p q, ind F y := by
    intro e he
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro y hy
    simp only [poterya, indE e he, indF y (mem_Ioo.mp hy).1.le, one_mul]
  have niz : ∀ y, p ≤ y → ind F y = 1 → ∑ x ∈ Icc a b, poterya E (F.filter (p ≤ ·)) U V (x, y)
      = ∑ x ∈ Icc a b, otkl E U V y x := by
    intro y hy hy1
    apply sum_congr rfl
    intro x _
    simp only [poterya, otkl, indF y hy, hy1, mul_one]
  rw [hT, sum_union d3, sum_union d2, sum_union d1] at h5
  simp only [sum_product, sum_singleton] at h5
  rw [bok a hE.levyj, bok b hE.pravyj, niz p le_rfl ip, niz t hpt.le it] at h5
  have hz : zapas E (F.filter (p ≤ ·)) U V = zapas E F U V + (F.filter (· < p)).card := by
    have h := card_filter_add_card_filter_not (s := F) (p ≤ ·)
    simp only [not_le] at h
    unfold zapas
    rw [← h]; push_cast; ring
  have hn := nomer_stroki hp hpq
  rw [hz] at h5
  linarith

/-! ## Один класс -/

private theorem chislo_shagov {m z w : ℤ} (hm : 0 < m) (hzw : z ≤ w) (h : z % m = w % m) :
    ∃ n : ℕ, w = z + n * m := by
  obtain ⟨u, hu⟩ := (Int.ModEq.dvd h : m ∣ w - z)
  have hu0 : 0 ≤ u := by
    by_contra h
    have : m * u < 0 := mul_neg_of_pos_of_neg hm (not_le.mp h)
    omega
  exact ⟨u.toNat, by rw [Int.toNat_of_nonneg hu0]; linarith⟩

/-- Вдоль класса без потерь `G` не убывает. -/
private theorem vozr {G : ℤ → ℤ} {m a b r : ℤ} (hm : 0 < m)
    (hG : ∀ x, a ≤ x → x ≤ b → x % m = r → G (x - m) ≤ G x) {z w : ℤ} (hzw : z ≤ w)
    (hz : a ≤ z + m) (hw : w ≤ b) (hzr : z % m = r) (hwr : w % m = r) : G z ≤ G w := by
  obtain ⟨n, hn⟩ := chislo_shagov hm hzw (hzr.trans hwr.symm)
  induction n generalizing w with
  | zero => rw [hn]; simp
  | succ n ih =>
    have e : z + ((n + 1 : ℕ) : ℤ) * m = (z + n * m) + m := by push_cast; ring
    have h0 : 0 ≤ (n : ℤ) * m := by positivity
    have e2 : w - m = z + n * m := by rw [hn, e]; ring
    have h1 := hG w (by omega) hw hwr
    have h2 := ih (w := w - m) (by omega) (by omega) (by rw [Int.sub_emod_right, hwr]) e2
    exact h2.trans h1

/-- Соседние места класса отстоят не меньше чем на `m`. -/
private theorem shag {m z w : ℤ} (hzw : z < w) (h : z % m = w % m) : z ≤ w - m := by
  have := Int.le_of_dvd (sub_pos.mpr hzw) (Int.ModEq.dvd h)
  omega

private theorem ostatok_le {m y : ℤ} (hm : 0 < m) (hy : 0 ≤ y) : y % m ≤ y := by
  have h1 := Int.mul_ediv_add_emod y m
  have h2 := mul_nonneg hm.le (Int.ediv_nonneg hy hm.le)
  linarith

/-- Класс места `r` на участке [a,b]. -/
private def mesta (m a b r : ℤ) : Finset ℤ := (Icc a b).filter (· % m = r)

/-- Первое место `u` и последнее место `v` непустого класса и вес его концов. -/
private theorem kontsy_klassa (G : ℤ → ℤ) {m a b x : ℤ} (hm : 0 < m) (hx : a ≤ x) (hx' : x ≤ b) :
    ∃ u v, (a ≤ u ∧ u ≤ x ∧ u - m < a ∧ u % m = x % m) ∧
      (x ≤ v ∧ v ≤ b ∧ b < v + m ∧ v % m = x % m) ∧
      |G (u - m)| + |G v| ≤ ∑ y ∈ mesta m a b (x % m), konets G m a b y := by
  have u1 := Int.emod_nonneg (x - a) hm.ne'
  have u2 := Int.emod_lt_of_pos (x - a) hm
  have u3 := ostatok_le (y := x - a) hm (by omega)
  have u4 : (a + (x - a) % m) % m = x % m := by rw [Int.add_emod_emod]; congr 1; ring
  have v1 := Int.emod_nonneg (b - x) hm.ne'
  have v2 := Int.emod_lt_of_pos (b - x) hm
  have v3 := ostatok_le (y := b - x) hm (by omega)
  have v4 : (b - (b - x) % m) % m = x % m := by rw [Int.sub_emod_emod]; congr 1; ring
  refine ⟨a + (x - a) % m, b - (b - x) % m, ⟨by omega, by omega, by omega, u4⟩,
    ⟨by omega, by omega, by omega, v4⟩, ?_⟩
  unfold konets
  rw [sum_add_distrib]
  apply add_le_add
  · refine le_trans ?_ (single_le_sum (f := fun y => if y - m < a then |G (y - m)| else 0)
      (fun y _ => by split_ifs <;> first | exact abs_nonneg _ | exact le_rfl)
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, u4⟩))
    rw [ite_eq_left (by omega)]
  · refine le_trans ?_ (single_le_sum (f := fun y => if b < y + m then |G y| else 0)
      (fun y _ => by split_ifs <;> first | exact abs_nonneg _ | exact le_rfl)
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, v4⟩))
    rw [ite_eq_left (by omega)]

/-- Счёт в классе с одним концом: край класса и все нужные места, кроме одного, лежат в `E`. -/
private theorem odin_konets {E P K : Finset ℤ} {m r h e : ℤ} (he : e ∈ P)
    (hK : K ⊆ klass E m r) (hP : P.erase e ⊆ klass E m r) (hd : Disjoint K P)
    (hh : ((klass E m r).card : ℤ) + 1 ≤ h + K.card) : (P.card : ℤ) ≤ h := by
  have h1 := card_le_card (union_subset hK hP)
  rw [card_union_of_disjoint (hd.mono_right (erase_subset _ _))] at h1
  have h2 := card_erase_add_one he
  omega

/-- Класс без потерь строки `p`: нужных мест середины не больше `h` на каждый конец. -/
private theorem klass_bez_poter {G : ℤ → ℤ} {E : Finset ℤ} {m a b r N h : ℤ} {k : ℕ} (hm : 0 < m)
    (hG1 : ∀ x, |G x| ≤ 1)
    (hG : ∀ x, a ≤ x → x ≤ b → x % m = r → G (x - m) ≤ G x)
    (hmin : ∀ x, a ≤ x → x ≤ b → x % m = r → G x = -1 → x ∈ E)
    (hmax : ∀ x, a ≤ x → x ≤ b → x % m = r → G (x - m) = 1 → x ∈ E)
    (hN : N ≤ 2 * h) (h0 : 0 ≤ h)
    (hNr : (((Ioo (a + k) (b - k)).filter (· % m = r)).card : ℤ) ≤ N)
    (hl : ((klass E m r).card : ℤ) + 1 ≤ h + ((Icc a (a + k)).filter (· % m = r)).card)
    (hr : ((klass E m r).card : ℤ) + 1 ≤ h + ((Icc (b - k) b).filter (· % m = r)).card) :
    (((Ioo (a + k) (b - k)).filter fun x => (G x ≠ 0 ∨ G (x - m) ≠ 0) ∧ x % m = r).card : ℤ)
      ≤ (∑ x ∈ mesta m a b r, konets G m a b x) * h := by
  set P := (Ioo (a + k) (b - k)).filter fun x => (G x ≠ 0 ∨ G (x - m) ≠ 0) ∧ x % m = r with hP
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have k0 : ∀ x ∈ mesta m a b r, 0 ≤ konets G m a b x := fun x _ => konets_neotr ..
  have hPm : ∀ x ∈ P, a + k < x ∧ x < b - k ∧ (G x ≠ 0 ∨ G (x - m) ≠ 0) ∧ x % m = r := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hx
    exact ⟨(mem_Ioo.mp h1).1, (mem_Ioo.mp h1).2, h2, h3⟩
  rcases P.eq_empty_or_nonempty with hP0 | hP0
  · rw [hP0, card_empty]; exact mul_nonneg (sum_nonneg k0) h0
  have hPN : (P.card : ℤ) ≤ N := by
    refine le_trans ?_ hNr
    exact_mod_cast card_le_card (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h1, h3⟩)
  obtain ⟨x, hx⟩ := hP0
  obtain ⟨x1, x2, x3, x4⟩ := hPm x hx
  -- концы класса: место перед первым и последнее
  obtain ⟨u, v, ⟨u1, u2, u3, u4⟩, ⟨v1, v2, v3, v4⟩, hsum⟩ := kontsy_klassa G (a := a) (b := b) hm (x := x)
    (by omega) (by omega)
  rw [x4] at u4 v4 hsum
  have u5 : (u - m) % m = r := by rw [Int.sub_emod_right, u4]
  -- все значения зажаты между значениями на концах
  have niz : ∀ y ∈ P, G (u - m) ≤ G (y - m) ∧ G (y - m) ≤ G y ∧ G y ≤ G v := by
    intro y hy
    obtain ⟨y1, y2, _, y4⟩ := hPm y hy
    have y5 : (y - m) % m = r := by rw [Int.sub_emod_right, y4]
    have e1 : u ≤ y := by
      by_contra hlt
      have := shag (m := m) (not_le.mp hlt) (y4.trans u4.symm); omega
    have e2 : y ≤ v := by
      by_contra hlt
      have := shag (m := m) (not_le.mp hlt) (v4.trans y4.symm); omega
    exact ⟨vozr hm hG (by omega) (by omega) (by omega) u5 y5, hG y (by omega) (by omega) y4,
      vozr hm hG e2 (by omega) v2 y4 v4⟩
  have bu := abs_le.mp (hG1 (u - m))
  have bv := abs_le.mp (hG1 v)
  have nx := niz x hx
  by_cases c1 : G (u - m) = 0
  · by_cases c2 : G v = 0
    · -- концов нет: нужных мест нет
      exfalso; rcases x3 with h3 | h3 <;> apply h3 <;> omega
    · -- справа 1, слева 0
      have ev : (1 : ℤ) ≤ |G v| := Int.one_le_abs c2
      refine le_trans (b := 1 * h) ?_
        (mul_le_mul_of_nonneg_right (by have := abs_nonneg (G (u - m)); omega) h0)
      rw [one_mul]
      have hPv : ∀ y ∈ P, G y = 1 := by
        intro y hy
        have h1 := niz y hy
        rcases (hPm y hy).2.2.1 with h3 | h3 <;> omega
      set e := P.min' ⟨x, hx⟩ with he
      have heP : e ∈ P := min'_mem _ _
      obtain ⟨e1, e2, _, e4⟩ := hPm e heP
      have vE : ∀ z, e < z → z ≤ b → z % m = r → z ∈ klass E m r := by
        intro z z1 z2 z3
        have s := shag z1 (e4.trans z3.symm)
        have g1 := vozr hm hG (z := e) (w := z - m) s (by omega) (by omega) e4
          (by rw [Int.sub_emod_right, z3])
        have g2 := abs_le.mp (hG1 (z - m))
        have g3 := hPv e heP
        exact mem_filter.mpr ⟨hmax z (by omega) z2 z3 (by omega), z3⟩
      refine odin_konets heP ?_ ?_ ?_ hr
      · intro z hz
        obtain ⟨z1, z2⟩ := mem_filter.mp hz
        rw [mem_Icc] at z1
        exact vE z (by omega) z1.2 z2
      · intro z hz
        obtain ⟨z1, z2⟩ := mem_erase.mp hz
        obtain ⟨z3, z4, _, z5⟩ := hPm z z2
        exact vE z (lt_of_le_of_ne (min'_le _ _ z2) (Ne.symm z1)) (by omega) z5
      · rw [disjoint_left]
        intro z hz hz'
        have := (mem_Icc.mp (mem_filter.mp hz).1).1
        have := (hPm z hz').2.1
        omega
  · have eu : (1 : ℤ) ≤ |G (u - m)| := Int.one_le_abs c1
    by_cases c2 : G v = 0
    · -- слева -1, справа 0
      refine le_trans (b := 1 * h) ?_
        (mul_le_mul_of_nonneg_right (by have := abs_nonneg (G v); omega) h0)
      rw [one_mul]
      have hPv : ∀ y ∈ P, G (y - m) = -1 := by
        intro y hy
        have h1 := niz y hy
        rcases (hPm y hy).2.2.1 with h3 | h3 <;> omega
      set e := P.max' ⟨x, hx⟩ with he
      have heP : e ∈ P := max'_mem _ _
      obtain ⟨e1, e2, _, e4⟩ := hPm e heP
      have vE : ∀ z, z < e → a ≤ z → z % m = r → z ∈ klass E m r := by
        intro z z1 z2 z3
        have s := shag z1 (z3.trans e4.symm)
        have g1 := vozr hm hG (z := z) (w := e - m) s (by omega) (by omega) z3
          (by rw [Int.sub_emod_right, e4])
        have g2 := abs_le.mp (hG1 z)
        have g3 := hPv e heP
        exact mem_filter.mpr ⟨hmin z z2 (by omega) z3 (by omega), z3⟩
      refine odin_konets heP ?_ ?_ ?_ hl
      · intro z hz
        obtain ⟨z1, z2⟩ := mem_filter.mp hz
        rw [mem_Icc] at z1
        exact vE z (by omega) z1.1 z2
      · intro z hz
        obtain ⟨z1, z2⟩ := mem_erase.mp hz
        obtain ⟨z3, z4, _, z5⟩ := hPm z z2
        exact vE z (lt_of_le_of_ne (le_max' _ _ z2) z1) (by omega) z5
      · rw [disjoint_left]
        intro z hz hz'
        have := (mem_Icc.mp (mem_filter.mp hz).1).2
        have := (hPm z hz').1
        omega
    · -- два конца
      have ev : (1 : ℤ) ≤ |G v| := Int.one_le_abs c2
      exact (hPN.trans hN).trans (mul_le_mul_of_nonneg_right (by omega) h0)

/-! ## Сборка леммы 3 -/

/-- Сумма по местам участка равна сумме по классам. -/
private theorem po_klassam {m : ℤ} (hm : 0 < m) (A : Finset ℤ) (f : ℤ → ℤ) :
    ∑ r ∈ Ico 0 m, ∑ x ∈ A.filter (· % m = r), f x = ∑ x ∈ A, f x :=
  sum_fiberwise_of_maps_to
    (fun x _ => mem_Ico.mpr ⟨Int.emod_nonneg x hm.ne', Int.emod_lt_of_pos x hm⟩) f

/-- Лемма 3 сильнее, чем в `LemmaDalnie`: оба вида нужных мест считаются вместе. -/
theorem dalnie_vmeste (h1 : KrayChast) {k : ℕ} {E F U V : Finset ℤ} {a b c t p q N h : ℤ}
    (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t) (hab : a < b) (hp : p ∈ F)
    (hq : q ∈ F) (hpq : p < q) (hqt : q < t) (hNh : N ≤ 2 * h)
    (hNr : ∀ r, (((Ioo (a + k) (b - k)).filter (· % (q - p) = r)).card : ℤ) ≤ N)
    (hl : ∀ r, ((klass E (q - p) r).card : ℤ) + 1
      ≤ h + ((Icc a (a + k)).filter (· % (q - p) = r)).card)
    (hr : ∀ r, ((klass E (q - p) r).card : ℤ) + 1
      ≤ h + ((Icc (b - k) b).filter (· % (q - p) = r)).card) :
    (((Ioo (a + k) (b - k)).filter fun x =>
        razn U V p q x ≠ 0 ∨ razn U V p q (x - (q - p)) ≠ 0).card : ℤ)
      ≤ (2 * (zapas E F U V + (F.filter (· < q)).card) - ∑ x ∈ Icc a b, otkl E U V p x
          - ∑ x ∈ Icc a b, otkl E U V t x) * h + (∑ x ∈ Icc a b, otkl E U V p x) * N := by
  have hm : 0 < q - p := sub_pos.mpr hpq
  have hN0 : 0 ≤ N := (Int.natCast_nonneg _).trans (hNr 0)
  have h0 : 0 ≤ h := by omega
  set G := razn U V p q with hG
  -- один класс
  have klass1 : ∀ r ∈ Ico 0 (q - p),
      ∑ x ∈ (Ioo (a + k) (b - k)).filter (· % (q - p) = r),
          (if G x ≠ 0 ∨ G (x - (q - p)) ≠ 0 then (1 : ℤ) else 0)
        ≤ (∑ x ∈ (Icc a b).filter (· % (q - p) = r), konets G (q - p) a b x) * h
          + (∑ x ∈ (Icc a b).filter (· % (q - p) = r), otkl E U V p x) * N := by
    intro r _
    have e : ∑ x ∈ (Ioo (a + k) (b - k)).filter (· % (q - p) = r),
          (if G x ≠ 0 ∨ G (x - (q - p)) ≠ 0 then (1 : ℤ) else 0)
        = (((Ioo (a + k) (b - k)).filter fun x =>
            (G x ≠ 0 ∨ G (x - (q - p)) ≠ 0) ∧ x % (q - p) = r).card : ℤ) := by
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext x; simp only [mem_filter]; tauto
    rw [e]
    have s0 : 0 ≤ ∑ x ∈ (Icc a b).filter (· % (q - p) = r), otkl E U V p x :=
      sum_nonneg fun x _ => otkl_neotr hN hp x
    have s1 : 0 ≤ ∑ x ∈ (Icc a b).filter (· % (q - p) = r), konets G (q - p) a b x :=
      sum_nonneg fun x _ => konets_neotr ..
    rcases s0.eq_or_lt with h2 | h2
    · -- потерь нет
      rw [← h2, zero_mul, add_zero]
      have z0 : ∀ x, a ≤ x → x ≤ b → x % (q - p) = r → otkl E U V p x = 0 := by
        intro x x1 x2 x3
        exact (sum_eq_zero_iff_of_nonneg fun x _ => otkl_neotr hN hp x).mp h2.symm x
          (mem_filter.mpr ⟨mem_Icc.mpr ⟨x1, x2⟩, x3⟩)
      refine klass_bez_poter hm (fun x => (razn_abs U V p q x).2) ?_ ?_ ?_ hNh h0 (hNr r) (hl r) (hr r)
      · intro x x1 x2 x3
        have g1 := razn_shag E U V p q x
        have g2 := otkl_neotr hN hq x
        have g3 := z0 x x1 x2 x3
        rw [hG]; linarith
      · intro x x1 x2 x3 x4
        have g3 := z0 x x1 x2 x3
        by_contra hx
        have g4 := ind_gr U (x + q)
        have g5 := ind_gr U (x + p)
        have g6 : ind E x = 0 := by simp [ind, hx]
        simp only [hG, razn] at x4
        unfold otkl at g3
        omega
      · intro x x1 x2 x3 x4
        have g3 := z0 x x1 x2 x3
        by_contra hx
        have g4 := ind_gr V (p - (x - (q - p)))
        have g5 := ind_gr V (p - x)
        have g6 : ind E x = 0 := by simp [ind, hx]
        have g7 : x - (q - p) + q = x + p := by ring
        simp only [hG, razn, g7] at x4
        unfold otkl at g3
        omega
    · -- есть потеря: хватает размера класса
      have h3 : (((Ioo (a + k) (b - k)).filter fun x =>
          (G x ≠ 0 ∨ G (x - (q - p)) ≠ 0) ∧ x % (q - p) = r).card : ℤ) ≤ N := by
        refine le_trans ?_ (hNr r)
        exact_mod_cast card_le_card (fun x hx => by
          obtain ⟨g1, _, g2⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨g1, g2⟩)
      have h4 := mul_nonneg s1 h0
      have h5 := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr h2) hN0
      linarith
  have hsum := sum_le_sum klass1
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, po_klassam hm, po_klassam hm, po_klassam hm,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hsum
  -- всего концов
  have k1 := summa_kontsov U V p q a b
  have k2 := storony h1 hN hE hF hab hp hpq hqt.le
  refine hsum.trans ?_
  have k3 : ∑ x ∈ Icc a b, konets G (q - p) a b x
      ≤ 2 * (zapas E F U V + (F.filter (· < q)).card) - ∑ x ∈ Icc a b, otkl E U V p x
          - ∑ x ∈ Icc a b, otkl E U V t x := by linarith
  have k4 := mul_le_mul_of_nonneg_right k3 h0
  linarith

/-- Лемма 3 (далёкие строки). -/
theorem lemma_dalnie (h1 : KrayChast) : LemmaDalnie := by
  intro k E F U V a b c t p q N h hN hE hF hab hp hq hpq hqt _ hNh hNr hl hr
  have g := dalnie_vmeste h1 hN hE hF hab hp hq hpq hqt hNh hNr hl hr
  constructor
  · refine le_trans ?_ g
    exact_mod_cast card_le_card (monotone_filter_right _ fun x _ hx => Or.inl hx)
  · refine le_trans ?_ g
    exact_mod_cast card_le_card (monotone_filter_right _ fun x _ hx => Or.inr hx)

/-! ## Лемма A1 с потерями верха -/

/-- Вдоль класса `G` меняется не больше, чем на сумму перемен. -/
private theorem peremeny (G : ℤ → ℤ) {m z w : ℤ} (hm : 0 < m) (n : ℕ) (hw : w = z + n * m) :
    |G w - G z| ≤ ∑ y ∈ (Ioc z w).filter (· % m = z % m), |G y - G (y - m)| := by
  induction n generalizing w with
  | zero => rw [hw]; simp
  | succ n ih =>
    have h0 : 0 ≤ (n : ℤ) * m := by positivity
    have e2 : w - m = z + n * m := by rw [hw]; push_cast; ring
    have h2 := ih e2
    have hn : w ∉ (Ioc z (w - m)).filter (· % m = z % m) := by
      intro h; have := (mem_Ioc.mp (mem_filter.mp h).1).2; omega
    have hs : insert w ((Ioc z (w - m)).filter (· % m = z % m)) ⊆ (Ioc z w).filter (· % m = z % m) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, le_rfl⟩, ?_⟩
        rw [hw, Int.add_mul_emod_self_right]
      · obtain ⟨y1, y2⟩ := mem_filter.mp hy
        rw [mem_Ioc] at y1
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨y1.1, by omega⟩, y2⟩
    have h3 := sum_le_sum_of_subset_of_nonneg (f := fun y => |G y - G (y - m)|) hs
      (fun y _ _ => abs_nonneg _)
    rw [sum_insert hn] at h3
    have h4 := abs_add_le (G w - G (w - m)) (G (w - m) - G z)
    rw [sub_add_sub_cancel] at h4
    linarith

/-- В плохом классе концы и перемены весят не меньше 2. -/
private theorem ves_plohogo {G : ℤ → ℤ} {m a b x : ℤ} (hm : 0 < m) (hx : a ≤ x) (hx' : x ≤ b)
    (h : G x ≠ 0 ∨ G (x - m) ≠ 0) :
    2 ≤ ∑ y ∈ mesta m a b (x % m), (konets G m a b y + |G y - G (y - m)|) := by
  obtain ⟨u, v, ⟨u1, u2, u3, u4⟩, ⟨v1, v2, v3, v4⟩, hsum⟩ := kontsy_klassa G hm hx hx'
  obtain ⟨w, w1, w2, w3, w4⟩ : ∃ w, u - m ≤ w ∧ w ≤ v ∧ w % m = x % m ∧ G w ≠ 0 := by
    rcases h with h | h
    · exact ⟨x, by omega, v1, rfl, h⟩
    · exact ⟨x - m, by omega, by omega, Int.sub_emod_right .., h⟩
  have u5 : (u - m) % m = x % m := by rw [Int.sub_emod_right, u4]
  obtain ⟨n, hn⟩ := chislo_shagov hm w1 (u5.trans w3.symm)
  obtain ⟨n', hn'⟩ := chislo_shagov hm w2 (w3.trans v4.symm)
  have s1 := peremeny G hm n hn
  have s2 := peremeny G hm n' hn'
  rw [u5] at s1
  rw [w3] at s2
  have hd : Disjoint ((Ioc (u - m) w).filter (· % m = x % m)) ((Ioc w v).filter (· % m = x % m)) := by
    rw [disjoint_left]
    intro y hy hy'
    have h1 := (mem_Ioc.mp (mem_filter.mp hy).1).2
    have h2 := (mem_Ioc.mp (mem_filter.mp hy').1).1
    omega
  have hs : (Ioc (u - m) w).filter (· % m = x % m) ∪ (Ioc w v).filter (· % m = x % m)
      ⊆ mesta m a b (x % m) := by
    intro y hy
    have h1 : u - m < y ∧ y ≤ v ∧ y % m = x % m := by
      rcases mem_union.mp hy with hy | hy <;>
      · obtain ⟨y1, y2⟩ := mem_filter.mp hy
        rw [mem_Ioc] at y1
        exact ⟨by omega, by omega, y2⟩
    have h2 := shag h1.1 (u5.trans h1.2.2.symm)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h1.2.2⟩
  have s3 := sum_le_sum_of_subset_of_nonneg (f := fun y => |G y - G (y - m)|) hs
    (fun y _ _ => abs_nonneg _)
  rw [sum_union hd] at s3
  rw [sum_add_distrib]
  have g1 : (1 : ℤ) ≤ |G w| := Int.one_le_abs w4
  have g2 := abs_sub_abs_le_abs_sub (G w) (G (u - m))
  have g3 := abs_sub_abs_le_abs_sub (G w) (G v)
  rw [abs_sub_comm (G w) (G v)] at g3
  linarith

/-- Лемма A1 с потерями верхней строки. `LemmaStroka` не нужна. -/
theorem lemma_dve_stroki_verh (h1 : KrayChast) : LemmaDveStrokiVerh := by
  intro E F U V a b c t p q hN hE hF hab hp hq hpq hqt
  have hm : 0 < q - p := sub_pos.mpr hpq
  set G := razn U V p q with hG
  set B := ((Icc a b).filter fun x => G x ≠ 0 ∨ G (x - (q - p)) ≠ 0).image (· % (q - p)) with hB
  have v0 : ∀ y, 0 ≤ konets G (q - p) a b y + |G y - G (y - (q - p))| :=
    fun y => add_nonneg (konets_neotr ..) (abs_nonneg _)
  -- плохих классов вдвое меньше общего веса
  have k1 : ∑ r ∈ B, (2 : ℤ)
      ≤ ∑ r ∈ B, ∑ y ∈ mesta (q - p) a b r, (konets G (q - p) a b y + |G y - G (y - (q - p))|) := by
    apply sum_le_sum
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact ves_plohogo hm (mem_Icc.mp hx1).1 (mem_Icc.mp hx1).2 hx2
  have k2 := sum_le_sum_of_subset_of_nonneg
    (f := fun r => ∑ y ∈ mesta (q - p) a b r, (konets G (q - p) a b y + |G y - G (y - (q - p))|))
    (s := B) (t := Ico 0 (q - p)) (by
      intro r hr
      obtain ⟨x, _, rfl⟩ := mem_image.mp hr
      exact mem_Ico.mpr ⟨Int.emod_nonneg x hm.ne', Int.emod_lt_of_pos x hm⟩)
    (fun r _ _ => sum_nonneg fun y _ => v0 y)
  have k3 := po_klassam hm (Icc a b) (fun y => konets G (q - p) a b y + |G y - G (y - (q - p))|)
  unfold mesta at k1 k2
  rw [sum_const, nsmul_eq_mul] at k1
  rw [sum_add_distrib] at k3
  -- перемены стоят потерь двух строк
  have k4 : ∑ x ∈ Icc a b, |G x - G (x - (q - p))|
      ≤ ∑ x ∈ Icc a b, otkl E U V p x + ∑ x ∈ Icc a b, otkl E U V q x := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have g1 := otkl_neotr hN hp x
    have g2 := otkl_neotr hN hq x
    rw [hG, razn_shag E, abs_le]
    constructor <;> linarith
  -- концы и строка p, потом строка q; обе оценки с потерями верха
  have k5 := summa_kontsov U V p q a b
  have k6 := storony h1 hN hE hF hab hp hpq hqt.le
  have k7 := storony h1 hN hE hF hab hq (lt_add_one q) (Int.add_one_le_iff.mpr hqt)
  have k8 := nomer_stroki hq (lt_add_one q)
  have k9 : Ioo q (q + 1) = ∅ := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
  rw [k9] at k7 k8
  simp only [sum_empty] at k7 k8
  linarith

end Granica.Porog

#print axioms Granica.Porog.lemma_dalnie
#print axioms Granica.Porog.lemma_dve_stroki_verh
