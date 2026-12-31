import Granica.Porog.Osnova10

/-!
# Лемма H (половина класса), шаги 1, 5, 6 (porog960.md, раздел 2)

Сначала считаются минусы середины по всем классам, где не больше одной потери (`minusy_serediny`):
чистые классы идут в перелив, остальные в лемму о стороне. То же для отражённой доски даёт плюсы.
Классы с двумя и более потерями берутся целиком. Второе неравенство это первое для отражённой доски.
-/

namespace Granica.Porog

open Finset

/-- Потери строки `p` в классе `r`. -/
private def lam (A S D : Finset ℤ) (a b p m r : ℤ) : ℤ := ∑ x ∈ mesta a b m r, otkl A S D p x

/-- Вид α: на каждом минусе класса и левее него потерь нет. -/
private def VidA (A S D : Finset ℤ) (a b p m r : ℤ) : Prop :=
  ∀ x ∈ mesta a b m r, razn S D p (p + m) x = -1 → ∀ z ∈ mesta a b m r, z ≤ x → otkl A S D p z = 0

open Classical in
/-- Классы, где потерь не больше одной, но вид не α. -/
private noncomputable def plohie (A S D : Finset ℤ) (a b p m : ℤ) : Finset ℤ :=
  (Ico 0 m).filter fun r => lam A S D a b p m r ≤ 1 ∧ ¬VidA A S D a b p m r

private theorem otkl_ge {A B S D : Finset ℤ} (hN : Nakryto A B S D) {y : ℤ} (hy : y ∈ B) (x : ℤ) :
    0 ≤ otkl A S D y x := by
  have h := hN x
  unfold otkl ind
  by_cases hx : x ∈ A
  · rcases h hx y hy with h | h <;> simp only [h, hx, ite_true] <;> split_ifs <;> omega
  · simp only [hx, ite_false]; split_ifs <;> omega

private theorem ost_v (x : ℤ) {m : ℤ} (hm : 1 ≤ m) : x % m ∈ Ico 0 m :=
  mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-- На минусе без столбца всегда есть потеря. -/
private theorem minus_poterya {A S D : Finset ℤ} {p q x : ℤ} (h : razn S D p q x = -1) (hx : x ∉ A) :
    1 ≤ otkl A S D p x := by
  unfold razn ind at h
  unfold otkl ind
  simp only [hx, ite_false]
  split_ifs at h ⊢ <;> omega

private theorem lam_ge {A B S D : Finset ℤ} (hN : Nakryto A B S D) {p : ℤ} (hp : p ∈ B) (a b m r : ℤ) :
    0 ≤ lam A S D a b p m r := sum_nonneg fun x _ => otkl_ge hN hp x

/-- В классе без столбцов и не больше чем с одной потерей не больше одного минуса. -/
private theorem minusy_pustogo {A B S D : Finset ℤ} (hN : Nakryto A B S D) {a b p m r : ℤ} (hp : p ∈ B)
    (hl : lam A S D a b p m r ≤ 1) (hA : ¬(klass A m r).Nonempty) :
    ((minusy S D a b p m r).card : ℤ) ≤ 1 := by
  have h1 : ((minusy S D a b p m r).card : ℤ) ≤ ∑ x ∈ minusy S D a b p m r, otkl A S D p x := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    refine minus_poterya hx2 fun hxA => hA ⟨x, mem_filter.2 ⟨hxA, (mem_filter.1 hx1).2⟩⟩
  have h2 : ∑ x ∈ minusy S D a b p m r, otkl A S D p x ≤ lam A S D a b p m r :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => otkl_ge hN hp x
  omega

/-- Минусы середины по всем классам, где не больше одной потери. -/
private theorem minusy_serediny (h2 : LemmaStorona) {k : ℕ} {A B S D : Finset ℤ} {a b p m P : ℤ}
    (hN : Nakryto A B S D) (hK : Kraya A a b) (hp : p ∈ B) (hm : 1 ≤ m)
    (hP : PerelivMinus k A S D a b p m P) {T : Finset ℤ}
    (hT : T = (plohie A S D a b p m).filter fun r => (klass A m r).Nonempty)
    {J : ℕ} {w : ℚ} (hV : Ves J T.card w) :
    ((2 * m * (((Ioo (a + k) (b - k)).filter fun x => lam A S D a b p m (x % m) ≤ 1 ∧
        razn S D p (p + m) x = -1).card : ℤ) : ℤ) : ℚ)
      ≤ ((P + (plohie A S D a b p m).card * (2 * k + 30 * m + 60) : ℤ) : ℚ)
        + w * sverhN k A m + 3 * J * sverhN k (B.filter (p ≤ ·)) m + 2 * J * sverhI k S m := by
  classical
  set T₀ := plohie A S D a b p m with hT₀
  set F := (Ioo (a + k) (b - k)).filter fun x => lam A S D a b p m (x % m) ≤ 1 ∧
        razn S D p (p + m) x = -1 with hF
  have hTT : T ⊆ T₀ := by rw [hT]; exact filter_subset _ _
  have hT0 : ∀ r ∈ T₀, r ∈ Ico 0 m ∧ lam A S D a b p m r ≤ 1 := by
    intro r hr
    rw [hT₀, plohie, mem_filter] at hr
    exact ⟨hr.1, hr.2.1⟩
  have hTI : T ⊆ Ico 0 m := fun r hr => (hT0 r (hTT hr)).1
  -- сторона
  have hs := h2 k A B S D a b p m T J w hN hK hp hm hTI
    (fun r hr => by rw [hT] at hr; exact (mem_filter.1 hr).2) (fun r hr => (hT0 r (hTT hr)).2) hV
  -- перелив
  have hx := hP (F.filter fun x => x % m ∉ T₀) T hTI (by
    intro x hx
    obtain ⟨hxF, hxT⟩ := mem_filter.1 hx
    obtain ⟨hxI, hxl, hxG⟩ := mem_filter.1 hxF
    obtain ⟨hxa, hxb⟩ := mem_Ioo.1 hxI
    refine ⟨hxa, by omega, ?_, hxG, fun h => hxT (hTT h)⟩
    have hv : VidA A S D a b p m (x % m) := by
      by_contra hv
      exact hxT (by rw [hT₀, plohie, mem_filter]; exact ⟨ost_v x hm, hxl, hv⟩)
    intro z hza hzx hzm
    exact hv x (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩) hxG z
      (mem_filter.2 ⟨mem_Icc.2 ⟨hza, by omega⟩, hzm⟩) hzx)
  -- счёт
  have hc : F.card ≤ (F.filter fun x => x % m ∉ T₀).card + ∑ r ∈ T₀, (minusy S D a b p m r).card := by
    have : F ⊆ (F.filter fun x => x % m ∉ T₀) ∪ T₀.biUnion fun r => minusy S D a b p m r := by
      intro x hx
      by_cases h : x % m ∈ T₀
      · refine mem_union_right _ (mem_biUnion.2 ⟨_, h, ?_⟩)
        obtain ⟨hxI, hxl, hxG⟩ := mem_filter.1 hx
        obtain ⟨hxa, hxb⟩ := mem_Ioo.1 hxI
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩, hxG⟩
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hd : ∑ r ∈ T₀, ((minusy S D a b p m r).card : ℤ)
      ≤ ∑ r ∈ T, ((minusy S D a b p m r).card : ℤ) + ((T₀.card : ℤ) - T.card) := by
    rw [← sum_sdiff hTT, add_comm]
    refine Int.add_le_add_left ?_ _
    have : ∑ r ∈ T₀ \ T, ((minusy S D a b p m r).card : ℤ) ≤ ∑ _r ∈ T₀ \ T, (1 : ℤ) := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hr0, hr1⟩ := mem_sdiff.1 hr
      exact minusy_pustogo hN hp (hT0 r hr0).2 fun h => hr1 (by rw [hT]; exact mem_filter.2 ⟨hr0, h⟩)
    have hcs := card_sdiff_add_card_eq_card hTT
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    omega
  have hcard : (T.card : ℤ) ≤ T₀.card := by exact_mod_cast card_le_card hTT
  have hc' : (F.card : ℤ) ≤ (F.filter fun x => x % m ∉ T₀).card
      + ∑ r ∈ T₀, ((minusy S D a b p m r).card : ℤ) := by exact_mod_cast hc
  -- целая часть
  have hz : 2 * m * (F.card : ℤ) + (T.card * (2 * k + 30 * m + 60)
        + 3 * ∑ r ∈ T, izbyt k D m ((p - r) % m))
      ≤ P + T₀.card * (2 * k + 30 * m + 60)
        + 2 * m * ∑ r ∈ T, ((minusy S D a b p m r).card : ℤ) := by
    have e1 := mul_le_mul_of_nonneg_left (hc'.trans (Int.add_le_add_left hd _)) (by omega : 0 ≤ 2 * m)
    have e2 : 0 ≤ ((T₀.card : ℤ) - T.card) * (2 * k + 28 * m + 60) :=
      mul_nonneg (by omega) (by positivity)
    nlinarith [e1, e2, hx]
  have hz' := (Int.cast_le (R := ℚ)).2 hz
  push_cast at hz' hs ⊢
  linarith

/-- Мест одного класса на интервале не больше длины, делённой на m, с округлением вверх. -/
private theorem mest_malo {m : ℤ} (hm : 1 ≤ m) (u v r : ℤ) (huv : u ≤ v) :
    m * (((Ioo u v).filter fun x => x % m = r).card : ℤ) ≤ v - u + 2 * m := by
  have h1 : ((Ioo u v).filter fun x => x % m = r).card ≤ (Icc (u / m) (v / m)).card := by
    refine card_le_card_of_injOn (fun x => x / m) ?_ ?_
    · intro x hx
      obtain ⟨hx, -⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hx1, hx2⟩ := mem_Ioo.1 hx
      exact mem_coe.2 (mem_Icc.2 ⟨Int.ediv_le_ediv (by omega) (by omega), Int.ediv_le_ediv (by omega) (by omega)⟩)
    · intro x hx y hy hxy
      have hx := (mem_filter.1 (mem_coe.1 hx)).2
      have hy := (mem_filter.1 (mem_coe.1 hy)).2
      have e1 := Int.emod_add_mul_ediv x m
      have e2 := Int.emod_add_mul_ediv y m
      have hxy : x / m = y / m := hxy
      rw [hxy] at e1
      omega
  have h2 : u / m ≤ v / m := Int.ediv_le_ediv (by omega) huv
  rw [Int.card_Icc] at h1
  have h3 : (((Ioo u v).filter fun x => x % m = r).card : ℤ) ≤ v / m + 1 - u / m := by omega
  have h4 := mul_le_mul_of_nonneg_left h3 (by omega : 0 ≤ m)
  have e1 := Int.emod_add_mul_ediv u m
  have e2 := Int.emod_add_mul_ediv v m
  have e3 := Int.emod_nonneg v (by omega : m ≠ 0)
  have e4 := Int.emod_lt_of_pos u (by omega : 0 < m)
  linarith

/-- Сумма по отрезку раскладывается по классам. -/
private theorem summa_lam (A S D : Finset ℤ) (a b p : ℤ) {m : ℤ} (hm : 1 ≤ m) :
    ∑ r ∈ Ico 0 m, lam A S D a b p m r = ∑ x ∈ Icc a b, otkl A S D p x :=
  sum_fiberwise_of_maps_to (fun x _ => ost_v x hm) _

/-- Классы, где потерь не меньше двух: места с G(x) = -1 и места x - m с G(x - m) = +1 разные,
и все они лежат на отрезке, который длиннее середины на `m`. -/
private theorem tyazhyolye {k : ℕ} {A S D : Finset ℤ} {a b p m : ℤ} (hm : 1 ≤ m)
    (hab : b - a ≤ 4 * k) :
    2 * m * ((((Ioo (a + k) (b - k)).filter fun x => ¬lam A S D a b p m (x % m) ≤ 1 ∧
          razn S D p (p + m) x = -1).card : ℤ)
        + ((Ioo (a + k) (b - k)).filter fun x => ¬lam A S D a b p m (x % m) ≤ 1 ∧
          razn S D p (p + m) (x - m) = 1).card)
      ≤ (∑ r ∈ (Ico 0 m).filter fun r => ¬lam A S D a b p m r ≤ 1, lam A S D a b p m r)
        * (2 * k + 30 * m + 60) := by
  classical
  set F₁ := (Ioo (a + k) (b - k)).filter fun x => ¬lam A S D a b p m (x % m) ≤ 1 ∧
          razn S D p (p + m) x = -1 with hF₁
  set F₂ := (Ioo (a + k) (b - k)).filter fun x => ¬lam A S D a b p m (x % m) ≤ 1 ∧
          razn S D p (p + m) (x - m) = 1 with hF₂
  have h1 : F₁.card + F₂.card ≤ ∑ r ∈ (Ico 0 m).filter fun r => ¬lam A S D a b p m r ≤ 1,
          ((Ioo (a + k - m) (b - k)).filter fun x => x % m = r).card := by
    have e2 : F₂.card = (F₂.image fun x => x - m).card :=
      (card_image_of_injective _ fun x y h => by simpa using h).symm
    have hd : Disjoint F₁ (F₂.image fun x => x - m) := by
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
      have g1 := (mem_filter.1 hx).2.2
      have g2 := (mem_filter.1 hy).2.2
      omega
    rw [e2, ← card_union_of_disjoint hd]
    refine (card_le_card ?_).trans card_biUnion_le
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨hx1, hx2, -⟩ := mem_filter.1 hx
      obtain ⟨h3, h4⟩ := mem_Ioo.1 hx1
      exact mem_biUnion.2 ⟨x % m, mem_filter.2 ⟨ost_v x hm, hx2⟩,
        mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, h4⟩, rfl⟩⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨hx1, hx2, -⟩ := mem_filter.1 hy
      obtain ⟨h3, h4⟩ := mem_Ioo.1 hx1
      exact mem_biUnion.2 ⟨y % m, mem_filter.2 ⟨ost_v y hm, hx2⟩,
        mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩, Int.sub_emod_right y m⟩⟩
  have h2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℤ).2 h1) (by omega : 0 ≤ 2 * m)
  rw [Nat.cast_add] at h2
  refine h2.trans ?_
  rw [Nat.cast_sum, mul_sum, sum_mul]
  refine sum_le_sum fun r hr => ?_
  have hl : 2 ≤ lam A S D a b p m r := by have := (mem_filter.1 hr).2; omega
  have h4 : 2 * (2 * (k : ℤ) + 30 * m + 60) ≤ lam A S D a b p m r * (2 * k + 30 * m + 60) :=
    mul_le_mul_of_nonneg_right hl (by positivity)
  rcases le_or_gt (a + k - m) (b - k) with h | h
  · have h3 := mest_malo hm (a + k - m) (b - k) r h
    linarith
  · rw [Ioo_eq_empty (by omega)]
    simp only [filter_empty, card_empty, Nat.cast_zero, mul_zero]
    refine le_trans (by positivity) h4

/-! ## Отражение -/

private theorem ost_neg (x m : ℤ) : (-(x % m)) % m = (-x) % m := (Int.mod_modEq x m).neg

private theorem ost_neg2 {r m : ℤ} (hr : r ∈ Ico 0 m) : (-((-r) % m)) % m = r := by
  rw [ost_neg, neg_neg]
  exact Int.emod_eq_of_lt (mem_Ico.1 hr).1 (mem_Ico.1 hr).2

private theorem mesta_neg {a b m r x : ℤ} (hx : x ∈ mesta (-b) (-a) m r) : -x ∈ mesta a b m ((-r) % m) := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  obtain ⟨h3, h4⟩ := mem_Icc.1 h1
  exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, by rw [← h2, ost_neg]⟩

private theorem mesta_neg' {a b m r x : ℤ} (hr : r ∈ Ico 0 m) (hx : x ∈ mesta a b m ((-r) % m)) :
    -x ∈ mesta (-b) (-a) m r := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  obtain ⟨h3, h4⟩ := mem_Icc.1 h1
  exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, by rw [← ost_neg, h2, ost_neg2 hr]⟩

private theorem lam_otr {A S D : Finset ℤ} {p : ℤ}
    (ho : ∀ y x, otkl (otr A) D S y (-x) = otkl A S D y x) (a b : ℤ) {m r : ℤ} (hr : r ∈ Ico 0 m) :
    lam (otr A) D S (-b) (-a) p m r = lam A S D a b p m ((-r) % m) := by
  refine sum_nbij' (fun x => -x) (fun x => -x) (fun x hx => mesta_neg hx) (fun x hx => mesta_neg' hr hx)
    (fun x _ => neg_neg x) (fun x _ => neg_neg x) fun x _ => ?_
  rw [← ho, neg_neg]

/-- Плохие классы доски и отражения разные, вместе с тяжёлыми они стоят не больше всех потерь. -/
private theorem raskhod (h1 : LemmaVidy) {A B S D : Finset ℤ} {a b p m : ℤ} (hN : Nakryto A B S D)
    (hp : p ∈ B) (hq : p + m ∈ B) (hm : 1 ≤ m)
    (ho : ∀ y x, otkl (otr A) D S y (-x) = otkl A S D y x)
    (hr : ∀ x, razn D S p (p + m) (-x) = -razn S D p (p + m) (x - m)) :
    ((plohie A S D a b p m).card : ℤ) + (plohie (otr A) D S (-b) (-a) p m).card
      + ∑ r ∈ (Ico 0 m).filter (fun r => ¬lam A S D a b p m r ≤ 1), lam A S D a b p m r
      ≤ ∑ x ∈ Icc a b, otkl A S D p x := by
  classical
  -- класс плохой в отражении: на плюсе или правее него есть потеря
  let Z : Finset ℤ := (Ico 0 m).filter fun r => lam A S D a b p m r ≤ 1 ∧
    ¬∀ x ∈ mesta a b m r, razn S D p (p + m) (x - m) = 1 → ∀ z ∈ mesta a b m r, x ≤ z → otkl A S D p z = 0
  have hZ : (plohie (otr A) D S (-b) (-a) p m).card ≤ Z.card := by
    refine card_le_card_of_injOn (fun r => (-r) % m) ?_ ?_
    · intro r hr'
      have hr' := mem_coe.1 hr'
      rw [plohie, mem_filter] at hr'
      obtain ⟨hrI, hl, hv⟩ := hr'
      refine mem_coe.2 (mem_filter.2 ⟨ost_v _ hm, by rw [← lam_otr ho a b hrI]; exact hl, fun h => hv ?_⟩)
      intro x hx hG z hz hzx
      have e := hr (-x)
      rw [neg_neg, hG] at e
      have := h (-x) (mesta_neg hx) (by omega) (-z) (mesta_neg hz) (by omega)
      rwa [← ho, neg_neg] at this
    · intro x hx y hy hxy
      have hx := (mem_filter.1 (by simpa only [plohie] using mem_coe.1 hx)).1
      have hy := (mem_filter.1 (by simpa only [plohie] using mem_coe.1 hy)).1
      have hxy : (-x) % m = (-y) % m := hxy
      rw [← ost_neg2 hx, hxy, ost_neg2 hy]
  have hZ' : ((plohie (otr A) D S (-b) (-a) p m).card : ℤ) ≤ Z.card := by exact_mod_cast hZ
  rw [← summa_lam A S D a b p hm]
  refine le_trans (Int.add_le_add_right (Int.add_le_add_left hZ' _) _) ?_
  have c1 : ((plohie A S D a b p m).card : ℤ)
      = ∑ r ∈ Ico 0 m, if lam A S D a b p m r ≤ 1 ∧ ¬VidA A S D a b p m r then 1 else 0 := by
    rw [plohie, card_filter]; push_cast; rfl
  have c2 : (Z.card : ℤ) = ∑ r ∈ Ico 0 m, if lam A S D a b p m r ≤ 1 ∧
      ¬(∀ x ∈ mesta a b m r, razn S D p (p + m) (x - m) = 1 → ∀ z ∈ mesta a b m r, x ≤ z →
        otkl A S D p z = 0) then 1 else 0 := by
    simp only [Z]; rw [card_filter]; push_cast; rfl
  rw [c1, c2, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  have h0 := lam_ge hN hp a b m r
  by_cases hl : lam A S D a b p m r ≤ 1
  · have hv := h1 A B S D a b p m r hN hp hq hm hl
    -- если потерь нет, верны оба вида
    have hz : lam A S D a b p m r = 0 → ∀ z ∈ mesta a b m r, otkl A S D p z = 0 := fun h =>
      (sum_eq_zero_iff_of_nonneg fun x _ => otkl_ge hN hp x).1 h
    by_cases hA : VidA A S D a b p m r
    · by_cases hB : ∀ x ∈ mesta a b m r, razn S D p (p + m) (x - m) = 1 → ∀ z ∈ mesta a b m r, x ≤ z →
          otkl A S D p z = 0
      · rw [ite_eq_right (fun h => h.2 hA), ite_eq_right (fun h => h.2 hB), ite_eq_right (fun h => h hl)]; omega
      · have : lam A S D a b p m r ≠ 0 := fun h => hB fun x _ _ z hz' _ => hz h z hz'
        rw [ite_eq_right (fun h => h.2 hA), ite_eq_left ⟨hl, hB⟩, ite_eq_right (fun h => h hl)]; omega
    · have hB := hv.resolve_left hA
      have : lam A S D a b p m r ≠ 0 := fun h => hA fun x _ _ z hz' _ => hz h z hz'
      rw [ite_eq_left ⟨hl, hA⟩, ite_eq_right (fun h => h.2 hB), ite_eq_right (fun h => h hl)]; omega
  · rw [ite_eq_right (fun h => hl h.1), ite_eq_right (fun h => hl h.1), ite_eq_left hl]; omega

/-- Плюсы середины без сдвига это минусы отражённой доски. -/
private theorem plyusy {k : ℕ} {A S D : Finset ℤ} {a b p m : ℤ} (hm : 1 ≤ m)
    (ho : ∀ y x, otkl (otr A) D S y (-x) = otkl A S D y x)
    (hr : ∀ x, razn D S p (p + m) (-x) = -razn S D p (p + m) (x - m)) :
    ((Ioo (a + k) (b - k)).filter fun x => lam A S D a b p m (x % m) ≤ 1 ∧
        razn S D p (p + m) (x - m) = 1).card
      ≤ ((Ioo (-b + k) (-a - k)).filter fun x => lam (otr A) D S (-b) (-a) p m (x % m) ≤ 1 ∧
        razn D S p (p + m) x = -1).card := by
  refine card_le_card_of_injOn (fun x => -x) ?_ fun x _ y _ hxy => neg_injective hxy
  intro x hx
  obtain ⟨hxI, hl, hG⟩ := mem_filter.1 (mem_coe.1 hx)
  obtain ⟨hx1, hx2⟩ := mem_Ioo.1 hxI
  show -x ∈ _
  refine mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩, ?_, by rw [hr, hG]⟩
  rw [lam_otr ho a b (ost_v _ hm), ost_neg, neg_neg]
  exact hl

/-- Лемма H без сдвига. -/
theorem lemma_h_dve (h1 : LemmaVidy) (h2 : LemmaStorona) (h3 : LemmaOtrazhenie) : LemmaHDve := by
  intro k R A B S D a b p m P₁ P₂ Byu Q hN hK hab hp hq hm hR hP₁ hP₂ hB hQ
  classical
  obtain ⟨o1, o2, ho, hr, -, oN, -⟩ := h3 k A B S D a b p m hm
  set T₁ := (plohie (otr A) D S (-b) (-a) p m).filter fun r => (klass (otr A) m r).Nonempty with hT₁
  set T₂ := (plohie A S D a b p m).filter fun r => (klass A m r).Nonempty with hT₂
  have hras := raskhod h1 hN (a := a) (b := b) hp hq hm ho hr
  have hlam0 : 0 ≤ ∑ r ∈ (Ico 0 m).filter (fun r => ¬lam A S D a b p m r ≤ 1), lam A S D a b p m r :=
    sum_nonneg fun r _ => lam_ge hN hp a b m r
  have c1 : T₁.card ≤ (plohie (otr A) D S (-b) (-a) p m).card := card_le_card (filter_subset _ _)
  have c2 : T₂.card ≤ (plohie A S D a b p m).card := card_le_card (filter_subset _ _)
  obtain ⟨j₁, j₂, w₁, w₂, V₁, V₂, hw, hj⟩ := hQ T₁.card T₂.card (by omega)
  have s2 := minusy_serediny h2 hN hK hp hm hP₁ hT₂ V₂
  have s1 := minusy_serediny h2 (o1 hN) (o2 hK) hp hm hP₂ hT₁ V₁
  rw [oN] at s1
  have hpl := plyusy (k := k) (A := A) (S := S) (D := D) (a := a) (b := b) (p := p) hm ho hr
  have hty := tyazhyolye (k := k) (A := A) (S := S) (D := D) (a := a) (b := b) (p := p) hm hab
  -- каждое из двух множеств делится на тяжёлые классы и остальные
  have raz : ∀ f : ℤ → Prop, ∀ _ : DecidablePred f, ((Ioo (a + k) (b - k)).filter f).card
      ≤ ((Ioo (a + k) (b - k)).filter fun x => ¬lam A S D a b p m (x % m) ≤ 1 ∧ f x).card
        + ((Ioo (a + k) (b - k)).filter fun x => lam A S D a b p m (x % m) ≤ 1 ∧ f x).card := by
    intro f _
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro x hx
    obtain ⟨hxI, hG⟩ := mem_filter.1 hx
    by_cases hl : lam A S D a b p m (x % m) ≤ 1
    · exact mem_union_right _ (mem_filter.2 ⟨hxI, hl, hG⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hxI, hl, hG⟩)
  have r1 := raz (fun x => razn S D p (p + m) x = -1) inferInstance
  have r2 := raz (fun x => razn S D p (p + m) (x - m) = 1) inferInstance
  -- веса уровней не больше Q
  have nN : ∀ X : Finset ℤ, 0 ≤ sverhN k X m := fun X => sum_nonneg fun _ _ => le_max_left _ _
  have nI : ∀ X : Finset ℤ, 0 ≤ sverhI k X m := fun X => sum_nonneg fun _ _ => le_max_left _ _
  have hves : w₁ * sverhN k A m + 3 * j₁ * sverhN k (B.filter (p ≤ ·)) m + 2 * j₁ * sverhI k D m
      + (w₂ * sverhN k A m + 3 * j₂ * sverhN k (B.filter (p ≤ ·)) m + 2 * j₂ * sverhI k S m)
      ≤ Q * Byu := by
    have q1 : (0 : ℚ) ≤ sverhN k A m := by exact_mod_cast nN A
    have q2 : (0 : ℚ) ≤ sverhN k (B.filter (p ≤ ·)) m := by exact_mod_cast nN _
    have q3 : (0 : ℚ) ≤ sverhI k S m := by exact_mod_cast nI S
    have q4 : (0 : ℚ) ≤ sverhI k D m := by exact_mod_cast nI D
    have j1 : (0 : ℚ) ≤ j₁ := Nat.cast_nonneg _
    have j2 : (0 : ℚ) ≤ j₂ := Nat.cast_nonneg _
    have q5 : (sverhN k A m : ℚ) + sverhN k (B.filter (p ≤ ·)) m + sverhI k S m + sverhI k D m ≤ Byu := by
      exact_mod_cast hB
    have e0 := mul_le_mul_of_nonneg_left q5 (by linarith : 0 ≤ Q)
    have e1 := mul_le_mul_of_nonneg_right hw q1
    have e2 := mul_le_mul_of_nonneg_right hj q2
    have e3 := mul_le_mul_of_nonneg_right (by linarith : 2 * (j₂ : ℚ) ≤ Q) q3
    have e4 := mul_le_mul_of_nonneg_right (by linarith : 2 * (j₁ : ℚ) ≤ Q) q4
    linarith
  -- целая часть
  have r3 := (Nat.add_le_add r1 (r2.trans (Nat.add_le_add_left hpl _)))
  have r4 := Nat.cast_le (α := ℤ).2 r3
  push_cast at r4
  have e1 := mul_le_mul_of_nonneg_left r4 (by omega : 0 ≤ 2 * m)
  unfold dve
  have e2 := mul_le_mul_of_nonneg_right (hras.trans hR) (by positivity : 0 ≤ 2 * (k : ℤ) + 30 * m + 60)
  have e1' := (Int.cast_le (R := ℚ)).2 e1
  have e2' := (Int.cast_le (R := ℚ)).2 e2
  have hty' := (Int.cast_le (R := ℚ)).2 hty
  push_cast at e1' e2' hty' s1 s2 ⊢
  linarith

/-- Первое неравенство леммы H: место с G(x) = +1 сдвигается на `m`, пропадает не больше `m` мест. -/
private theorem pervoe (h : LemmaHDve) {k R : ℕ}
    {A B S D : Finset ℤ} {a b p m P₁ P₂ Byu : ℤ} {Q : ℚ} (hN : Nakryto A B S D) (hK : Kraya A a b)
    (hab : b - a ≤ 4 * k) (hp : p ∈ B) (hq : p + m ∈ B) (hm : 1 ≤ m)
    (hR : ∑ x ∈ Icc a b, otkl A S D p x ≤ R)
    (hP₁ : PerelivMinus k A S D a b p m P₁) (hP₂ : PerelivMinus k (otr A) D S (-b) (-a) p m P₂)
    (hB : sverhN k A m + sverhN k (B.filter (p ≤ ·)) m + sverhI k S m + sverhI k D m ≤ Byu)
    (hQ : ∀ n₁ n₂ : ℕ, n₁ + n₂ ≤ R → ∃ (j₁ j₂ : ℕ) (c₁ c₂ : ℚ), Ves j₁ n₁ c₁ ∧ Ves j₂ n₂ c₂ ∧ c₁ + c₂ ≤ Q ∧
      3 * ((j₁ : ℚ) + j₂) ≤ Q) :
    ((2 * m * (((Ioo (a + k) (b - k)).filter fun x => razn S D p (p + m) x ≠ 0).card : ℤ) : ℤ) : ℚ)
      ≤ ((P₁ + P₂ + R * (2 * k + 30 * m + 60) + 2 * m ^ 2 : ℤ) : ℚ) + Q * Byu := by
  have hd := h k R A B S D a b p m P₁ P₂ Byu Q hN hK hab hp hq hm hR hP₁ hP₂ hB hQ
  have hs : ((Ioo (a + k) (b - k)).filter fun x => razn S D p (p + m) x ≠ 0)
      ⊆ ((Ioo (a + k) (b - k)).filter fun x => razn S D p (p + m) x = -1)
        ∪ (((Ioo (a + k) (b - k)).filter fun x => razn S D p (p + m) (x - m) = 1).image (· - m)
          ∪ Ico (b - k - m) (b - k)) := by
    intro x hx
    obtain ⟨hxI, hG⟩ := mem_filter.1 hx
    obtain ⟨hx1, hx2⟩ := mem_Ioo.1 hxI
    have : razn S D p (p + m) x = -1 ∨ razn S D p (p + m) x = 1 := by
      unfold razn ind at hG ⊢
      split_ifs at hG ⊢ <;> omega
    rcases this with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hxI, h⟩)
    · refine mem_union_right _ ?_
      by_cases hb : b - k - m ≤ x
      · exact mem_union_right _ (mem_Ico.2 ⟨hb, hx2⟩)
      · exact mem_union_left _ (mem_image.2 ⟨x + m, mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩,
          by rw [add_sub_cancel_right]; exact h⟩, add_sub_cancel_right _ _⟩)
  have h1 := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) _))
  rw [Int.card_Ico] at h1
  have h2 : (((Ioo (a + k) (b - k)).filter fun x => razn S D p (p + m) x ≠ 0).card : ℤ)
      ≤ dve k S D a b p m + m := by unfold dve; omega
  have h3 := (Int.cast_le (R := ℚ)).2 (mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ 2 * m))
  push_cast at h3 hd ⊢
  linarith

theorem lemma_h (h1 : LemmaVidy) (h2 : LemmaStorona) (h3 : LemmaOtrazhenie) : LemmaH := by
  intro k R A B S D a b p m P₁ P₂ Byu Q hN hK hab hp hq hm hR hP₁ hP₂ hB hQ
  have h0 := lemma_h_dve h1 h2 h3
  refine ⟨pervoe h0 hN hK hab hp hq hm hR hP₁ hP₂ hB hQ, ?_⟩
  obtain ⟨o1, o2, ho, hr, -, oN, oo⟩ := h3 k A B S D a b p m hm
  have hR' : ∑ x ∈ Icc (-b) (-a), otkl (otr A) D S p x ≤ R := by
    refine le_trans (le_of_eq ?_) hR
    refine sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (fun x _ => neg_neg x) (fun x _ => neg_neg x)
      fun x _ => by rw [← ho, neg_neg]
    all_goals
      intro x hx
      have := mem_Icc.1 hx
      exact mem_Icc.2 ⟨by omega, by omega⟩
  have h := pervoe h0 (P₁ := P₂) (P₂ := P₁) (Byu := Byu) (o1 hN) (o2 hK) (by omega) hp hq hm hR' hP₂
    (by rw [oo, neg_neg, neg_neg]; exact hP₁) (by rw [oN]; omega) hQ
  have hc : ((Ioo (a + k) (b - k)).filter fun x => razn S D p (p + m) (x - m) ≠ 0).card
      ≤ ((Ioo (-b + k) (-a - k)).filter fun x => razn D S p (p + m) x ≠ 0).card := by
    refine card_le_card_of_injOn (fun x => -x) ?_ fun x _ y _ hxy => neg_injective hxy
    intro x hx
    obtain ⟨hxI, hG⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨hx1, hx2⟩ := mem_Ioo.1 hxI
    show -x ∈ _
    refine mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩, ?_⟩
    rw [hr]; omega
  have hc' := (Int.cast_le (R := ℚ)).2
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℤ).2 hc) (by omega : 0 ≤ 2 * m))
  refine hc'.trans (h.trans (le_of_eq ?_))
  push_cast
  ring

end Granica.Porog

#print axioms Granica.Porog.lemma_h
#print axioms Granica.Porog.lemma_h_dve
