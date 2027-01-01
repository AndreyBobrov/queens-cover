import Granica.Porog.UgolSploshnoj2
import Granica.Porog.ShagDva
import Granica.Porog.Sborka14

/-!
# Сплошной угол невозможен, часть 3: четыре угла и противоречие (`dokazatelstva/ugol-poteri.md`, раздел 7, шаги 5-6)

Читать с конца:
* `net_ugla_s_poteryami`: теорема из раздела 1 текста, теоремы 1, 2 и 3 вместе;
* `net_sploshnogo_ugla`: теорема 3 для доски, любой из четырёх углов;
* `chetyre_ugla`: из одного сплошного угла следуют все четыре (дважды `sosed_verh`/`sosed_vpravo`);
* `geometriya_uglov`: при четырёх сплошных углах занятые суммы и разности это два почти отрезка. Дальше готовый
  `pochti_finish`. Потери столбцов оценены точнее, чем в тексте (клетка угла стоит не больше единицы), поэтому сдвиг
  середин не больше 211, а не 214.
-/

namespace Granica.Porog

open Finset

/-! ## Отражения -/

/-- Отражение столбцов. -/
lemma Nabor.otr_x {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nabor k E F U V a b c t) :
    Nabor k (otr E) F V U (-b) (-a) c t where
  lin :=
    { nakryto := otr_nakryto N.lin.nakryto
      doskaA := fun x hx => by have := N.lin.doskaA _ (otr_mem.1 hx); omega
      doskaB := N.lin.doskaB
      razA := by rw [otr_card]; exact N.lin.razA
      razB := N.lin.razB
      razS := N.lin.razD
      razD := N.lin.razS
      chetS := N.lin.chetD
      chetD := N.lin.chetS }
  kE := otr_kraya N.kE
  kF := N.kF

/-- Отражение строк. -/
lemma Nabor.otr_y {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nabor k E F U V a b c t) :
    Nabor k E (otr F) (otr V) (otr U) a b (-t) (-c) := N.obmen.otr_x.obmen

/-- Все четыре угла сплошные с размахом 70. -/
def Chetyre (U V : Finset ℤ) (a b c t : ℤ) : Prop :=
  Ryad V (c - a) 70 ∧ Ryad U (a + t) 70 ∧ Ryad U (b + c) 70 ∧ Ryad V (t - b) 70

private lemma shir {A : Finset ℤ} {a b k : ℤ} (h : Kraya A a b) (hk : 2 * k ≤ A.card) : 2 * k ≤ b - a + 1 := by
  have h1 := card_le_card fun x hx => mem_Icc.2 (h.mezhdu x hx)
  have h2 := (h.mezhdu a h.levyj).2
  rw [Int.card_Icc] at h1; omega

private lemma str_mesta {E F U V X : Finset ℤ} (hN : Nakryto E F U V) {a b y : ℤ} (hy : y ∈ F) (hX : X ⊆ Icc a b)
    (h : ∀ x ∈ X, x ∉ E ∧ (x + y ∈ U ∨ y - x ∈ V)) : (X.card : ℤ) ≤ potStr E U V a b y := by
  unfold potStr
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine (sum_le_sum fun x hx => ?_).trans
    (sum_le_sum_of_subset_of_nonneg hX fun x _ _ => by rw [← poterya_stroka hy]; exact poterya_neotr hN _)
  obtain ⟨h1, h2⟩ := h x hx
  unfold otkl ind
  rcases h2 with h2 | h2 <;> simp only [h1, h2, ite_true, ite_false] <;> split_ifs <;> simp

/-! ## Шаг 5: четвёртый угол -/

/-- Три угла сплошные: дыра у края `a` или `c` стоит двух потерь, у края `b` или `t` одной. -/
private theorem cena_treh {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nabor k E F U V a b c t) (hk : 200 ≤ k)
    (R1 : Ryad V (c - a) 70) (R2 : Ryad U (a + t) 70) (R3 : Ryad U (b + c) 70) :
    2 * dyrOt E a 70 + 2 * dyrOt F c 70 + dyrOt (otr E) (-b) 70 + dyrOt (otr F) (-t) 70 ≤ 8 := by
  have hN := N.lin.nakryto
  have hz := (zapas_linii N.lin (by omega)).2
  have w1 := shir N.kE (k := k) (by exact_mod_cast N.lin.razA)
  have w2 := shir N.kF (k := k) (by exact_mod_cast N.lin.razB)
  set Ha := (Icc (0 : ℤ) 70).filter fun j => a + j ∉ E with hHa
  set Hc := (Icc (0 : ℤ) 70).filter fun j => c + j ∉ F with hHc
  set Hb := (Icc (0 : ℤ) 70).filter fun j => -b + j ∉ otr E with hHb
  set Ht := (Icc (0 : ℤ) 70).filter fun j => -t + j ∉ otr F with hHt
  have mA : ∀ j ∈ Ha, 1 ≤ j ∧ j ≤ 70 ∧ a + j ∉ E := fun j hj => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    have h1 := mem_Icc.1 h1
    have : j ≠ 0 := fun h => h2 (by rw [h, add_zero]; exact N.kE.levyj)
    exact ⟨by omega, h1.2, h2⟩
  have mC : ∀ j ∈ Hc, 1 ≤ j ∧ j ≤ 70 ∧ c + j ∉ F := fun j hj => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    have h1 := mem_Icc.1 h1
    have : j ≠ 0 := fun h => h2 (by rw [h, add_zero]; exact N.kF.levyj)
    exact ⟨by omega, h1.2, h2⟩
  have mB : ∀ j ∈ Hb, 1 ≤ j ∧ j ≤ 70 ∧ b - j ∉ E := fun j hj => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    have h1 := mem_Icc.1 h1
    rw [otr_mem, show -(-b + j) = b - j by ring] at h2
    have : j ≠ 0 := fun h => h2 (by rw [h, sub_zero]; exact N.kE.pravyj)
    exact ⟨by omega, h1.2, h2⟩
  have mT : ∀ j ∈ Ht, 1 ≤ j ∧ j ≤ 70 ∧ t - j ∉ F := fun j hj => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    have h1 := mem_Icc.1 h1
    rw [otr_mem, show -(-t + j) = t - j by ring] at h2
    have : j ≠ 0 := fun h => h2 (by rw [h, sub_zero]; exact N.kF.pravyj)
    exact ⟨by omega, h1.2, h2⟩
  have oA : Function.Injective fun j : ℤ => a + j := add_right_injective a
  have oC : Function.Injective fun j : ℤ => c + j := add_right_injective c
  have oB : Function.Injective fun j : ℤ => b - j := sub_right_injective
  have oT : Function.Injective fun j : ℤ => t - j := sub_right_injective
  have hDb : DyryStolbtsa F U V b c t (Hc.image fun j => c + j) := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    obtain ⟨h1, h2, h3⟩ := mC j hj
    exact ⟨by omega, by omega, h3, Or.inl (by rw [show b + (c + j) = b + c + j by ring]; exact R3 j (abs_le.2 (by omega)))⟩
  have hDa : DyryStolbtsa F U V a c t ((Hc.image fun j => c + j) ∪ Ht.image fun j => t - j) := fun y hy => by
    rcases mem_union.1 hy with h | h
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
      obtain ⟨h1, h2, h3⟩ := mC j hj
      exact ⟨by omega, by omega, h3, Or.inr (by rw [show c + j - a = c - a + j by ring]; exact R1 j (abs_le.2 (by omega)))⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
      obtain ⟨h1, h2, h3⟩ := mT j hj
      exact ⟨by omega, by omega, h3, Or.inl (by rw [show a + (t - j) = a + t + -j by ring]; exact R2 _ (abs_le.2 (by omega)))⟩
  have p := poteri_s_dyrami hN N.kE N.kF (by omega) (by omega) hDa hDb
  have d1 : Disjoint (Hc.image fun j => c + j) (Ht.image fun j => t - j) := disjoint_left.2 fun y h1 h2 => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
    obtain ⟨j, hj, e⟩ := mem_image.1 h2
    have := mC i hi; have := mT j hj; omega
  have d2 : Disjoint (Ha.image fun j => a + j) (Hb.image fun j => b - j) := disjoint_left.2 fun y h1 h2 => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
    obtain ⟨j, hj, e⟩ := mem_image.1 h2
    have := mA i hi; have := mB j hj; omega
  have q1 := str_mesta (a := a) (b := b) (X := (Ha.image fun j => a + j) ∪ Hb.image fun j => b - j) hN N.kF.levyj (fun x hx => by
    rcases mem_union.1 hx with h | h <;> obtain ⟨j, hj, rfl⟩ := mem_image.1 h
    · have := mA j hj; exact mem_Icc.2 (by omega)
    · have := mB j hj; exact mem_Icc.2 (by omega)) fun x hx => by
    rcases mem_union.1 hx with h | h <;> obtain ⟨j, hj, rfl⟩ := mem_image.1 h
    · obtain ⟨h1, h2, h3⟩ := mA j hj
      exact ⟨h3, Or.inr (by rw [show c - (a + j) = c - a + -j by ring]; exact R1 _ (abs_le.2 (by omega)))⟩
    · obtain ⟨h1, h2, h3⟩ := mB j hj
      exact ⟨h3, Or.inl (by rw [show b - j + c = b + c + -j by ring]; exact R3 _ (abs_le.2 (by omega)))⟩
  have q2 := str_mesta (a := a) (b := b) (X := Ha.image fun j => a + j) hN N.kF.pravyj (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    have := mA j hj; exact mem_Icc.2 (by omega)) fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, h2, h3⟩ := mA j hj
    exact ⟨h3, Or.inl (by rw [show a + j + t = a + t + j by ring]; exact R2 _ (abs_le.2 (by omega)))⟩
  rw [card_union_of_disjoint d1, card_image_of_injective _ oC, card_image_of_injective _ oT] at p
  rw [card_union_of_disjoint d2, card_image_of_injective _ oA, card_image_of_injective _ oB] at q1
  rw [card_image_of_injective _ oA] at q2
  have mi : 0 ≤ mimo U V a b c t := by unfold mimo; positivity
  have e1 : dyrOt E a 70 = Ha.card := rfl
  have e2 : dyrOt F c 70 = Hc.card := rfl
  have e3 : dyrOt (otr E) (-b) 70 = Hb.card := rfl
  have e4 : dyrOt (otr F) (-t) 70 = Ht.card := rfl
  rw [e1, e2, e3, e4]
  push_cast at p q1
  omega

/-- **Шаги 1-5.** Если угол (a, c) сплошной с размахом 125, то все четыре угла сплошные с размахом 70. -/
theorem chetyre_ugla {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nabor k E F U V a b c t) (hk : 587 ≤ k)
    (R : Ryad V (c - a) 125) : Chetyre U V a b c t := by
  have h8 := dyr_ne_bolshe N (by omega) le_rfl R
  have R2 := sosed_verh N hk (by norm_num) le_rfl R (by omega) (by omega)
  have R3 := sosed_vpravo N hk (by norm_num) le_rfl R (by omega) (by omega)
  have R1 : Ryad V (c - a) 70 := fun j hj => R j (hj.trans (by norm_num))
  refine ⟨R1, R2, R3, ?_⟩
  have h := cena_treh N (by omega) R1 R2 R3
  rcases le_or_gt (dyrOt (otr E) (-b) 70) 4 with h4 | h4
  · -- идём вверх от угла (b, c)
    have := sosed_verh N.otr_x hk le_rfl (by norm_num) (by rwa [sub_neg_eq_add, add_comm]) (by omega) (by omega)
    rwa [neg_add_eq_sub] at this
  · -- идём вправо от угла (a, t)
    have := sosed_vpravo N.otr_y hk le_rfl (by norm_num) (R2.obmen (by ring)) (by omega) (by omega)
    intro j hj
    have h1 := this (-j) (by rwa [abs_neg])
    rw [otr_mem] at h1
    rwa [show -(b + -t + -j) = t - b + j by ring] at h1

/-! ## Шаг 6: два почти отрезка -/

/-- Чисел одной чётности от `s` до `t` ровно (t - s)/2 + 1. -/
private theorem chetnyh (s t π : ℤ) (hs : s % 2 = π) (ht : t % 2 = π) (h : s ≤ t) :
    2 * (((Icc s t).filter fun u => u % 2 = π).card : ℤ) = t - s + 2 := by
  have e : ((Icc s t).filter fun u => u % 2 = π) = (Finset.range ((t - s) / 2 + 1).toNat).image fun i : ℕ => s + 2 * i := by
    ext u
    simp only [mem_filter, mem_Icc, mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨((u - s) / 2).toNat, by omega, by omega⟩
    · rintro ⟨i, h1, rfl⟩
      omega
  rw [e, card_image_of_injective _ fun i j h => by simpa using h, card_range]
  omega

/-- Размер куска: не больше, чем чисел этой чётности, и не меньше их без лишних. -/
private theorem dlina {U : Finset ℤ} {l r p q : ℤ} {s t : ℤ → ℤ} {N : ℕ} (h : Kusok U l r p q s t)
    (hN : (lishnie U s t).card ≤ N) {π : ℤ} (hπ : π = 0 ∨ π = 1) :
    t π - s π + 2 ≤ 2 * ((U.filter fun u => u % 2 = π).card : ℤ) ∧
    2 * ((U.filter fun u => u % 2 = π).card : ℤ) ≤ t π - s π + 2 + 2 * N := by
  have hc := chetnyh (s π) (t π) π (h.chS π hπ) (h.chT π hπ) (h.por π hπ)
  constructor
  · rw [← hc]
    have : ((Icc (s π) (t π)).filter fun u => u % 2 = π).card ≤ (U.filter fun u => u % 2 = π).card := by
      refine card_le_card fun u hu => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      obtain ⟨h3, h4⟩ := mem_Icc.1 h1
      exact mem_filter.2 ⟨h.polno u (by rw [h2]; exact h3) (by rw [h2]; exact h4), h2⟩
    omega
  · have : (U.filter fun u => u % 2 = π).card
        ≤ ((Icc (s π) (t π)).filter fun u => u % 2 = π).card + (lishnie U s t).card := by
      refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      by_cases h3 : s π ≤ u ∧ u ≤ t π
      · exact mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 h3, h2⟩)
      · refine mem_union_right _ (mem_filter.2 ⟨h1, ?_⟩)
        rw [h2]; omega
    omega

/-- Две чётности вместе дают всё. -/
private theorem po_chetnosti (U : Finset ℤ) :
    (U.filter fun u => u % 2 = 0).card + (U.filter fun u => u % 2 = 1).card = U.card := by
  rw [← card_filter_add_card_filter_not (s := U) fun u => u % 2 = 0]
  congr 2
  ext u
  simp only [mem_filter]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- Числа шага 6. `X`, `Y` потери двух крайних и двух соседних строк, `d` дыр за тройками, `h` до них, `p` свободных
строк до троек, `o`, `o'` прямых мимо. -/
private theorem chisla_uglov {X Y d h p g₀ g o o' : ℤ} (hd : 0 ≤ d) (h0 : 0 ≤ h) (hg0 : g₀ ≤ 4) (hdh : h + d ≤ g₀)
    (hp : p ≤ 2 * h) (hg : g = g₀ + p) (ho : 0 ≤ o) (ho' : 0 ≤ o') (h1 : X + 2 * d + 2 * o + 2 * o' ≤ 2 * g)
    (h2 : Y + 2 * d ≤ 2 * g + 4) :
    (X + Y + 2) * (1 + d) + o ≤ 90 ∧ (X + Y + 2) * (1 + d) + o' ≤ 90 ∧
      2 * p + 2 * (g - o - o') + 2 * (2 * ((X + Y + 2) * (1 + d)) + o + o') ≤ 390 := by
  have hd4 : d ≤ 4 := by omega
  subst hg
  refine ⟨?_, ?_, ?_⟩ <;> interval_cases d <;> omega

private theorem proizv2 {x y d₁ d₂ : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) :
    x * (1 + d₁) + y * (1 + d₂) ≤ (x + y) * (1 + (d₁ + d₂)) := by
  nlinarith [mul_nonneg hx h2, mul_nonneg hy h1]

/-- Потери столбца вместе с угловыми клетками: угловая стоит не больше единицы. -/
private theorem stolb_s_uglami {F U V : Finset ℤ} {c t x : ℤ} (hc : c ∈ F) (ht : t ∈ F) (hct : c < t) :
    potStolb F U V c t x ≤ potStolb F U V (c + 1) (t - 1) x + 2 := by
  have e : Icc c t = insert c (insert t (Icc (c + 1) (t - 1))) := by
    ext y; simp only [mem_Icc, mem_insert]; omega
  unfold potStolb
  rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega)]
  have h : ∀ y ∈ F, ind U (x + y) + ind V (y - x) - ind F y ≤ 1 := fun y hy => by
    unfold ind; simp only [hy, ite_true]; split_ifs <;> norm_num
  have := h c hc
  have := h t ht
  linarith

/-- Строки c' < t', с которых начинаются первые тройки свободных строк снизу и сверху. За ними на глубине до `M₁`, `M₂`
дыр `e₁`, `e₂`, перед ними `p` свободных строк и `h` дыр. `g₀` запас всей доски, `g` запас прямоугольника [a,b]×[c',t'].
Каждая дыра стоит двух потерь, поэтому она вычтена из потерь строк дважды. -/
structure KrajStrok (E F U V : Finset ℤ) (a b c' t' : ℤ) (e₁ e₂ : ℕ) (h p g₀ g M₁ M₂ : ℤ) : Prop where
  f0 : c' ∈ F
  f1 : c' + 1 ∈ F
  f2 : c' + 2 ∈ F
  f0' : t' ∈ F
  f1' : t' - 1 ∈ F
  f2' : t' - 2 ∈ F
  por : c' + 100 < t'
  raz : ((F.filter fun y => c' ≤ y ∧ y ≤ t').card : ℤ) + p = F.card
  h0 : 0 ≤ h
  p0 : 0 ≤ p
  malo : p ≤ 2 * h
  g4 : g₀ ≤ 4
  dyr : h + (e₁ + e₂) ≤ g₀
  gg : g = g₀ + p
  zap : g = zapas E (F.filter fun y => c' ≤ y ∧ y ≤ t') U V
  pot0 : potStr E U V a b c' + potStr E U V a b t' + 2 * (e₁ + e₂) + 2 * mimo U V a b c' t' ≤ 2 * g
  pot1 : potStr E U V a b (c' + 1) + potStr E U V a b (t' - 1) + 2 * (e₁ + e₂) ≤ 2 * (g + 2)
  okno1 : potStr E U V a b c' + potStr E U V a b (c' + 1) + e₁ + 2 ≤ M₁
  okno2 : potStr E U V a b t' + potStr E U V a b (t' - 1) + e₂ + 2 ≤ M₂
  dn : dyryVverh F c' 3 M₁ ≤ e₁
  dv : dyryVniz F t' 3 M₂ ≤ e₂

set_option maxHeartbeats 400000 in
/-- **Шаг 6, первые тройки строк.** -/
theorem kraj_strok {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nabor k E F U V a b c t) (hk : 587 ≤ k)
    (Ch : Chetyre U V a b c t) : ∃ c' t' e₁ e₂ h p g₀ g M₁ M₂, c ≤ c' ∧ t' ≤ t ∧ KrajStrok E F U V a b c' t' e₁ e₂ h p g₀ g M₁ M₂ := by
  obtain ⟨R1, R2, R3, R4⟩ := Ch
  have hL := N.lin
  have hN := hL.nakryto
  have hz4 := zapas_linii hL (by omega)
  have w1 := shir N.kE (k := k) (by exact_mod_cast hL.razA)
  have w2 := shir N.kF (k := k) (by exact_mod_cast hL.razB)
  have Ny := N.otr_y
  obtain ⟨g₀, hg₀⟩ : ∃ g, g = zapas E F U V := ⟨_, rfl⟩
  -- занятая строка у края стоит потерь обоих столбцов
  have oba : ∀ y, (c ≤ y ∧ y ≤ c + 70) ∨ (t - 70 ≤ y ∧ y ≤ t) → (a + y ∈ U ∨ y - a ∈ V) ∧ (b + y ∈ U ∨ y - b ∈ V) := by
    rintro y (h | h)
    · have h1 := R1 (y - c) (abs_le.2 (by omega))
      have h3 := R3 (y - c) (abs_le.2 (by omega))
      exact ⟨Or.inr (by rwa [show c - a + (y - c) = y - a by ring] at h1), Or.inl (by rwa [show b + c + (y - c) = b + y by ring] at h3)⟩
    · have h2 := R2 (y - t) (abs_le.2 (by omega))
      have h4 := R4 (y - t) (abs_le.2 (by omega))
      exact ⟨Or.inl (by rwa [show a + t + (y - t) = a + y by ring] at h2), Or.inr (by rwa [show t - b + (y - t) = y - b by ring] at h4)⟩
  set Hc := (Icc (0 : ℤ) 70).filter fun j => c + j ∉ F with hHc
  set Ht := (Icc (0 : ℤ) 70).filter fun j => -t + j ∉ otr F with hHt
  have mT : ∀ j, -t + j ∉ otr F ↔ t - j ∉ F := fun j => by rw [otr_mem, show -(-t + j) = t - j by ring]
  have oC : Function.Injective fun j : ℤ => c + j := add_right_injective c
  have oT : Function.Injective fun j : ℤ => t - j := sub_right_injective
  -- дыры строк с номерами от m снизу и от n сверху
  set D : ℤ → ℤ → Finset ℤ := fun m n => (((Icc m 70).filter fun j => c + j ∉ F).image fun j => c + j) ∪
    ((Icc n 70).filter fun j => -t + j ∉ otr F).image fun j => t - j with hD
  have mD : ∀ m n, ∀ y ∈ D m n, y ∉ F ∧ ((c + m ≤ y ∧ y ≤ c + 70) ∨ (t - 70 ≤ y ∧ y ≤ t - n)) := fun m n y hy => by
    rcases mem_union.1 hy with h | h <;> obtain ⟨j, hj, rfl⟩ := mem_image.1 h <;> obtain ⟨h1, h2⟩ := mem_filter.1 hj <;>
      have h1 := mem_Icc.1 h1
    · exact ⟨h2, Or.inl (by omega)⟩
    · exact ⟨(mT j).1 h2, Or.inr (by omega)⟩
  have cD : ∀ m n, 0 ≤ m → 0 ≤ n → (D m n).card = ((Icc m 70).filter fun j => c + j ∉ F).card + ((Icc n 70).filter fun j => -t + j ∉ otr F).card :=
    fun m n hm hn => by
      rw [hD, card_union_of_disjoint (disjoint_left.2 fun y h1 h2 => ?_), card_image_of_injective _ oC, card_image_of_injective _ oT]
      obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
      obtain ⟨j, hj, e⟩ := mem_image.1 h2
      have := mem_Icc.1 (mem_filter.1 hi).1
      have := mem_Icc.1 (mem_filter.1 hj).1
      omega
  -- всего дыр не больше запаса
  have vsegoD : ((dyrOt F c 70 : ℤ) + dyrOt (otr F) (-t) 70) ≤ g₀ := by
    have kr : ∀ y ∈ D 0 0, c < y ∧ y < t := fun y hy => by
      obtain ⟨h1, h2⟩ := mD 0 0 y hy
      have n1 : y ≠ c := fun h => h1 (h ▸ N.kF.levyj)
      have n2 : y ≠ t := fun h => h1 (h ▸ N.kF.pravyj)
      omega
    have h := poteri_s_dyrami hN N.kE N.kF (by omega) (by omega)
      (fun y hy => ⟨(kr y hy).1, (kr y hy).2, (mD 0 0 y hy).1, (oba y (by have := (mD 0 0 y hy).2; omega)).1⟩ : DyryStolbtsa F U V a c t (D 0 0))
      (fun y hy => ⟨(kr y hy).1, (kr y hy).2, (mD 0 0 y hy).1, (oba y (by have := (mD 0 0 y hy).2; omega)).2⟩ : DyryStolbtsa F U V b c t (D 0 0))
    have h1 := potStr_neotr hN a b N.kF.levyj
    have h2 := potStr_neotr hN a b N.kF.pravyj
    have h3 : 0 ≤ mimo U V a b c t := by unfold mimo; positivity
    rw [cD 0 0 le_rfl le_rfl] at h
    unfold dyrOt
    push_cast at h
    omega
  -- тройки снизу и сверху
  obtain ⟨j₁, i₁, h₁, e₁, q₁, T₁⟩ := trojka_est N.kF (M := 70) (by omega)
  obtain ⟨j₂, i₂, h₂, e₂, q₂, T₂⟩ := trojka_est Ny.kF (M := 70) (by omega)
  have v1 := T₁.vsego
  have v2 := T₂.vsego
  have j10 : 0 ≤ j₁ := by have := T₁.q0; have := T₁.rj; omega
  have j20 : 0 ≤ j₂ := by have := T₂.q0; have := T₂.rj; omega
  have dl1 := T₁.dlina
  have dl2 := T₂.dlina
  have i10 := T₁.i00
  have i20 := T₂.i00
  have e10 := T₁.h10
  have e20 := T₂.h10
  have ma1 : i₁ ≤ 2 * h₁ := by have := T₁.malo; have := T₁.q0; omega
  have ma2 : i₂ ≤ 2 * h₂ := by have := T₂.malo; have := T₂.q0; omega
  have h10 : 0 ≤ h₁ := T₁.q0.trans T₁.qh
  have h20 : 0 ≤ h₂ := T₂.q0.trans T₂.qh
  have vn1 := T₁.vnutri
  have vn2 := T₂.vnutri
  obtain ⟨c', hc'⟩ : ∃ x, x = c + j₁ := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ x, x = t - j₂ := ⟨_, rfl⟩
  have f0 : c' ∈ F := hc' ▸ T₁.e0
  have f1 : c' + 1 ∈ F := hc' ▸ T₁.e1
  have f2 : c' + 2 ∈ F := hc' ▸ T₁.e2
  have f0' : t' ∈ F := by have := otr_mem.1 T₂.e0; rwa [show -(-t + j₂) = t' by rw [ht']; ring] at this
  have f1' : t' - 1 ∈ F := by have := otr_mem.1 T₂.e1; rwa [show -(-t + j₂ + 1) = t' - 1 by rw [ht']; ring] at this
  have f2' : t' - 2 ∈ F := by have := otr_mem.1 T₂.e2; rwa [show -(-t + j₂ + 2) = t' - 2 by rw [ht']; ring] at this
  -- строки от c' до t'
  obtain ⟨F', hF'⟩ : ∃ F', F' = F.filter fun y => c' ≤ y ∧ y ≤ t' := ⟨_, rfl⟩
  have mF : ∀ y, y ∈ F' ↔ y ∈ F ∧ c' ≤ y ∧ y ≤ t' := fun y => by rw [hF', mem_filter]
  have razF : (F'.card : ℤ) + i₁ + i₂ = F.card := by
    have s1 := card_filter_add_card_filter_not (s := F) fun y => c' ≤ y ∧ y ≤ t'
    have s2 := card_filter_add_card_filter_not (s := F.filter fun y => ¬ (c' ≤ y ∧ y ≤ t')) fun y => y < c'
    rw [← hF'] at s1
    have s3 : ((F.filter fun y => ¬ (c' ≤ y ∧ y ≤ t')).filter fun y => y < c') = F.filter (· < c + j₁) := by
      ext y; simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
    have s4 : ((F.filter fun y => ¬ (c' ≤ y ∧ y ≤ t')).filter fun y => ¬ y < c').card = ((otr F).filter (· < -t + j₂)).card := by
      rw [← otr_card]
      congr 1
      ext y; simp only [otr_mem, mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
    have s5 := T₁.sleva
    have s6 := T₂.sleva
    rw [s3] at s2
    omega
  have hN' : Nakryto E F' U V := fun x hx y hy => hN x hx y ((mF y).1 hy).1
  have kF' : Kraya F' c' t' := ⟨(mF _).2 ⟨f0, le_rfl, by omega⟩, (mF _).2 ⟨f0', by omega, le_rfl⟩, fun y hy => ((mF y).1 hy).2⟩
  obtain ⟨g, hg⟩ : ∃ g, g = zapas E F' U V := ⟨_, rfl⟩
  have hgg : g = g₀ + (i₁ + i₂) := by rw [hg, hg₀]; unfold zapas; omega
  -- потери четырёх строк и дыры
  set D' := D (j₁ + 3) (j₂ + 3) with hD'
  have cD' : (D'.card : ℤ) = e₁ + e₂ := by
    rw [hD', cD _ _ (by omega) (by omega)]; push_cast; rw [T₁.sprava, T₂.sprava]
  have kD : ∀ y ∈ D', y ∉ F ∧ c' + 2 < y ∧ y < t' - 2 ∧ (a + y ∈ U ∨ y - a ∈ V) ∧ (b + y ∈ U ∨ y - b ∈ V) := fun y hy => by
    obtain ⟨h1, h2⟩ := mD _ _ y hy
    exact ⟨h1, by omega, by omega, oba y (by omega)⟩
  have dy : ∀ (G : Finset ℤ) (c₁ t₁ : ℤ), G ⊆ F → c₁ ≤ c' + 2 → t' - 2 ≤ t₁ → DyryStolbtsa G U V a c₁ t₁ D' ∧ DyryStolbtsa G U V b c₁ t₁ D' :=
    fun G c₁ t₁ hG h1 h2 => ⟨fun y hy => by
      obtain ⟨y1, y2, y3, y4, _⟩ := kD y hy; exact ⟨by omega, by omega, fun h => y1 (hG h), y4⟩, fun y hy => by
      obtain ⟨y1, y2, y3, _, y5⟩ := kD y hy; exact ⟨by omega, by omega, fun h => y1 (hG h), y5⟩⟩
  have sF : F' ⊆ F := fun y hy => ((mF y).1 hy).1
  have r0 := poteri_s_dyrami hN' N.kE kF' (by omega) (by omega) (dy F' c' t' sF (by omega) (by omega)).1 (dy F' c' t' sF (by omega) (by omega)).2
  have gr : ∀ (G : Finset ℤ) (c₁ t₁ : ℤ), (∀ y, y ∈ G ↔ y ∈ F' ∧ c₁ ≤ y ∧ y ≤ t₁) → c₁ ∈ F' → t₁ ∈ F' → c₁ ≤ c' + 1 → t' - 1 ≤ t₁ →
      potStr E U V a b c₁ + potStr E U V a b t₁ + 2 * (e₁ + e₂) ≤ 2 * zapas E G U V := fun G c₁ t₁ mG h1 h2 h3 h4 => by
    have hG : G ⊆ F' := fun y hy => ((mG y).1 hy).1
    have q := poteri_s_dyrami (E := E) (F := G) (U := U) (V := V) (a := a) (b := b) (c := c₁) (t := t₁)
      (fun x hx y hy => hN' x hx y (hG hy)) N.kE
      ⟨(mG _).2 ⟨h1, le_rfl, by omega⟩, (mG _).2 ⟨h2, by omega, le_rfl⟩, fun y hy => ((mG y).1 hy).2⟩ (by omega) (by omega)
      (dy G c₁ t₁ (hG.trans sF) (by omega) (by omega)).1 (dy G c₁ t₁ (hG.trans sF) (by omega) (by omega)).2
    have : 0 ≤ mimo U V a b c₁ t₁ := by unfold mimo; positivity
    rw [cD'] at q
    omega
  have m1 : c' + 1 ∈ F' := (mF _).2 ⟨f1, by omega, by omega⟩
  have m1' : t' - 1 ∈ F' := (mF _).2 ⟨f1', by omega, by omega⟩
  have zer : ∀ y ∈ F', zapas E (F'.erase y) U V = g + 1 := fun y hy => by
    have := card_erase_add_one hy
    rw [hg]; unfold zapas; omega
  have b1 := gr (F'.erase c') (c' + 1) t' (fun y => by
    rw [mem_erase, mF]; constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h3, h4⟩, by omega, h4⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1⟩) m1 kF'.pravyj le_rfl (by omega)
  have b2 := gr (F'.erase t') c' (t' - 1) (fun y => by
    rw [mem_erase, mF]; constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h3, h4⟩, h3, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1⟩) kF'.levyj m1' (by omega) le_rfl
  have r3 := gr ((F'.erase c').erase t') (c' + 1) (t' - 1) (fun y => by
    rw [mem_erase, mem_erase, mF]; constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩; exact ⟨⟨h2, h3, h4⟩, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h1⟩) m1 m1' le_rfl le_rfl
  have z2 : zapas E ((F'.erase c').erase t') U V = g + 2 := by
    have h1 := card_erase_add_one kF'.levyj
    have h2 := card_erase_add_one (mem_erase.2 ⟨by omega, kF'.pravyj⟩ : t' ∈ F'.erase c')
    rw [hg]; unfold zapas; omega
  rw [zer c' kF'.levyj] at b1
  rw [zer t' kF'.pravyj] at b2
  rw [z2] at r3
  rw [← hg, cD'] at r0
  have hmi0 : 0 ≤ mimo U V a b c' t' := by unfold mimo; positivity
  obtain ⟨Lc, hLc⟩ : ∃ x, x = potStr E U V a b c' := ⟨_, rfl⟩
  obtain ⟨Lt, hLt⟩ : ∃ x, x = potStr E U V a b t' := ⟨_, rfl⟩
  obtain ⟨Lc', hLc'⟩ : ∃ x, x = potStr E U V a b (c' + 1) := ⟨_, rfl⟩
  obtain ⟨Lt', hLt'⟩ : ∃ x, x = potStr E U V a b (t' - 1) := ⟨_, rfl⟩
  have n1 : 0 ≤ Lc := hLc ▸ potStr_neotr hN a b f0
  have n2 : 0 ≤ Lt := hLt ▸ potStr_neotr hN a b f0'
  have n3 : 0 ≤ Lc' := hLc' ▸ potStr_neotr hN a b f1
  have n4 : 0 ≤ Lt' := hLt' ▸ potStr_neotr hN a b f1'
  rw [← hLc, ← hLt] at r0
  rw [← hLc', ← hLt] at b1
  rw [← hLc, ← hLt'] at b2
  rw [← hLc', ← hLt'] at r3
  have dn : dyryVverh F c' 3 (70 - j₁) ≤ e₁.toNat := by
    have s5 := T₁.sprava
    refine le_trans (card_le_card_of_injOn (fun r => r + j₁) (fun r hr => ?_) fun _ _ _ _ h => add_left_injective j₁ h)
      (show ((Icc (j₁ + 3) 70).filter fun j => c + j ∉ F).card ≤ e₁.toNat by omega)
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hr)
    have h1 := mem_Icc.1 h1
    exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), by rwa [show c + (r + j₁) = c' + r by rw [hc']; ring]⟩)
  have dv : dyryVniz F t' 3 (70 - j₂) ≤ e₂.toNat := by
    have s5 := T₂.sprava
    refine le_trans (card_le_card_of_injOn (fun r => r + j₂) (fun r hr => ?_) fun _ _ _ _ h => add_left_injective j₂ h)
      (show ((Icc (j₂ + 3) 70).filter fun j => -t + j ∉ otr F).card ≤ e₂.toNat by omega)
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hr)
    have h1 := mem_Icc.1 h1
    exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), by
      rw [mT, show t - (r + j₂) = t' - r by rw [ht']; ring]; exact h2⟩)
  have tn1 : ((e₁.toNat : ℕ) : ℤ) = e₁ := Int.toNat_of_nonneg e10
  have tn2 : ((e₂.toNat : ℕ) : ℤ) = e₂ := Int.toNat_of_nonneg e20
  refine ⟨c', t', e₁.toNat, e₂.toNat, h₁ + h₂, i₁ + i₂, g₀, g, 70 - j₁, 70 - j₂, by omega, by omega, ?_⟩
  refine ⟨f0, f1, f2, f0', f1', f2', by omega, ?_, by omega, by omega, by omega, by omega, ?_, hgg, ?_, ?_, ?_, ?_, ?_, dn, dv⟩
  · rw [← hF']; omega
  · rw [tn1, tn2]; omega
  · rw [← hF']; exact hg
  · rw [tn1, tn2, ← hLc, ← hLt]; omega
  · rw [tn1, tn2, ← hLc', ← hLt']; omega
  · rw [tn1, ← hLc, ← hLc']; omega
  · rw [tn2, ← hLt, ← hLt']; omega

set_option maxHeartbeats 400000 in
/-- **Шаг 6, геометрия.** Четыре угла сплошные, прямоугольник не выше, чем шире. Тогда занятые суммы и занятые разности это
два почти отрезка, лишних вместе не больше 180. -/
theorem geometriya_uglov {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nabor k E F U V a b c t) (hk : 587 ≤ k)
    (Ch : Chetyre U V a b c t) (hW : t - c ≤ b - a) :
    ∃ N₁ N₂ : ℕ, N₁ + N₂ ≤ 180 ∧ PochtiOtrezok U N₁ (k + 2) 211 ∧ PochtiOtrezok V N₂ (k + 2) 211 := by
  obtain ⟨c', t', e₁, e₂, h, p, g₀, g, M₁, M₂, hcc, htt, K⟩ := kraj_strok N hk Ch
  have hL := N.lin
  have hN := hL.nakryto
  have hz4 := zapas_linii hL (by omega)
  have w1 := shir N.kE (k := k) (by exact_mod_cast hL.razA)
  obtain ⟨F', hF'⟩ : ∃ F', F' = F.filter fun y => c' ≤ y ∧ y ≤ t' := ⟨_, rfl⟩
  have mF : ∀ y, y ∈ F' ↔ y ∈ F ∧ c' ≤ y ∧ y ≤ t' := fun y => by rw [hF', mem_filter]
  have sF : F' ⊆ F := fun y hy => ((mF y).1 hy).1
  have razF := K.raz
  have hg := K.zap
  rw [← hF'] at razF hg
  have por := K.por
  have hN' : Nakryto E F' U V := fun x hx y hy => hN x hx y (sF hy)
  have kF' : Kraya F' c' t' := ⟨(mF _).2 ⟨K.f0, le_rfl, by omega⟩, (mF _).2 ⟨K.f0', by omega, le_rfl⟩, fun y hy => ((mF y).1 hy).2⟩
  have r0 := K.pot0
  have r3 := K.pot1
  have ok1 := K.okno1
  have ok2 := K.okno2
  obtain ⟨Lc, hLc⟩ : ∃ x, x = potStr E U V a b c' := ⟨_, rfl⟩
  obtain ⟨Lt, hLt⟩ : ∃ x, x = potStr E U V a b t' := ⟨_, rfl⟩
  obtain ⟨Lc', hLc'⟩ : ∃ x, x = potStr E U V a b (c' + 1) := ⟨_, rfl⟩
  obtain ⟨Lt', hLt'⟩ : ∃ x, x = potStr E U V a b (t' - 1) := ⟨_, rfl⟩
  have n1 : 0 ≤ Lc := hLc ▸ potStr_neotr hN a b K.f0
  have n2 : 0 ≤ Lt := hLt ▸ potStr_neotr hN a b K.f0'
  have n3 : 0 ≤ Lc' := hLc' ▸ potStr_neotr hN a b K.f1
  have n4 : 0 ≤ Lt' := hLt' ▸ potStr_neotr hN a b K.f1'
  have h0 := K.h0
  have p0 := K.p0
  have g4 := K.g4
  have hdyr := K.dyr
  have hgg := K.gg
  have malo := K.malo
  -- лишние
  obtain ⟨u1, w1'⟩ := dyry_niz (a := a) (b := b) hN K.f0 K.f1 K.f2 K.dn (by omega)
  obtain ⟨u2, w2'⟩ := dyry_verh (a := a) (b := b) hN K.f0' K.f1' K.f2' K.dv (by omega)
  rw [← hLc, ← hLc'] at u1 w1'
  rw [← hLt, ← hLt'] at u2 w2'
  obtain ⟨oU, hoU⟩ : ∃ x : ℕ, x = (U.filter fun u => u < a + c' ∨ b + t' < u).card := ⟨_, rfl⟩
  obtain ⟨oV, hoV⟩ : ∃ x : ℕ, x = (V.filter fun v => v < c' - b ∨ t' - a < v).card := ⟨_, rfl⟩
  have hmi : mimo U V a b c' t' = oU + oV := by unfold mimo; rw [hoU, hoV]
  rw [hmi, ← hLc, ← hLt] at r0
  rw [← hLc', ← hLt'] at r3
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℕ, n = (lishPravo U (a + c') (b + c')).card + (lishLevo U (a + t') (b + t')).card + oU := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n : ℕ, n = (lishPravo V (c' - b) (c' - a)).card + (lishLevo V (t' - b) (t' - a)).card + oV := ⟨_, rfl⟩
  have summa : (Lc + Lc') * (1 + (e₁ : ℤ)) + 1 + ((Lt + Lt') * (1 + (e₂ : ℤ)) + 1) ≤ (Lc + Lt + (Lc' + Lt') + 2) * (1 + ((e₁ : ℤ) + e₂)) := by
    have h1 := proizv2 (x := Lc + Lc' + 1) (y := Lt + Lt' + 1) (d₁ := e₁) (d₂ := e₂) (by omega) (by omega) (by omega) (by omega)
    rw [show Lc + Lc' + 1 + (Lt + Lt' + 1) = Lc + Lt + (Lc' + Lt') + 2 by ring] at h1
    have h2 : (Lc + Lc' + 1) * (1 + (e₁ : ℤ)) = (Lc + Lc') * (1 + (e₁ : ℤ)) + 1 + e₁ := by ring
    have h3 : (Lt + Lt' + 1) * (1 + (e₂ : ℤ)) = (Lt + Lt') * (1 + (e₂ : ℤ)) + 1 + e₂ := by ring
    omega
  obtain ⟨q1, q2, q3⟩ := chisla_uglov (X := Lc + Lt) (Y := Lc' + Lt') (d := (e₁ : ℤ) + e₂) (h := h) (p := p) (g₀ := g₀) (g := g)
    (o := oU) (o' := oV) (by omega) (by omega) (by omega) (by omega) (by omega) hgg (by omega) (by omega) (by omega) (by omega)
  have k1 : n₁ ≤ 90 := by omega
  have k2 : n₂ ≤ 90 := by omega
  have k3 : 2 * (p) + 2 * (g - oU - oV) + 2 * ((n₁ : ℤ) + n₂) ≤ 390 := by omega
  -- в каждой чётности много чисел
  have razA := hL.razA
  have razB := hL.razB
  have razS := hL.razS
  have razD := hL.razD
  have cS := po_chetnosti U
  have cD0 := po_chetnosti V
  have cS0 := hL.chetS 0
  have cS1 := hL.chetS 1
  have cV0 := hL.chetD 0
  have cV1 := hL.chetD 1
  have hSD : E.card + F.card ≤ U.card + V.card + 2 := by have := hz4.1; unfold zapas at this; omega
  have hW' : t' - c' ≤ b - a := by omega
  obtain ⟨s₁, t₁, K₁, l₁⟩ := lemma_otrezki U (a + c') (a + t') (b + c') (b + t') n₁ (by omega) (by omega) (by omega)
    (by rw [hn₁, hoU]) (by rintro π (rfl | rfl) <;> omega)
  obtain ⟨s₂, t₂, K₂, l₂⟩ := lemma_otrezki V (c' - b) (t' - b) (c' - a) (t' - a) n₂ (by omega) (by omega) (by omega)
    (by rw [hn₂, hoV]) (by rintro π (rfl | rfl) <;> omega)
  have d10 := dlina K₁ l₁ (Or.inl rfl)
  have d11 := dlina K₁ l₁ (Or.inr rfl)
  have d20 := dlina K₂ l₂ (Or.inl rfl)
  have d21 := dlina K₂ l₂ (Or.inr rfl)
  -- середины
  have ch := chetnost_stolbtsov hL (by omega)
  have chF : |((F'.filter fun y => y % 2 = 0).card : ℤ) - (F'.filter fun y => y % 2 = 1).card| ≤ 6 + (p) := by
    have h1 := po_chetnosti F'
    have h2 := po_chetnosti F
    have h3 : (F'.filter fun y => y % 2 = 0).card ≤ (F.filter fun y => y % 2 = 0).card := card_le_card (filter_subset_filter _ sF)
    have h4 : (F'.filter fun y => y % 2 = 1).card ≤ (F.filter fun y => y % 2 = 1).card := card_le_card (filter_subset_filter _ sF)
    have := abs_le.1 ch.2
    rw [abs_le]; omega
  have st := lemma_chetyre_storony E F' U V a b c' t' hN' N.kE kF' (by omega) (by omega)
  rw [← hg, ← hLc, ← hLt, ← hoU, ← hoV] at st
  have sa := stolb_s_uglami (U := U) (V := V) (x := a) kF'.levyj kF'.pravyj (by omega)
  have sb := stolb_s_uglami (U := U) (V := V) (x := b) kF'.levyj kF'.pravyj (by omega)
  obtain ⟨m, m'⟩ := lemma_soglasovanie E F' U V a b c' t' 6 (6 + (p)) n₁ n₂ (Lc + Lt) (2 * (g - oU - oV) - (Lc + Lt) + 4)
    s₁ t₁ s₂ t₂ hN' N.kE kF' (by omega) (by omega) hW' ch.1 chF (by rw [hLc, hLt]) (by omega) K₁ K₂
    (by exact_mod_cast l₁) (by exact_mod_cast l₂)
  refine ⟨n₁, n₂, by omega, ⟨s₁, t₁, ?_, m.trans (by omega), l₁⟩, ⟨s₂, t₂, ?_, m'.trans (by omega), l₂⟩⟩
  · rintro π (rfl | rfl)
    · exact ⟨K₁.chS 0 (Or.inl rfl), K₁.chT 0 (Or.inl rfl), K₁.por 0 (Or.inl rfl), by push_cast; omega⟩
    · exact ⟨K₁.chS 1 (Or.inr rfl), K₁.chT 1 (Or.inr rfl), K₁.por 1 (Or.inr rfl), by push_cast; omega⟩
  · rintro π (rfl | rfl)
    · exact ⟨K₂.chS 0 (Or.inl rfl), K₂.chT 0 (Or.inl rfl), K₂.por 0 (Or.inl rfl), by push_cast; omega⟩
    · exact ⟨K₂.chS 1 (Or.inr rfl), K₂.chT 1 (Or.inr rfl), K₂.por 1 (Or.inr rfl), by push_cast; omega⟩

/-! ## Один сплошной угол даёт все четыре -/

private lemma Ryad.iz_otr {W : Finset ℤ} {v₀ v₁ M : ℤ} (h : Ryad (otr W) v₀ M) (hv : v₁ = -v₀) : Ryad W v₁ M := fun j hj => by
  have h1 := h (-j) (by rwa [abs_neg])
  rw [otr_mem] at h1
  rwa [hv, show -v₀ + j = -(v₀ + -j) by ring]

private lemma Ryad.sdvig {W : Finset ℤ} {v₀ v₁ M : ℤ} (h : Ryad W v₀ M) (hv : v₁ = v₀) : Ryad W v₁ M := hv ▸ h

private lemma Chetyre.iz_otr_x {U V : Finset ℤ} {a b c t : ℤ} (h : Chetyre V U (-b) (-a) c t) : Chetyre U V a b c t :=
  ⟨h.2.2.1.sdvig (by ring), h.2.2.2.sdvig (by ring), h.1.sdvig (by ring), h.2.1.sdvig (by ring)⟩

private lemma Chetyre.iz_otr_y {U V : Finset ℤ} {a b c t : ℤ} (h : Chetyre (otr V) (otr U) a b (-t) (-c)) : Chetyre U V a b c t :=
  ⟨h.2.1.iz_otr (by ring), h.1.iz_otr (by ring), h.2.2.2.iz_otr (by ring), h.2.2.1.iz_otr (by ring)⟩

/-- Какой бы из четырёх углов ни был сплошным с размахом 125, все четыре сплошные с размахом 70. -/
theorem chetyre_iz_lyubogo {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (N : Nabor k E F U V a b c t) (hk : 587 ≤ k)
    (R : Ryad V (c - a) 125 ∨ Ryad U (b + c) 125 ∨ Ryad U (a + t) 125 ∨ Ryad V (t - b) 125) : Chetyre U V a b c t := by
  rcases R with R | R | R | R
  · exact chetyre_ugla N hk R
  · exact (chetyre_ugla N.otr_x hk (R.sdvig (by ring))).iz_otr_x
  · exact (chetyre_ugla N.otr_y hk (R.obmen (by ring))).iz_otr_y
  · exact (chetyre_ugla N.otr_y.otr_x hk (R.obmen (by ring))).iz_otr_x.iz_otr_y

/-! ## Доска -/

/-- Четыре сплошных угла у нарушителя невозможны. -/
private theorem net_chetyreh {k : ℕ} {C : Finset (ℤ × ℤ)} {a b c t : ℤ} (hk : 587 ≤ k) (hC : Narushitel k C)
    (N : Nabor k (svobStolbtsy k C) (svobStroki k C) (zanSummy k C) (zanRaznosti C) a b c t)
    (Ch : Chetyre (zanSummy k C) (zanRaznosti C) a b c t) : False := by
  rcases le_total (t - c) (b - a) with hW | hW
  · obtain ⟨N₁, N₂, h1, h2, h3⟩ := geometriya_uglov N hk Ch hW
    exact pochti_finish k C N₁ N₂ hk hC h1 h2 h3
  · -- меняем оси
    obtain ⟨N₁, N₂, h1, h2, h3⟩ := geometriya_uglov N.obmen hk
      ⟨Ch.1.obmen (by ring), Ch.2.2.1.sdvig (by ring), Ch.2.1.sdvig (by ring), Ch.2.2.2.obmen (by ring)⟩ hW
    refine pochti_finish k (C.image Prod.swap) N₁ N₂ hk (FerziPoKlassam.perestanovka hC) h1 ?_ ?_
    · have : zanSummy k (C.image Prod.swap) = zanSummy k C := by
        unfold zanSummy; rw [image_image]
        exact image_congr fun q _ => by simp only [Function.comp, Prod.fst_swap, Prod.snd_swap]; ring
      rwa [this]
    · have : zanRaznosti (C.image Prod.swap) = otr (zanRaznosti C) := by
        unfold zanRaznosti otr; rw [image_image, image_image]
        exact image_congr fun q _ => by simp only [Function.comp, Prod.fst_swap, Prod.snd_swap]; ring
      rwa [this]

/-- **Теорема 3: сплошной угол невозможен.** n = 4k+1 ≥ 2349, 2k+1 ферзей накрывают доску, условия чётности нет. `a` и `c`
крайние свободные столбец и строка, знаки σ, τ показывают, с какой стороны (любой из четырёх углов). Тогда не могут быть
заняты все диагонали, выходящие из угла (a, c), с отступами от -125 до 125.
English: for n = 4k+1 ≥ 2349, if 2k+1 queens dominate the board without the parity condition, then at no corner of the
rectangle of empty lines are all the diagonals leaving the corner with offsets |j| ≤ 125 occupied. No unproved hypotheses. -/
theorem net_sploshnogo_ugla (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (σ τ a c : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (ha : a ∈ svobStolbtsy k C) (ha' : ∀ x ∈ svobStolbtsy k C, 0 ≤ σ * (x - a))
    (hc : c ∈ svobStroki k C) (hc' : ∀ y ∈ svobStroki k C, 0 ≤ τ * (y - c))
    (hR : ∀ j : ℤ, |j| ≤ 125 → j ∈ izUgla k C σ τ a c) : False := by
  have hL := svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2
  have kE := kraya_est ⟨a, ha⟩
  have kF := kraya_est ⟨c, hc⟩
  have N : Nabor k (svobStolbtsy k C) (svobStroki k C) (zanSummy k C) (zanRaznosti C) _ _ _ _ := ⟨hL, kE, kF⟩
  have a1 := kE.mezhdu a ha
  have c1 := kF.mezhdu c hc
  have a2 := ha' _ kE.levyj
  have a3 := ha' _ kE.pravyj
  have c2 := hc' _ kF.levyj
  have c3 := hc' _ kF.pravyj
  generalize (svobStolbtsy k C).min' ⟨a, ha⟩ = a₀ at *
  generalize (svobStolbtsy k C).max' ⟨a, ha⟩ = b₀ at *
  generalize (svobStroki k C).min' ⟨c, hc⟩ = c₀ at *
  generalize (svobStroki k C).max' ⟨c, hc⟩ = t₀ at *
  have iz : ∀ j : ℤ, |j| ≤ 125 → ∃ q ∈ C, j = τ * (q.2 - 2 * k - c) - σ * (q.1 - 2 * k - a) := fun j hj => by
    obtain ⟨q, hq, h⟩ := mem_image.1 (hR j hj); exact ⟨q, hq, h.symm⟩
  refine net_chetyreh hk hC N (chetyre_iz_lyubogo N hk ?_)
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · obtain rfl : a = a₀ := by omega
    obtain rfl : c = c₀ := by omega
    refine Or.inl fun j hj => ?_
    obtain ⟨q, hq, h⟩ := iz j hj
    exact mem_image.2 ⟨q, hq, by rw [h]; ring⟩
  · obtain rfl : a = a₀ := by omega
    obtain rfl : c = t₀ := by omega
    refine Or.inr (Or.inr (Or.inl fun j hj => ?_))
    obtain ⟨q, hq, h⟩ := iz (-j) (by rwa [abs_neg])
    exact mem_image.2 ⟨q, hq, by linarith⟩
  · obtain rfl : a = b₀ := by omega
    obtain rfl : c = c₀ := by omega
    refine Or.inr (Or.inl fun j hj => ?_)
    obtain ⟨q, hq, h⟩ := iz j hj
    exact mem_image.2 ⟨q, hq, by rw [h]; ring⟩
  · obtain rfl : a = b₀ := by omega
    obtain rfl : c = t₀ := by omega
    refine Or.inr (Or.inr (Or.inr fun j hj => ?_))
    obtain ⟨q, hq, h⟩ := iz (-j) (by rwa [abs_neg])
    exact mem_image.2 ⟨q, hq, by linarith⟩

/-- **Угол с потерями** (раздел 1 текста; теоремы 1, 2 и 3 вместе). n = 4k+1 ≥ 2349, нарушитель, любой из четырёх углов,
любое m не больше расстояний между крайними свободными столбцами и между крайними свободными строками. Среди отступов
0..m больше N свободных столбцов и больше N свободных строк, p занятых диагоналей поперёк угла с отступами 0..2m-1. Тогда
неверно, что сразу N ≥ 24 + 9p и N ≥ 134 + 2p. Иначе говоря, p > min((N-24)/9, (N-134)/2).
English: for n = 4k+1 ≥ 2349 and 2k+1 queens dominating the board without the parity condition, take any corner and any m.
If more than N empty columns and more than N empty rows lie within distance m of the corner, then p, the number of occupied
diagonals crossing the corner with offsets below 2m, satisfies p > min((N-24)/9, (N-134)/2). No unproved hypotheses. -/
theorem net_ugla_s_poteryami (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (σ τ a c m : ℤ) (N : ℕ)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (ha : a ∈ svobStolbtsy k C) (ha' : ∀ x ∈ svobStolbtsy k C, 0 ≤ σ * (x - a))
    (hc : c ∈ svobStroki k C) (hc' : ∀ y ∈ svobStroki k C, 0 ≤ τ * (y - c))
    (hW : ∃ x ∈ svobStolbtsy k C, m ≤ σ * (x - a)) (hH : ∃ y ∈ svobStroki k C, m ≤ τ * (y - c))
    (cS : N + 1 ≤ ((svobStolbtsy k C).filter fun x => σ * (x - a) ≤ m).card)
    (cT : N + 1 ≤ ((svobStroki k C).filter fun y => τ * (y - c) ≤ m).card)
    (hp : 24 + 9 * summ (poperyok k C σ τ a c) 0 (2 * m) ≤ N) (hp' : 134 + 2 * summ (poperyok k C σ τ a c) 0 (2 * m) ≤ N) :
    False := by
  obtain ⟨l, _, _, _, _, _, h⟩ := ugol_sploshnoj k C hk hC σ τ a c m N hσ hτ ha ha' hc hc' hW hH cS cT hp (by omega)
  exact net_sploshnogo_ugla k C hk hC σ τ a c hσ hτ ha ha' hc hc' fun j hj => h j (by omega)

/-- **То же без вспомогательных обозначений, левый нижний угол.** `a`, `b` крайние свободные столбцы, `c`, `t` крайние
свободные строки, p занятых сумм от a+c до a+c+2m-1, на [a, a+m] и на [c, c+m] больше N свободных столбцов и строк. Тогда
неверно, что N ≥ 24 + 9p и N ≥ 134 + 2p. -/
theorem net_ugla_lev_niz (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : C.card = 2 * k + 1)
    (hN : Nakryvaet (4 * k + 1) C) (hO : ¬ SUsloviemO (4 * k + 1) C) (a b c t m p : ℤ) (N : ℕ)
    (hA : Kraya (svobStolbtsy k C) a b) (hB : Kraya (svobStroki k C) c t) (hW : m ≤ b - a) (hH : m ≤ t - c)
    (cS : N + 1 ≤ ((svobStolbtsy k C).filter fun x => x ≤ a + m).card)
    (cT : N + 1 ≤ ((svobStroki k C).filter fun y => y ≤ c + m).card)
    (hp : (((zanSummy k C).filter fun u => a + c ≤ u ∧ u < a + c + 2 * m).card : ℤ) = p) (h1 : 24 + 9 * p ≤ N)
    (h2 : 134 + 2 * p ≤ N) : False := by
  have hp' : summ (poperyok k C 1 1 a c) 0 (2 * m) ≤ p := by
    rw [← hp]
    refine Int.ofNat_le.2 (card_le_card_of_injOn (fun u => u + (a + c)) (fun u hu => ?_) fun _ _ _ _ h => add_left_injective _ h)
    obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hu)
    obtain ⟨q, hq, rfl⟩ := mem_image.1 h3
    exact mem_coe.2 (mem_filter.2 ⟨mem_image.2 ⟨q, hq, by ring⟩, by dsimp only; omega⟩)
  exact net_ugla_s_poteryami k C hk ⟨hC, hN, hO⟩ 1 1 a c m N (Or.inl rfl) (Or.inl rfl) hA.levyj
    (fun x hx => by have := hA.mezhdu x hx; omega) hB.levyj (fun y hy => by have := hB.mezhdu y hy; omega)
    ⟨b, hA.pravyj, by omega⟩ ⟨t, hB.pravyj, by omega⟩
    (cS.trans (card_le_card fun x hx => by have := mem_filter.1 hx; exact mem_filter.2 ⟨this.1, by omega⟩))
    (cT.trans (card_le_card fun x hx => by have := mem_filter.1 hx; exact mem_filter.2 ⟨this.1, by omega⟩))
    (by omega) (by omega)

end Granica.Porog
