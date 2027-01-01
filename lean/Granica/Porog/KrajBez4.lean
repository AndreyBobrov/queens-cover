import Granica.Porog.KrajBez3

/-!
# Тридцать пять линий через d, остальные любые (`dokazatelstva/kraj-bez-progressij.md`, раздел 6, теорема 7г)

k ≥ 587, нарушитель, любой край. При d = 2, 3, 4 линии с номерами 0, d, 2d, ..., 34d не бывают все свободны, какими бы ни
были остальные линии (`net_cherez_d`).

У крайней строки 2d хвостов, по одному на класс столбцов по модулю 2d. Всего в них почти k мест, а в каждом классе по
модулю q, делящему 2d, не больше k/q + const (`vsego_hvostov`, `emkost`). Хвосты связаны (`pravilo2`): если хвост κ короткий,
то для любых σ+τ = κ короток один из хвостов σ, σ-τ, τ. Отсюда все хвосты длинные (`derevo2`, `derevo3`, `derevo4`: вместо
перебора из текста короткие деревья, при d = 2 правило не нужно совсем, при d = 3 до пяти листьев, при d = 4 до одиннадцати).
Значит, у края заняты все разности подряд, а это запрещает `polovina_ugla`.
-/

namespace Granica.Porog

open Finset

/-- Нарушитель, у которого строки c, c+d, ..., c+34d свободны. -/
structure Resh (k : ℕ) (E F U V : Finset ℤ) (a b c t d : ℤ) : Prop where
  nar : Nar k E F U V a b c t
  hk : 587 ≤ k
  hd : 2 ≤ d
  lin : ∀ j : ℤ, 0 ≤ j → j ≤ 34 → c + j * d ∈ F

/-- Длина хвоста σ крайней строки. -/
def hv (V : Finset ℤ) (a b c d σ : ℤ) : ℤ := (hvK V a b c d (a + σ)).card

/-- Что следует из (1) для крайней строки: потери строки `c` и дыры столбца `a` вместе не больше 8. -/
private lemma osnovnoe {k : ℕ} {E F U V : Finset ℤ} {a b c t d : ℤ} (R : Resh k E F U V a b c t d) :
    a < b ∧ c < t ∧ 2 * (k : ℤ) ≤ b - a + 1 ∧ b - a ≤ 4 * k ∧ t - c ≤ 4 * k ∧ c + 34 * d ≤ t ∧
      ∀ D : Finset ℤ, DyryStolbtsa F U V a c t D → potStr E U V a b c + D.card ≤ 8 := by
  have hk := R.hk
  have L := R.nar.nab.lin
  have kE := R.nar.nab.kE
  have kF := R.nar.nab.kF
  have hz := (zapas_linii L (by omega)).2
  have w1 := card_le_card fun x hx => mem_Icc.2 (kE.mezhdu x hx)
  have r1 := L.razA
  rw [Int.card_Icc] at w1
  have h1 := L.doskaA _ kE.levyj
  have h2 := L.doskaA _ kE.pravyj
  have h3 := L.doskaB _ kF.levyj
  have h4 := L.doskaB _ kF.pravyj
  have h5 := (kF.mezhdu _ (R.lin 34 (by norm_num) le_rfl)).2
  have h6 := R.hd
  refine ⟨by omega, by omega, by omega, by omega, by omega, h5, fun D hD => ?_⟩
  have h := poteri_stroki L.nakryto kE kF (by omega) kF.levyj (by omega) hD
    (fun y hy => absurd hy (notMem_empty y) : DyryStolbtsa F U V b c t ∅)
  have i0 : F.filter (· < c) = ∅ := filter_eq_empty_iff.2 fun y hy => by have := kF.mezhdu y hy; omega
  have mi : 0 ≤ mimo U V a b c t := by unfold mimo; positivity
  rw [i0, card_empty] at h
  push_cast at h
  omega

/-! ## Правила 1 и 2 -/

/-- **Правило 1.** Если 1 ≤ p ≤ 9 и в хвосте σ не меньше p+17 мест, то занята разность с отступом 2dp - σ. Иначе девять
клеток с этой разностью дали бы девять потерь строки `c`. -/
theorem pravilo1 {k : ℕ} {E F U V : Finset ℤ} {a b c t d σ p : ℤ} (R : Resh k E F U V a b c t d) (h0 : 0 ≤ σ) (h1 : σ < 2 * d)
    (p1 : 1 ≤ p) (p9 : p ≤ 9) (hn : p + 17 ≤ hv V a b c d σ) : c - a + 2 * d * p - σ ∈ V := by
  by_contra hV
  obtain ⟨_, _, _, _, _, _, pot⟩ := osnovnoe R
  have hd := R.hd
  have hN := R.nar.nab.lin.nakryto
  have hc := R.nar.nab.kF.levyj
  have hd2 : (0 : ℤ) < 2 * d := by omega
  have inj : Function.Injective fun j : ℤ => a + σ + 2 * d * j := fun i j h => mul_left_cancel₀ hd2.ne' (add_left_cancel h)
  have zn : ∀ j, 0 ≤ j → j < p + 17 → (a ≤ a + σ + 2 * d * j ∧ a + σ + 2 * d * j ≤ b) ∧ c - (a + σ + 2 * d * j) ∈ V := fun j j0 j1 => by
    have h := hv_zan (V := V) (a := a) (b := b) (f := c) (d := d) (σ := σ) (j := j) (by omega) h0 h1 j0 (by unfold hv at hn; omega)
    have := mul_nonneg hd2.le j0
    exact ⟨⟨by omega, h.1⟩, h.2⟩
  have s := card_filter_add_card_filter_not (s := Icc (0 : ℤ) 8) fun j => a + σ + 2 * d * j ∉ E
  have e := dve_edinitsy hN (S := Icc a b) (X := ((Icc (0 : ℤ) 8).filter fun j => a + σ + 2 * d * j ∉ E).image fun j => a + σ + 2 * d * j)
    (Y := ((Icc (0 : ℤ) 8).filter fun j => ¬ a + σ + 2 * d * j ∉ E).image fun j => a + σ + 2 * d * (2 * j + p)) hc
    (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      have hj := mem_Icc.1 (mem_filter.1 hj).1
      exact mem_Icc.2 (zn j hj.1 (by omega)).1) (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      have hj := mem_Icc.1 (mem_filter.1 hj).1
      exact mem_Icc.2 (zn (2 * j + p) (by omega) (by omega)).1) (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      have j1 := mem_Icc.1 j1
      exact ⟨j2, (zn j j1.1 (by omega)).2⟩) fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      have j1 := mem_Icc.1 j1
      refine ⟨?_, (zn (2 * j + p) (by omega) (by omega)).2⟩
      rcases hN _ (not_not.1 j2) _ (R.lin (2 * (j + p)) (by omega) (by omega)) with h | h
      · rwa [show a + σ + 2 * d * (2 * j + p) + c = a + σ + 2 * d * j + (c + 2 * (j + p) * d) by ring]
      · exact absurd (by rwa [show c + 2 * (j + p) * d - (a + σ + 2 * d * j) = c - a + 2 * d * p - σ by ring] at h) hV
  rw [card_image_of_injective _ inj, card_image_of_injective _ fun i j h => by have := inj h; omega] at e
  have h9 : ((Icc (0 : ℤ) 8).card : ℤ) = 9 := by rw [Int.card_Icc]; rfl
  have h8 := pot ∅ fun y hy => absurd hy (notMem_empty y)
  rw [card_empty] at h8
  have : potStr E U V a b c = ∑ x ∈ Icc a b, otkl E U V c x := rfl
  omega

/-- Связь хвостов в числах: σ+τ = κ и ρ = σ-τ по модулю 2d. -/
def Pravilo (d : ℤ) (n : ℤ → ℤ) : Prop := ∀ κ σ τ ρ w₁ w₂ : ℤ, (0 ≤ κ ∧ κ < 2 * d) → (0 ≤ σ ∧ σ < 2 * d) → (0 ≤ τ ∧ τ < 2 * d) →
  ((0 ≤ ρ ∧ ρ < 2 * d) ∧ (w₁ = 0 ∨ w₁ = 1) ∧ (w₂ = 0 ∨ w₂ = 1) ∧ σ + τ = κ + 2 * d * w₁ ∧ ρ = σ - τ + 2 * d * w₂) → n κ ≤ 120 →
  n σ ≤ 9 + n κ ∨ n ρ ≤ 18 + n κ ∨ (n τ ≤ 25 ∧ ¬ (τ = 0 ∨ τ = d))

/-- **Правило 2.** Если хвост κ короткий, то короток один из хвостов σ, σ-τ, τ, где σ+τ = κ (последний не считается, если
τ равно 0 или d). Иначе девять клеток на первой незанятой разности класса κ дали бы девять потерь. -/
theorem pravilo2 {k : ℕ} {E F U V : Finset ℤ} {a b c t d : ℤ} (R : Resh k E F U V a b c t d) (hd4 : d ≤ 4) :
    Pravilo d (hv V a b c d) := by
  intro κ σ τ ρ w₁ w₂ hκ hσ hτ ⟨hρ, hw1, hw2, e1, e2⟩ hx
  by_contra hc
  push Not at hc
  obtain ⟨n1, n2, n3⟩ := hc
  obtain ⟨_, _, wb, _, _, ht, pot⟩ := osnovnoe R
  have hk := R.hk
  have hd := R.hd
  have hN := R.nar.nab.lin.nakryto
  have hcF := R.nar.nab.kF.levyj
  have hd2 : (0 : ℤ) < 2 * d := by omega
  obtain ⟨x, hx'⟩ : ∃ x, x = hv V a b c d κ := ⟨_, rfl⟩
  rw [← hx'] at hx n1 n2
  have x0 : 0 ≤ x := by rw [hx']; exact Int.natCast_nonneg _
  -- разность сразу за хвостом κ не занята
  have hV : c - (a + κ + 2 * d * x) ∉ V := by
    have h := hv_konec (V := V) (a := a) (b := b) (f := c) (d := d) (σ := κ) (by omega) hκ.1 hκ.2
    have e : ((hvK V a b c d (a + κ)).card : ℤ) = x := hx'.symm
    rw [e] at h
    refine h ?_
    have : 2 * d * x ≤ 8 * 120 := mul_le_mul (by omega) hx x0 (by norm_num)
    omega
  have zn : ∀ s, (0 ≤ s ∧ s < 2 * d) → ∀ j, 0 ≤ j → j < hv V a b c d s →
      (a ≤ a + s + 2 * d * j ∧ a + s + 2 * d * j ≤ b) ∧ c - (a + s + 2 * d * j) ∈ V := fun s hs j j0 j1 => by
    have h := hv_zan (V := V) (a := a) (b := b) (f := c) (d := d) (σ := s) (j := j) (by omega) hs.1 hs.2 j0 j1
    have := mul_nonneg hd2.le j0
    exact ⟨⟨by omega, h.1⟩, h.2⟩
  -- строка с отступом 2dp-τ свободна или стоит потери столбца a
  have str : ∀ p, 1 ≤ p → p ≤ 9 → c + 2 * d * p - τ ∉ F → c - a + 2 * d * p - τ ∈ V := fun p p1 p9 hF => by
    by_cases h : τ = 0 ∨ τ = d
    · refine absurd ?_ hF
      rcases h with h | h
      · rw [h, show c + 2 * d * p - 0 = c + 2 * p * d by ring]; exact R.lin _ (by omega) (by omega)
      · rw [h, show c + 2 * d * p - d = c + (2 * p - 1) * d by ring]; exact R.lin _ (by omega) (by omega)
    · refine pravilo1 R hτ.1 hτ.2 p1 p9 ?_
      have : ¬ hv V a b c d τ ≤ 25 := fun h' => h (n3 h')
      omega
  set X := (Icc (1 : ℤ) 9).filter fun p => a + σ + 2 * d * (p + x - w₁) ∉ E with hXd
  set Y := ((Icc (1 : ℤ) 9).filter fun p => ¬ a + σ + 2 * d * (p + x - w₁) ∉ E).filter fun p => c + 2 * d * p - τ ∈ F with hYd
  set Z := ((Icc (1 : ℤ) 9).filter fun p => ¬ a + σ + 2 * d * (p + x - w₁) ∉ E).filter fun p => ¬ c + 2 * d * p - τ ∈ F with hZd
  have s1 := card_filter_add_card_filter_not (s := Icc (1 : ℤ) 9) fun p => a + σ + 2 * d * (p + x - w₁) ∉ E
  have s2 := card_filter_add_card_filter_not (s := (Icc (1 : ℤ) 9).filter fun p => ¬ a + σ + 2 * d * (p + x - w₁) ∉ E)
    fun p => c + 2 * d * p - τ ∈ F
  rw [← hXd] at s1
  rw [← hYd, ← hZd] at s2
  have mul1 : ∀ p, 1 ≤ p → p ≤ 9 → 2 * d ≤ 2 * d * p ∧ 2 * d * p ≤ 18 * d := fun p p1 p9 => by
    constructor <;> nlinarith
  have hDa : DyryStolbtsa F U V a c t (Z.image fun p => c + 2 * d * p - τ) := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    obtain ⟨p1, p2⟩ := mem_filter.1 hp
    have p1 := mem_Icc.1 (mem_filter.1 p1).1
    have := mul1 p p1.1 p1.2
    exact ⟨by omega, by omega, p2, Or.inr (by
      rw [show c + 2 * d * p - τ - a = c - a + 2 * d * p - τ by ring]; exact str p p1.1 p1.2 p2)⟩
  have e := dve_edinitsy hN (S := Icc a b) (X := X.image fun p => a + σ + 2 * d * (p + x - w₁))
    (Y := Y.image fun p => a + ρ + 2 * d * (2 * p + x - w₁ - w₂)) hcF
    (fun z hz => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
      have hp := mem_Icc.1 (mem_filter.1 hp).1
      exact mem_Icc.2 (zn σ hσ _ (by omega) (by omega)).1) (fun z hz => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
      have hp := mem_Icc.1 (mem_filter.1 (mem_filter.1 hp).1).1
      exact mem_Icc.2 (zn ρ hρ _ (by omega) (by omega)).1) (fun z hz => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
      obtain ⟨p1, p2⟩ := mem_filter.1 hp
      have p1 := mem_Icc.1 p1
      exact ⟨p2, (zn σ hσ _ (by omega) (by omega)).2⟩) fun z hz => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
      obtain ⟨p1, p2⟩ := mem_filter.1 hp
      obtain ⟨p3, p4⟩ := mem_filter.1 p1
      have p3 := mem_Icc.1 p3
      refine ⟨?_, (zn ρ hρ _ (by omega) (by omega)).2⟩
      rcases hN _ (not_not.1 p4) _ p2 with h | h
      · rwa [show a + ρ + 2 * d * (2 * p + x - w₁ - w₂) + c = a + σ + 2 * d * (p + x - w₁) + (c + 2 * d * p - τ) by rw [e2]; ring]
      · refine absurd ?_ hV
        rwa [show c + 2 * d * p - τ - (a + σ + 2 * d * (p + x - w₁)) = c - (a + κ + 2 * d * x) by linear_combination (-1 : ℤ) * e1] at h
  have i1 : Function.Injective fun p : ℤ => a + σ + 2 * d * (p + x - w₁) := fun p q h => by
    have := mul_left_cancel₀ hd2.ne' (add_left_cancel h); omega
  have i2 : Function.Injective fun p : ℤ => a + ρ + 2 * d * (2 * p + x - w₁ - w₂) := fun p q h => by
    have := mul_left_cancel₀ hd2.ne' (add_left_cancel h); omega
  have i3 : Function.Injective fun p : ℤ => c + 2 * d * p - τ := fun p q h =>
    mul_left_cancel₀ hd2.ne' (add_left_cancel (sub_left_injective h))
  rw [card_image_of_injective _ i1, card_image_of_injective _ i2] at e
  have h8 := pot _ hDa
  rw [card_image_of_injective _ i3] at h8
  have h9 : ((Icc (1 : ℤ) 9).card : ℤ) = 9 := by rw [Int.card_Icc]; rfl
  have : potStr E U V a b c = ∑ x ∈ Icc a b, otkl E U V c x := rfl
  omega

/-! ## Сколько мест во всех хвостах и в одном классе -/

/-- Хвосты разных классов не пересекаются; вместе они лежат в любом множестве, содержащем каждый. -/
lemma summa_hv {V : Finset ℤ} {a b c d : ℤ} {S W : Finset ℤ} (hS : S ⊆ Ico 0 (2 * d))
    (hW : ∀ σ ∈ S, hvK V a b c d (a + σ) ⊆ W) : ∑ σ ∈ S, hv V a b c d σ ≤ W.card := by
  have h : (S.biUnion fun σ => hvK V a b c d (a + σ)).card = ∑ σ ∈ S, (hvK V a b c d (a + σ)).card :=
    card_biUnion fun σ hσ τ hτ hne => disjoint_left.2 fun x h1 h2 => hne (by
      have e := dvd_sub (mem_filter.1 h2).2 (mem_filter.1 h1).2
      rw [show x - (a + τ) - (x - (a + σ)) = σ - τ by ring] at e
      have := mem_Ico.1 (hS hσ)
      have := mem_Ico.1 (hS hτ)
      have := Int.eq_zero_of_abs_lt_dvd e (by rw [abs_lt]; omega)
      omega)
  have h1 := card_le_card (biUnion_subset.2 hW)
  rw [h] at h1
  unfold hv
  exact_mod_cast h1

/-- Все хвосты вместе: не меньше k - 20,5 - 3d мест. -/
theorem vsego_hvostov {k : ℕ} {E F U V : Finset ℤ} {a b c t d : ℤ} (R : Resh k E F U V a b c t d) {m : ℕ}
    (hm : (F.filter (· < c + d)).card ≤ m) (hm8 : m ≤ 8) :
    2 * (k : ℤ) - 41 - 4 * m - 2 * d ≤ 2 * ∑ σ ∈ Ico 0 (2 * d), hv V a b c d σ := by
  obtain ⟨hab, _, _, _, _, ht, _⟩ := osnovnoe R
  have hk := R.hk
  have hd := R.hd
  have N := R.nar.nab
  have hN := N.lin.nakryto
  have hz := (zapas_linii N.lin (by omega)).2
  have hc := N.kF.levyj
  have hcd : c + d ∈ F := by simpa using R.lin 1 (by norm_num) (by norm_num)
  have i0 : F.filter (· < c) = ∅ := filter_eq_empty_iff.2 fun y hy => by have := N.kF.mezhdu y hy; omega
  have po := poteri_dvuh_strok hN N.kE N.kF hab (by omega) hc hcd (by omega)
    (fun y hy => absurd hy (notMem_empty y) : DyryStolbtsa F U V a (c + d) t ∅)
    (fun y hy => absurd hy (notMem_empty y) : DyryStolbtsa F U V b (c + d) t ∅)
  have mi : 0 ≤ mimo U V a b c t := by unfold mimo; positivity
  rw [i0, card_empty] at po
  push_cast at po
  have k1 := kuski_h (a := a) (b := b) (μ := 0) (ℓ := 16 + 2 * m) (M := 34) (h := 0) hN (by omega) hc hcd (R.lin 2 (by norm_num) (by norm_num))
    (by rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro j hj hj'
        have := mem_Icc.1 hj
        exact hj' (R.lin j (by omega) this.2)) le_rfl (by omega) (by push_cast; omega)
  have m0 := (mest_ne_menshe hN N.kE N.kF hc N.lin.razA N.lin.razB N.lin.razS N.lin.razD).1
  rw [i0, card_empty] at m0
  -- каждое место хвоста лежит в хвосте своего класса
  have m1 : ((mestaRaz V a b c \ vnutr V a b c d).card : ℤ) ≤ ∑ σ ∈ Ico 0 (2 * d), hv V a b c d σ := by
    have h : (mestaRaz V a b c \ vnutr V a b c d) ⊆ (Ico 0 (2 * d)).biUnion fun σ => hvK V a b c d (a + σ) := fun x hx => by
      refine mem_biUnion.2 ⟨(x - a) % (2 * d), mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
        mem_filter.2 ⟨hx, ?_⟩⟩
      have := Int.mul_ediv_add_emod (x - a) (2 * d)
      exact ⟨(x - a) / (2 * d), by linarith⟩
    unfold hv
    exact_mod_cast (card_le_card h).trans card_biUnion_le
  have m2 := card_sdiff_add_card_eq_card (show vnutr V a b c d ⊆ mestaRaz V a b c from filter_subset _ _)
  push_cast at k1 m0
  omega

/-- **Ёмкость.** Хвосты из одного класса по модулю q, делящему 2d, вместе не длиннее (2k + C)/2q + 8. -/
theorem emkost {k : ℕ} {E F U V : Finset ℤ} {a b c t d q : ℤ} (R : Resh k E F U V a b c t d) (hq : 2 ≤ q) (hq8 : q ≤ 8)
    (hqd : q ∣ 2 * d) (u : ℤ) {S : Finset ℤ} (hS : S ⊆ Ico 0 (2 * d)) (hu : ∀ σ ∈ S, q ∣ σ - u) :
    2 * q * ∑ σ ∈ S, hv V a b c d σ ≤
      2 * k + (if q % 2 = 0 then 13 * (q * q) + 14 * q else 18 * (q * q) + 19 * q) - 28 + 16 * q := by
  obtain ⟨_, _, _, _, _, _, pot⟩ := osnovnoe R
  have hk := R.hk
  have N := R.nar.nab
  have i0 : F.filter (· < c) = ∅ := filter_eq_empty_iff.2 fun y hy => by have := N.kF.mezhdu y hy; omega
  have h1 := summa_hv (V := V) (a := a) (b := b) (c := c) (W := mestaK V a b c q (a + u)) hS fun σ hσ x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨(mem_sdiff.1 h1).1, ?_⟩
    have := dvd_add (hqd.trans h2) (hu σ hσ)
    rwa [show x - (a + σ) + (σ - u) = x - (a + u) by ring] at this
  have h2 := lemma_K_polovina N N.kF.levyj hq (R.nar.nep q hq (by nlinarith)) (a := a) (b := b) (a + u)
  have h3 := potK_le N.lin.nakryto N.kF.levyj a b q (a + u)
  have h4 := pot ∅ fun y hy => absurd hy (notMem_empty y)
  rw [card_empty] at h4
  rw [i0, card_empty] at h2
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * q by omega)
  have h6 := mul_le_mul_of_nonneg_left (show potK E U V a b c q (a + u) ≤ 8 by push_cast at h4; omega) (show 0 ≤ 2 * q by omega)
  push_cast at h2
  linarith

/-! ## Деревья: короткого хвоста нет -/

/-- d = 2: хвосты не короче 32. -/
private theorem derevo2 {k : ℤ} {n : ℤ → ℤ} (hk : 587 ≤ k)
    (vs : 2 * k - 53 ≤ 2 * (n 0 + n 1 + n 2 + n 3))
    (c2_0 : 4 * (n 0 + n 2) ≤ 2 * k + 84) (c2_1 : 4 * (n 1 + n 3) ≤ 2 * k + 84) (c4_0 : 8 * (n 0) ≤ 2 * k + 300)
    (c4_1 : 8 * (n 1) ≤ 2 * k + 300) (c4_2 : 8 * (n 2) ≤ 2 * k + 300) (c4_3 : 8 * (n 3) ≤ 2 * k + 300)
    (_ : Pravilo 2 n) (κ : ℤ) (h0 : 0 ≤ κ) (h1 : κ < 4) : 32 ≤ n κ := by
  by_contra hc
  have h : n κ ≤ 31 := by omega
  clear hc
  interval_cases κ
  · linarith only [hk, vs, c2_1, c4_2, h]
  · linarith only [hk, vs, c2_0, c4_3, h]
  · linarith only [hk, vs, c4_0, c2_1, h]
  · linarith only [hk, vs, c2_0, c4_1, h]

/-- d = 3: хвосты не короче 21. -/
private theorem derevo3 {k : ℤ} {n : ℤ → ℤ} (hk : 587 ≤ k)
    (vs : 2 * k - 59 ≤ 2 * (n 0 + n 1 + n 2 + n 3 + n 4 + n 5))
    (c2_0 : 4 * (n 0 + n 2 + n 4) ≤ 2 * k + 84) (c2_1 : 4 * (n 1 + n 3 + n 5) ≤ 2 * k + 84)
    (c3_0 : 6 * (n 0 + n 3) ≤ 2 * k + 239) (c3_1 : 6 * (n 1 + n 4) ≤ 2 * k + 239)
    (c3_2 : 6 * (n 2 + n 5) ≤ 2 * k + 239) (c6_0 : 12 * (n 0) ≤ 2 * k + 620) (c6_1 : 12 * (n 1) ≤ 2 * k + 620)
    (c6_2 : 12 * (n 2) ≤ 2 * k + 620) (c6_3 : 12 * (n 3) ≤ 2 * k + 620) (c6_4 : 12 * (n 4) ≤ 2 * k + 620)
    (c6_5 : 12 * (n 5) ≤ 2 * k + 620)
    (R : Pravilo 3 n) (κ : ℤ) (h0 : 0 ≤ κ) (h1 : κ < 6) : 21 ≤ n κ := by
  by_contra hc
  have h : n κ ≤ 20 := by omega
  clear hc
  interval_cases κ
  · rcases R 0 2 4 4 1 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e1 | e1 | ⟨e1, -⟩
    · linarith only [hk, vs, c2_1, c6_4, h, e1]
    · linarith only [hk, vs, c2_1, c6_2, h, e1]
    · linarith only [hk, vs, c2_1, c6_2, h, e1]
  · rcases R 1 3 4 5 1 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e2 | e2 | ⟨e2, -⟩
    · linarith only [hk, vs, c2_0, c6_5, h, e2]
    · linarith only [hk, vs, c2_0, c6_3, h, e2]
    · linarith only [hk, vs, c3_0, c3_2, h, e2]
  · rcases R 2 4 4 0 1 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e3 | e3 | ⟨e3, -⟩
    · linarith only [hk, vs, c6_0, c2_1, h, e3]
    · linarith only [hk, vs, c2_1, c6_4, h, e3]
    · linarith only [hk, vs, c6_0, c2_1, h, e3]
  · rcases R 3 1 2 5 0 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e4 | e4 | ⟨e4, -⟩
    · linarith only [hk, vs, c2_0, c6_5, h, e4]
    · linarith only [hk, vs, c2_0, c6_1, h, e4]
    · rcases R 2 1 1 0 0 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e4]) with e5 | e5 | ⟨e5, -⟩
      · linarith only [hk, vs, c2_0, c6_5, h, e4, e5]
      · linarith only [hk, vs, c3_1, c6_5, h, e4, e5]
      · linarith only [hk, vs, c2_0, c6_5, h, e4, e5]
  · rcases R 4 2 2 0 0 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e6 | e6 | ⟨e6, -⟩
    · linarith only [hk, vs, c6_0, c2_1, h, e6]
    · linarith only [hk, vs, c2_1, c6_2, h, e6]
    · linarith only [hk, vs, c6_0, c2_1, h, e6]
  · rcases R 5 3 2 1 0 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e7 | e7 | ⟨e7, -⟩
    · linarith only [hk, vs, c2_0, c6_1, h, e7]
    · linarith only [hk, vs, c2_0, c6_3, h, e7]
    · linarith only [hk, vs, c3_0, c3_1, h, e7]

/-- d = 4: хвосты не короче 16. -/
private theorem derevo4 {k : ℤ} {n : ℤ → ℤ} (hk : 587 ≤ k)
    (vs : 2 * k - 65 ≤ 2 * (n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6 + n 7))
    (c2_0 : 4 * (n 0 + n 2 + n 4 + n 6) ≤ 2 * k + 84) (c2_1 : 4 * (n 1 + n 3 + n 5 + n 7) ≤ 2 * k + 84)
    (c4_0 : 8 * (n 0 + n 4) ≤ 2 * k + 300) (c4_1 : 8 * (n 1 + n 5) ≤ 2 * k + 300)
    (c4_2 : 8 * (n 2 + n 6) ≤ 2 * k + 300) (c4_3 : 8 * (n 3 + n 7) ≤ 2 * k + 300) (c8_0 : 16 * (n 0) ≤ 2 * k + 1044)
    (c8_1 : 16 * (n 1) ≤ 2 * k + 1044) (c8_2 : 16 * (n 2) ≤ 2 * k + 1044) (c8_3 : 16 * (n 3) ≤ 2 * k + 1044)
    (c8_4 : 16 * (n 4) ≤ 2 * k + 1044) (c8_5 : 16 * (n 5) ≤ 2 * k + 1044) (c8_6 : 16 * (n 6) ≤ 2 * k + 1044)
    (c8_7 : 16 * (n 7) ≤ 2 * k + 1044)
    (R : Pravilo 4 n) (κ : ℤ) (h0 : 0 ≤ κ) (h1 : κ < 8) : 16 ≤ n κ := by
  by_contra hc
  have h : n κ ≤ 15 := by omega
  clear hc
  interval_cases κ
  · rcases R 0 2 6 4 1 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e1 | e1 | ⟨e1, -⟩
    · rcases R 2 4 6 6 1 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e1]) with e2 | e2 | ⟨e2, -⟩
      · linarith only [hk, vs, c2_1, c8_6, h, e1, e2]
      · linarith only [hk, vs, c2_1, c8_4, h, e1, e2]
      · linarith only [hk, vs, c2_1, c8_4, h, e1, e2]
    · linarith only [hk, vs, c2_1, c4_2, h, e1]
    · rcases R 6 4 2 2 0 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e1]) with e3 | e3 | ⟨e3, -⟩
      · linarith only [hk, vs, c2_1, c8_2, h, e1, e3]
      · linarith only [hk, vs, c2_1, c8_4, h, e1, e3]
      · linarith only [hk, vs, c2_1, c8_4, h, e1, e3]
  · rcases R 1 3 6 5 1 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e4 | e4 | ⟨e4, -⟩
    · rcases R 1 7 2 5 1 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e4]) with e5 | e5 | ⟨e5, -⟩
      · linarith only [hk, vs, c2_0, c8_5, h, e4, e5]
      · linarith only [hk, vs, c2_0, c8_7, h, e4, e5]
      · rcases R 3 5 6 7 1 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e4, e5]) with e6 | e6 | ⟨e6, -⟩
        · linarith only [hk, vs, c2_0, c8_7, h, e4, e5, e6]
        · linarith only [hk, vs, c2_0, c8_5, h, e4, e5, e6]
        · linarith only [hk, vs, c4_0, c2_1, h, e4, e5, e6]
    · linarith only [hk, vs, c2_0, c4_3, h, e4]
    · rcases R 1 7 2 5 1 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e4]) with e7 | e7 | ⟨e7, -⟩
      · rcases R 7 5 2 3 0 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e4, e7]) with e8 | e8 | ⟨e8, -⟩
        · linarith only [hk, vs, c2_0, c8_3, h, e4, e7, e8]
        · linarith only [hk, vs, c2_0, c8_5, h, e4, e7, e8]
        · linarith only [hk, vs, c4_0, c2_1, h, e4, e7, e8]
      · linarith only [hk, vs, c2_0, c4_3, h, e4, e7]
      · linarith only [hk, vs, c4_0, c2_1, h, e4, e7]
  · rcases R 2 4 6 6 1 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e9 | e9 | ⟨e9, -⟩
    · rcases R 4 6 6 0 1 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e9]) with e10 | e10 | ⟨e10, -⟩
      · linarith only [hk, vs, c8_0, c2_1, h, e9, e10]
      · linarith only [hk, vs, c2_1, c8_6, h, e9, e10]
      · linarith only [hk, vs, c8_0, c2_1, h, e9, e10]
    · linarith only [hk, vs, c4_0, c2_1, h, e9]
    · linarith only [hk, vs, c4_0, c2_1, h, e9]
  · rcases R 3 1 2 7 0 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e11 | e11 | ⟨e11, -⟩
    · rcases R 1 7 2 5 1 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e11]) with e12 | e12 | ⟨e12, -⟩
      · linarith only [hk, vs, c2_0, c8_5, h, e11, e12]
      · linarith only [hk, vs, c2_0, c8_7, h, e11, e12]
      · rcases R 3 5 6 7 1 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e11, e12]) with e13 | e13 | ⟨e13, -⟩
        · linarith only [hk, vs, c2_0, c8_7, h, e11, e12, e13]
        · linarith only [hk, vs, c2_0, c8_5, h, e11, e12, e13]
        · linarith only [hk, vs, c4_0, c2_1, h, e11, e12, e13]
    · linarith only [hk, vs, c2_0, c4_1, h, e11]
    · rcases R 3 5 6 7 1 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e11]) with e14 | e14 | ⟨e14, -⟩
      · rcases R 5 7 6 1 1 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e11, e14]) with e15 | e15 | ⟨e15, -⟩
        · linarith only [hk, vs, c2_0, c8_1, h, e11, e14, e15]
        · linarith only [hk, vs, c2_0, c8_7, h, e11, e14, e15]
        · linarith only [hk, vs, c4_0, c2_1, h, e11, e14, e15]
      · linarith only [hk, vs, c2_0, c4_1, h, e11, e14]
      · linarith only [hk, vs, c4_0, c2_1, h, e11, e14]
  · rcases R 4 2 2 0 0 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e16 | e16 | ⟨e16, -⟩
    · rcases R 4 6 6 0 1 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e16]) with e17 | e17 | ⟨e17, -⟩
      · linarith only [hk, vs, c8_0, c2_1, h, e16, e17]
      · linarith only [hk, vs, c2_1, c8_6, h, e16, e17]
      · linarith only [hk, vs, c8_0, c2_1, h, e16, e17]
    · linarith only [hk, vs, c2_1, c4_2, h, e16]
    · rcases R 4 6 6 0 1 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e16]) with e18 | e18 | ⟨e18, -⟩
      · linarith only [hk, vs, c8_0, c2_1, h, e16, e18]
      · linarith only [hk, vs, c2_1, c8_6, h, e16, e18]
      · linarith only [hk, vs, c8_0, c2_1, h, e16, e18]
  · rcases R 5 3 2 1 0 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e19 | e19 | ⟨e19, -⟩
    · rcases R 3 1 2 7 0 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e19]) with e20 | e20 | ⟨e20, -⟩
      · linarith only [hk, vs, c2_0, c8_7, h, e19, e20]
      · linarith only [hk, vs, c2_0, c8_1, h, e19, e20]
      · rcases R 5 6 7 7 1 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e19, e20]) with e21 | e21 | ⟨e21, -⟩
        · linarith only [hk, vs, c4_0, c2_1, h, e19, e20, e21]
        · linarith only [hk, vs, c2_0, c8_1, h, e19, e20, e21]
        · linarith only [hk, vs, c2_0, c8_1, h, e19, e20, e21]
    · linarith only [hk, vs, c2_0, c4_3, h, e19]
    · rcases R 5 7 6 1 1 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e19]) with e22 | e22 | ⟨e22, -⟩
      · rcases R 7 1 6 3 0 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e19, e22]) with e23 | e23 | ⟨e23, -⟩
        · linarith only [hk, vs, c2_0, c8_3, h, e19, e22, e23]
        · linarith only [hk, vs, c2_0, c8_1, h, e19, e22, e23]
        · linarith only [hk, vs, c4_0, c2_1, h, e19, e22, e23]
      · linarith only [hk, vs, c2_0, c4_3, h, e19, e22]
      · linarith only [hk, vs, c4_0, c2_1, h, e19, e22]
  · rcases R 6 4 2 2 0 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e24 | e24 | ⟨e24, -⟩
    · rcases R 4 2 2 0 0 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e24]) with e25 | e25 | ⟨e25, -⟩
      · linarith only [hk, vs, c8_0, c2_1, h, e24, e25]
      · linarith only [hk, vs, c2_1, c8_2, h, e24, e25]
      · linarith only [hk, vs, c8_0, c2_1, h, e24, e25]
    · linarith only [hk, vs, c4_0, c2_1, h, e24]
    · linarith only [hk, vs, c4_0, c2_1, h, e24]
  · rcases R 7 1 6 3 0 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h]) with e26 | e26 | ⟨e26, -⟩
    · rcases R 1 3 6 5 1 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e26]) with e27 | e27 | ⟨e27, -⟩
      · linarith only [hk, vs, c2_0, c8_5, h, e26, e27]
      · linarith only [hk, vs, c2_0, c8_3, h, e26, e27]
      · rcases R 7 2 5 5 0 1 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e26, e27]) with e28 | e28 | ⟨e28, -⟩
        · linarith only [hk, vs, c4_0, c2_1, h, e26, e27, e28]
        · linarith only [hk, vs, c2_0, c8_3, h, e26, e27, e28]
        · linarith only [hk, vs, c2_0, c8_3, h, e26, e27, e28]
    · linarith only [hk, vs, c2_0, c4_1, h, e26]
    · rcases R 7 5 2 3 0 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e26]) with e29 | e29 | ⟨e29, -⟩
      · rcases R 5 3 2 1 0 0 (by decide) (by decide) (by decide) (by decide) (by linarith only [h, e26, e29]) with e30 | e30 | ⟨e30, -⟩
        · linarith only [hk, vs, c2_0, c8_1, h, e26, e29, e30]
        · linarith only [hk, vs, c2_0, c8_3, h, e26, e29, e30]
        · linarith only [hk, vs, c4_0, c2_1, h, e26, e29, e30]
      · linarith only [hk, vs, c2_0, c4_1, h, e26, e29]
      · linarith only [hk, vs, c4_0, c2_1, h, e26, e29]

/-! ## Теорема 7г -/

/-- Длинные хвосты дают все разности подряд, а это невозможно. -/
private theorem dlinnye_net {k : ℕ} {E F U V : Finset ℤ} {a b c t d X : ℤ} (R : Resh k E F U V a b c t d)
    (hX : 126 ≤ 2 * d * X) (h : ∀ σ, 0 ≤ σ → σ < 2 * d → X ≤ hv V a b c d σ) : False := by
  have hd := R.hd
  refine polovina_ugla R.nar R.hk fun j hj hj0 => ?_
  have e := Int.mul_ediv_add_emod (-j) (2 * d)
  have e0 := Int.emod_nonneg (-j) (show 2 * d ≠ 0 by omega)
  have e1 := Int.emod_lt_of_pos (-j) (show 0 < 2 * d by omega)
  have q0 : 0 ≤ (-j) / (2 * d) := Int.ediv_nonneg (by omega) (by omega)
  have q1 : (-j) / (2 * d) < X := by
    rw [Int.ediv_lt_iff_lt_mul (by omega), mul_comm]; omega
  have := (hv_zan (V := V) (a := a) (b := b) (f := c) (d := d) (j := (-j) / (2 * d)) (by omega) e0 e1 q0
    (lt_of_lt_of_le q1 (h _ e0 e1))).2
  rwa [show c - (a + (-j) % (2 * d) + 2 * d * ((-j) / (2 * d))) = c - a + j by linarith] at this

/-- **7г.** При d = 2, 3, 4 строки c, c+d, ..., c+34d не бывают все свободны. -/
theorem resh_234 {k : ℕ} {E F U V : Finset ℤ} {a b c t d : ℤ} (R : Resh k E F U V a b c t d) (hd4 : d ≤ 4) : False := by
  have hk : (587 : ℤ) ≤ k := by exact_mod_cast R.hk
  have hd := R.hd
  have N := R.nar.nab
  have hm : (F.filter (· < c + d)).card ≤ d.toNat := by
    have h := card_le_card (show F.filter (· < c + d) ⊆ Ico c (c + d) from fun y hy => by
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      exact mem_Ico.2 ⟨(N.kF.mezhdu y y1).1, y2⟩)
    rw [Int.card_Ico] at h
    exact h.trans (by omega)
  have vs := vsego_hvostov R hm (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at vs
  have P := pravilo2 R hd4
  interval_cases d
  · have v : 2 * (k : ℤ) - 53 ≤ 2 * (hv V a b c 2 0 + hv V a b c 2 1 + hv V a b c 2 2 + hv V a b c 2 3) := by
      have h := vs
      rw [show Ico (0 : ℤ) (2 * 2) = {0, 1, 2, 3} from by decide] at h
      have e : ∑ σ ∈ ({0, 1, 2, 3} : Finset ℤ), hv V a b c 2 σ = hv V a b c 2 0 + hv V a b c 2 1 + hv V a b c 2 2 + hv V a b c 2 3 := by
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
      rw [e] at h; omega
    have c2_0 : 4 * (hv V a b c 2 0 + hv V a b c 2 2) ≤ 2 * k + 84 := by
      have h := emkost R (q := 2) (by norm_num) (by norm_num) (by norm_num) 0 (S := {0, 2}) (by decide) (by decide)
      have e : ∑ σ ∈ ({0, 2} : Finset ℤ), hv V a b c 2 σ = hv V a b c 2 0 + hv V a b c 2 2 := by
        rw [sum_insert (by decide), sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c2_1 : 4 * (hv V a b c 2 1 + hv V a b c 2 3) ≤ 2 * k + 84 := by
      have h := emkost R (q := 2) (by norm_num) (by norm_num) (by norm_num) 1 (S := {1, 3}) (by decide) (by decide)
      have e : ∑ σ ∈ ({1, 3} : Finset ℤ), hv V a b c 2 σ = hv V a b c 2 1 + hv V a b c 2 3 := by
        rw [sum_insert (by decide), sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c4_0 : 8 * (hv V a b c 2 0) ≤ 2 * k + 300 := by
      have h := emkost R (q := 4) (by norm_num) (by norm_num) (by norm_num) 0 (S := {0}) (by decide) (by decide)
      have e : ∑ σ ∈ ({0} : Finset ℤ), hv V a b c 2 σ = hv V a b c 2 0 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c4_1 : 8 * (hv V a b c 2 1) ≤ 2 * k + 300 := by
      have h := emkost R (q := 4) (by norm_num) (by norm_num) (by norm_num) 1 (S := {1}) (by decide) (by decide)
      have e : ∑ σ ∈ ({1} : Finset ℤ), hv V a b c 2 σ = hv V a b c 2 1 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c4_2 : 8 * (hv V a b c 2 2) ≤ 2 * k + 300 := by
      have h := emkost R (q := 4) (by norm_num) (by norm_num) (by norm_num) 2 (S := {2}) (by decide) (by decide)
      have e : ∑ σ ∈ ({2} : Finset ℤ), hv V a b c 2 σ = hv V a b c 2 2 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c4_3 : 8 * (hv V a b c 2 3) ≤ 2 * k + 300 := by
      have h := emkost R (q := 4) (by norm_num) (by norm_num) (by norm_num) 3 (S := {3}) (by decide) (by decide)
      have e : ∑ σ ∈ ({3} : Finset ℤ), hv V a b c 2 σ = hv V a b c 2 3 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    exact dlinnye_net R (X := 32) (by norm_num) fun σ h0 h1 => derevo2 hk v c2_0 c2_1 c4_0 c4_1 c4_2 c4_3 P σ h0 (by omega)
  · have v : 2 * (k : ℤ) - 59 ≤ 2 * (hv V a b c 3 0 + hv V a b c 3 1 + hv V a b c 3 2 + hv V a b c 3 3 + hv V a b c 3 4 + hv V a b c 3 5) := by
      have h := vs
      rw [show Ico (0 : ℤ) (2 * 3) = {0, 1, 2, 3, 4, 5} from by decide] at h
      have e : ∑ σ ∈ ({0, 1, 2, 3, 4, 5} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 0 + hv V a b c 3 1 + hv V a b c 3 2 + hv V a b c 3 3 + hv V a b c 3 4 + hv V a b c 3 5 := by
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
      rw [e] at h; omega
    have c2_0 : 4 * (hv V a b c 3 0 + hv V a b c 3 2 + hv V a b c 3 4) ≤ 2 * k + 84 := by
      have h := emkost R (q := 2) (by norm_num) (by norm_num) (by norm_num) 0 (S := {0, 2, 4}) (by decide) (by decide)
      have e : ∑ σ ∈ ({0, 2, 4} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 0 + hv V a b c 3 2 + hv V a b c 3 4 := by
        rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
      rw [e] at h; norm_num at h; linarith
    have c2_1 : 4 * (hv V a b c 3 1 + hv V a b c 3 3 + hv V a b c 3 5) ≤ 2 * k + 84 := by
      have h := emkost R (q := 2) (by norm_num) (by norm_num) (by norm_num) 1 (S := {1, 3, 5}) (by decide) (by decide)
      have e : ∑ σ ∈ ({1, 3, 5} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 1 + hv V a b c 3 3 + hv V a b c 3 5 := by
        rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
      rw [e] at h; norm_num at h; linarith
    have c3_0 : 6 * (hv V a b c 3 0 + hv V a b c 3 3) ≤ 2 * k + 239 := by
      have h := emkost R (q := 3) (by norm_num) (by norm_num) (by norm_num) 0 (S := {0, 3}) (by decide) (by decide)
      have e : ∑ σ ∈ ({0, 3} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 0 + hv V a b c 3 3 := by
        rw [sum_insert (by decide), sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c3_1 : 6 * (hv V a b c 3 1 + hv V a b c 3 4) ≤ 2 * k + 239 := by
      have h := emkost R (q := 3) (by norm_num) (by norm_num) (by norm_num) 1 (S := {1, 4}) (by decide) (by decide)
      have e : ∑ σ ∈ ({1, 4} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 1 + hv V a b c 3 4 := by
        rw [sum_insert (by decide), sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c3_2 : 6 * (hv V a b c 3 2 + hv V a b c 3 5) ≤ 2 * k + 239 := by
      have h := emkost R (q := 3) (by norm_num) (by norm_num) (by norm_num) 2 (S := {2, 5}) (by decide) (by decide)
      have e : ∑ σ ∈ ({2, 5} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 2 + hv V a b c 3 5 := by
        rw [sum_insert (by decide), sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c6_0 : 12 * (hv V a b c 3 0) ≤ 2 * k + 620 := by
      have h := emkost R (q := 6) (by norm_num) (by norm_num) (by norm_num) 0 (S := {0}) (by decide) (by decide)
      have e : ∑ σ ∈ ({0} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 0 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c6_1 : 12 * (hv V a b c 3 1) ≤ 2 * k + 620 := by
      have h := emkost R (q := 6) (by norm_num) (by norm_num) (by norm_num) 1 (S := {1}) (by decide) (by decide)
      have e : ∑ σ ∈ ({1} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 1 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c6_2 : 12 * (hv V a b c 3 2) ≤ 2 * k + 620 := by
      have h := emkost R (q := 6) (by norm_num) (by norm_num) (by norm_num) 2 (S := {2}) (by decide) (by decide)
      have e : ∑ σ ∈ ({2} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 2 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c6_3 : 12 * (hv V a b c 3 3) ≤ 2 * k + 620 := by
      have h := emkost R (q := 6) (by norm_num) (by norm_num) (by norm_num) 3 (S := {3}) (by decide) (by decide)
      have e : ∑ σ ∈ ({3} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 3 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c6_4 : 12 * (hv V a b c 3 4) ≤ 2 * k + 620 := by
      have h := emkost R (q := 6) (by norm_num) (by norm_num) (by norm_num) 4 (S := {4}) (by decide) (by decide)
      have e : ∑ σ ∈ ({4} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 4 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c6_5 : 12 * (hv V a b c 3 5) ≤ 2 * k + 620 := by
      have h := emkost R (q := 6) (by norm_num) (by norm_num) (by norm_num) 5 (S := {5}) (by decide) (by decide)
      have e : ∑ σ ∈ ({5} : Finset ℤ), hv V a b c 3 σ = hv V a b c 3 5 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    exact dlinnye_net R (X := 21) (by norm_num) fun σ h0 h1 => derevo3 hk v c2_0 c2_1 c3_0 c3_1 c3_2 c6_0 c6_1 c6_2 c6_3 c6_4 c6_5 P σ h0 (by omega)
  · have v : 2 * (k : ℤ) - 65 ≤ 2 * (hv V a b c 4 0 + hv V a b c 4 1 + hv V a b c 4 2 + hv V a b c 4 3 + hv V a b c 4 4 + hv V a b c 4 5 + hv V a b c 4 6 + hv V a b c 4 7) := by
      have h := vs
      rw [show Ico (0 : ℤ) (2 * 4) = {0, 1, 2, 3, 4, 5, 6, 7} from by decide] at h
      have e : ∑ σ ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 0 + hv V a b c 4 1 + hv V a b c 4 2 + hv V a b c 4 3 + hv V a b c 4 4 + hv V a b c 4 5 + hv V a b c 4 6 + hv V a b c 4 7 := by
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
      rw [e] at h; omega
    have c2_0 : 4 * (hv V a b c 4 0 + hv V a b c 4 2 + hv V a b c 4 4 + hv V a b c 4 6) ≤ 2 * k + 84 := by
      have h := emkost R (q := 2) (by norm_num) (by norm_num) (by norm_num) 0 (S := {0, 2, 4, 6}) (by decide) (by decide)
      have e : ∑ σ ∈ ({0, 2, 4, 6} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 0 + hv V a b c 4 2 + hv V a b c 4 4 + hv V a b c 4 6 := by
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
      rw [e] at h; norm_num at h; linarith
    have c2_1 : 4 * (hv V a b c 4 1 + hv V a b c 4 3 + hv V a b c 4 5 + hv V a b c 4 7) ≤ 2 * k + 84 := by
      have h := emkost R (q := 2) (by norm_num) (by norm_num) (by norm_num) 1 (S := {1, 3, 5, 7}) (by decide) (by decide)
      have e : ∑ σ ∈ ({1, 3, 5, 7} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 1 + hv V a b c 4 3 + hv V a b c 4 5 + hv V a b c 4 7 := by
        rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
      rw [e] at h; norm_num at h; linarith
    have c4_0 : 8 * (hv V a b c 4 0 + hv V a b c 4 4) ≤ 2 * k + 300 := by
      have h := emkost R (q := 4) (by norm_num) (by norm_num) (by norm_num) 0 (S := {0, 4}) (by decide) (by decide)
      have e : ∑ σ ∈ ({0, 4} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 0 + hv V a b c 4 4 := by
        rw [sum_insert (by decide), sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c4_1 : 8 * (hv V a b c 4 1 + hv V a b c 4 5) ≤ 2 * k + 300 := by
      have h := emkost R (q := 4) (by norm_num) (by norm_num) (by norm_num) 1 (S := {1, 5}) (by decide) (by decide)
      have e : ∑ σ ∈ ({1, 5} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 1 + hv V a b c 4 5 := by
        rw [sum_insert (by decide), sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c4_2 : 8 * (hv V a b c 4 2 + hv V a b c 4 6) ≤ 2 * k + 300 := by
      have h := emkost R (q := 4) (by norm_num) (by norm_num) (by norm_num) 2 (S := {2, 6}) (by decide) (by decide)
      have e : ∑ σ ∈ ({2, 6} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 2 + hv V a b c 4 6 := by
        rw [sum_insert (by decide), sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c4_3 : 8 * (hv V a b c 4 3 + hv V a b c 4 7) ≤ 2 * k + 300 := by
      have h := emkost R (q := 4) (by norm_num) (by norm_num) (by norm_num) 3 (S := {3, 7}) (by decide) (by decide)
      have e : ∑ σ ∈ ({3, 7} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 3 + hv V a b c 4 7 := by
        rw [sum_insert (by decide), sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c8_0 : 16 * (hv V a b c 4 0) ≤ 2 * k + 1044 := by
      have h := emkost R (q := 8) (by norm_num) (by norm_num) (by norm_num) 0 (S := {0}) (by decide) (by decide)
      have e : ∑ σ ∈ ({0} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 0 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c8_1 : 16 * (hv V a b c 4 1) ≤ 2 * k + 1044 := by
      have h := emkost R (q := 8) (by norm_num) (by norm_num) (by norm_num) 1 (S := {1}) (by decide) (by decide)
      have e : ∑ σ ∈ ({1} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 1 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c8_2 : 16 * (hv V a b c 4 2) ≤ 2 * k + 1044 := by
      have h := emkost R (q := 8) (by norm_num) (by norm_num) (by norm_num) 2 (S := {2}) (by decide) (by decide)
      have e : ∑ σ ∈ ({2} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 2 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c8_3 : 16 * (hv V a b c 4 3) ≤ 2 * k + 1044 := by
      have h := emkost R (q := 8) (by norm_num) (by norm_num) (by norm_num) 3 (S := {3}) (by decide) (by decide)
      have e : ∑ σ ∈ ({3} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 3 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c8_4 : 16 * (hv V a b c 4 4) ≤ 2 * k + 1044 := by
      have h := emkost R (q := 8) (by norm_num) (by norm_num) (by norm_num) 4 (S := {4}) (by decide) (by decide)
      have e : ∑ σ ∈ ({4} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 4 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c8_5 : 16 * (hv V a b c 4 5) ≤ 2 * k + 1044 := by
      have h := emkost R (q := 8) (by norm_num) (by norm_num) (by norm_num) 5 (S := {5}) (by decide) (by decide)
      have e : ∑ σ ∈ ({5} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 5 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c8_6 : 16 * (hv V a b c 4 6) ≤ 2 * k + 1044 := by
      have h := emkost R (q := 8) (by norm_num) (by norm_num) (by norm_num) 6 (S := {6}) (by decide) (by decide)
      have e : ∑ σ ∈ ({6} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 6 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    have c8_7 : 16 * (hv V a b c 4 7) ≤ 2 * k + 1044 := by
      have h := emkost R (q := 8) (by norm_num) (by norm_num) (by norm_num) 7 (S := {7}) (by decide) (by decide)
      have e : ∑ σ ∈ ({7} : Finset ℤ), hv V a b c 4 σ = hv V a b c 4 7 := by
        rw [sum_singleton]
      rw [e] at h; norm_num at h; linarith
    exact dlinnye_net R (X := 16) (by norm_num) fun σ h0 h1 => derevo4 hk v c2_0 c2_1 c4_0 c4_1 c4_2 c4_3 c8_0 c8_1 c8_2 c8_3 c8_4 c8_5 c8_6 c8_7 P σ h0 (by omega)

/-- **7г для доски.** n = 4k+1 ≥ 2349, нарушитель, любой край, d = 2, 3 или 4. Линии с номерами 0, d, 2d, ..., 34d (считая от
крайней свободной) не бывают все свободны, какими бы ни были остальные линии.
English: for n = 4k+1 ≥ 2349, if 2k+1 queens dominate the board without the parity condition, then at no edge are the 35 lines
0, d, 2d, ..., 34d (numbered from the outermost empty line) all empty, for d = 2, 3, 4, whatever the other lines are.
No unproved hypotheses. -/
theorem net_cherez_d (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (A : Finset ℤ)
    (hA : A = svobStroki k C ∨ A = svobStolbtsy k C) (σ a : ℤ) (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ A)
    (ha' : ∀ x ∈ A, 0 ≤ σ * (x - a)) (d : ℤ) (hd : 2 ≤ d) (hd4 : d ≤ 4)
    (h : ∀ j : ℤ, 0 ≤ j → j ≤ 34 → a + σ * (j * d) ∈ A) : False := by
  obtain ⟨E, F, U, V, a', b, c, t, N, h1, _⟩ := kraj_est hk hC hA hσ ha ha'
  exact resh_234 ⟨N, hk, hd, fun j h2 h3 => (h1 _).2 (h j h2 h3)⟩ hd4

end Granica.Porog
