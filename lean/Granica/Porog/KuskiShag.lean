import Granica.Porog.Osnova12

/-!
# Внутренние куски с шагом 2d (`dokazatelstva/reshetka.md`, пункт 2)

`x` место на строке `c`, накрытое разностью, `n` его номер в куске: места `x, x-2d, ..., x-2dn` накрыты разностями,
`w = x-2d(n+1)` нет, `a <= w`. Месту отвечает `j = n+2`: строка `c+(n+2)d`, столбец `x-nd`, разность `c-w`.
Место *хорошее*, если строка `c+(n+2)d` свободна. Хорошие места с `x <= b-d` вкладываются в потери строк `c` и `c+d`.
-/

namespace Granica.Porog

open Finset

/-- Места строки `c`: разность занята, столбец не из `E`. -/
private def mA (E V : Finset ℤ) (a b c : ℤ) : Finset ℤ := (Icc a b).filter fun p => c - p ∈ V ∧ p ∉ E

/-- Места строки `c`: заняты и сумма, и разность. -/
private def mC (U V : Finset ℤ) (a b c : ℤ) : Finset ℤ := (Icc a b).filter fun p => p + c ∈ U ∧ c - p ∈ V

/-- Места строки `c+d`: столбец не из `E`, разности на `p-d` и `p+d` заняты. -/
private def mB (E V : Finset ℤ) (a b c d : ℤ) : Finset ℤ :=
  (Icc a b).filter fun p => p ∉ E ∧ c - (p - d) ∈ V ∧ p + d ≤ b ∧ c - (p + d) ∈ V

/-- Места строки `c+d`: разность на `p-d` занята, на `p+d` кусок кончился, сумма занята. -/
private def mD (U V : Finset ℤ) (a b c d : ℤ) : Finset ℤ :=
  (Icc a b).filter fun p => c - (p - d) ∈ V ∧ p + d + c ∈ U ∧ ¬ (p + d ≤ b ∧ c - (p + d) ∈ V)

private theorem card_summa (a b : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    (((Icc a b).filter P).card : ℤ) = ∑ p ∈ Icc a b, if P p then 1 else 0 := by
  rw [card_filter]; push_cast; rfl

/-- Потери строки `c` вмещают единицы обоих родов. -/
private theorem vmest_c {E F U V : Finset ℤ} (hN : Nakryto E F U V) (a b : ℤ) {c : ℤ} (hc : c ∈ F) :
    ((mA E V a b c).card : ℤ) + (mC U V a b c).card ≤ potStr E U V a b c := by
  unfold mA mC potStr
  rw [card_summa, card_summa, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have h := fun hp => hN p hp c hc
  unfold otkl ind
  by_cases h1 : p + c ∈ U <;> by_cases h2 : c - p ∈ V <;> by_cases h3 : p ∈ E <;> simp_all

/-- Потери строки `c+d` вмещают свои единицы. -/
private theorem vmest_cd {E F U V : Finset ℤ} (hN : Nakryto E F U V) (a b : ℤ) {c d : ℤ} (hc : c + d ∈ F) :
    ((mB E V a b c d).card : ℤ) + (mD U V a b c d).card ≤ potStr E U V a b (c + d) := by
  unfold mB mD potStr
  rw [card_summa, card_summa, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have e1 : p + (c + d) = p + d + c := by ring
  have e2 : c + d - p = c - (p - d) := by ring
  have h : p ∈ E → p + d + c ∈ U ∨ c - (p - d) ∈ V := fun hp => by
    have := hN p hp (c + d) hc
    rwa [e1, e2] at this
  unfold otkl ind
  rw [e1, e2]
  by_cases h1 : p + d + c ∈ U <;> by_cases h2 : c - (p - d) ∈ V <;> by_cases h3 : p ∈ E <;>
    by_cases h4 : p + d ≤ b ∧ c - (p + d) ∈ V <;>
    first
    | exact absurd (h h3) (by tauto)
    | (simp only [h1, h2, h3, h4]; norm_num)

/-- `n` номер места `x` в своём куске, считая слева с нуля. -/
private structure NomK (V : Finset ℤ) (a c d x n : ℤ) : Prop where
  neotr : 0 ≤ n
  zan : ∀ i, 0 ≤ i → i ≤ n → c - (x - 2 * d * i) ∈ V
  svob : c - (x - 2 * d * (n + 1)) ∉ V
  lev : a ≤ x - 2 * d * (n + 1)

private theorem nomK_est {V : Finset ℤ} {a c d x w : ℤ} (hd : 1 ≤ d) (hx : c - x ∈ V) (h1 : a ≤ w) (h2 : w ≤ x)
    (h3 : (x - w) % (2 * d) = 0) (h4 : c - w ∉ V) : ∃ n, NomK V a c d x n := by
  classical
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h3
  have hq0 : 0 ≤ q := by
    by_contra hneg
    have : 2 * d * q < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
    omega
  have hw : x - 2 * d * ((q.toNat : ℕ) : ℤ) = w := by rw [Int.toNat_of_nonneg hq0]; omega
  have hex : ∃ m : ℕ, c - (x - 2 * d * (m : ℤ)) ∉ V := ⟨q.toNat, by rwa [hw]⟩
  have hm := Nat.find_spec hex
  have hmin := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
  have hle : Nat.find hex ≤ q.toNat := Nat.find_min' hex (by rwa [hw])
  generalize Nat.find hex = m at *
  have hm0 : m ≠ 0 := by rintro rfl; apply hm; simpa using hx
  have hmq : (m : ℤ) ≤ q := by omega
  refine ⟨(m : ℤ) - 1, by omega, fun i hi0 hi => ?_, ?_, ?_⟩
  · have := hmin i.toNat (by omega)
    rwa [not_not, Int.toNat_of_nonneg hi0] at this
  · rwa [sub_add_cancel]
  · rw [sub_add_cancel]
    have : 2 * d * (m : ℤ) ≤ 2 * d * q := mul_le_mul_of_nonneg_left hmq (by omega)
    omega

/-- Номер у места один. -/
private theorem nomK_odin {V : Finset ℤ} {a c d x n n' : ℤ} (h : NomK V a c d x n) (h' : NomK V a c d x n') :
    n = n' := by
  have h0 := h.neotr
  have h0' := h'.neotr
  rcases lt_trichotomy n n' with hl | hl | hl
  · exact absurd (h'.zan (n + 1) (by omega) (by omega)) h.svob
  · exact hl
  · exact absurd (h.zan (n' + 1) (by omega) (by omega)) h'.svob

/-- Место того же куска на `i` шагов левее. -/
private theorem nomK_sdvig {V : Finset ℤ} {a c d x n i : ℤ} (h : NomK V a c d x n) (h0 : 0 ≤ i) (h1 : i ≤ n) :
    NomK V a c d (x - 2 * d * i) (n - i) := by
  refine ⟨by omega, fun k hk0 hk => ?_, ?_, ?_⟩
  · have e : x - 2 * d * i - 2 * d * k = x - 2 * d * (i + k) := by ring
    rw [e]; exact h.zan _ (by omega) (by omega)
  · have e : x - 2 * d * i - 2 * d * (n - i + 1) = x - 2 * d * (n + 1) := by ring
    rw [e]; exact h.svob
  · have e : x - 2 * d * i - 2 * d * (n - i + 1) = x - 2 * d * (n + 1) := by ring
    rw [e]; exact h.lev

/-- Столбец `x-nd` и чётность номера определяют место. -/
private theorem nomK_stolb {V : Finset ℤ} {a c d x n x' n' : ℤ} (h : NomK V a c d x n) (h' : NomK V a c d x' n')
    (hs : x - d * n = x' - d * n') (hp : (n - n') % 2 = 0) : x = x' := by
  have h0 := h.neotr
  have h0' := h'.neotr
  rcases lt_trichotomy n n' with hl | hl | hl
  · obtain ⟨m, hm⟩ : ∃ m, n' = n + 2 * m := ⟨(n' - n) / 2, by omega⟩
    subst hm
    refine absurd (h'.zan (n + m + 1) (by omega) (by omega)) ?_
    have e : x' - 2 * d * (n + m + 1) = x - 2 * d * (n + 1) := by linear_combination -hs
    rw [e]; exact h.svob
  · subst hl; linarith
  · obtain ⟨m, hm⟩ : ∃ m, n = n' + 2 * m := ⟨(n - n') / 2, by omega⟩
    subst hm
    refine absurd (h.zan (n' + m + 1) (by omega) (by omega)) ?_
    have e : x - 2 * d * (n' + m + 1) = x' - 2 * d * (n' + 1) := by linear_combination hs
    rw [e]; exact h'.svob

/-- Лемма 2 с шагом `d`: хорошие места не правее `b-d` вкладываются в потери строк `c` и `c+d`. -/
private theorem horoshie {E F U V : Finset ℤ} {a b c d : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hc : c ∈ F)
    (hcd : c + d ∈ F) (X : Finset ℤ) (n : ℤ → ℤ) (hn : ∀ x ∈ X, NomK V a c d x (n x)) (hb : ∀ x ∈ X, x ≤ b - d)
    (hF : ∀ x ∈ X, c + (n x + 2) * d ∈ F) :
    (X.card : ℤ) ≤ potStr E U V a b c + potStr E U V a b (c + d) := by
  classical
  have hv := vmest_c hN a b hc
  have hv' := vmest_cd hN a b hcd
  -- места: столбец x-nd лежит на доске
  have hg : ∀ x ∈ X, a ≤ x - d * n x - d ∧ x - d * n x ≤ x ∧ a ≤ x := fun x hx => by
    have h := hn x hx
    have h0 := h.neotr
    have h1 := h.lev
    have h2 : 0 ≤ d * n x := mul_nonneg (by omega) h0
    have e : x - 2 * d * (n x + 1) = x - 2 * (d * n x) - 2 * d := by ring
    rw [e] at h1
    omega
  -- столбец x-nd из E: тогда сумма на месте x+2d занята
  have hsum : ∀ x ∈ X, x - d * n x ∈ E → x + 2 * d + c ∈ U := by
    intro x hx hE
    rcases hN _ hE _ (hF x hx) with hu | hu
    · have e : x + 2 * d + c = x - d * n x + (c + (n x + 2) * d) := by ring
      rwa [e]
    · refine absurd hu ?_
      have e : c + (n x + 2) * d - (x - d * n x) = c - (x - 2 * d * (n x + 1)) := by ring
      rw [e]; exact (hn x hx).svob
  have hx0 : ∀ x ∈ X, c - x ∈ V := fun x hx => by
    simpa using (hn x hx).zan 0 le_rfl (hn x hx).neotr
  have hA : ((X.filter fun x => x - d * n x ∉ E).filter fun x => n x % 2 = 0).card ≤ (mA E V a b c).card := by
    refine card_le_card_of_injOn (fun x => x - d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have h := hn x hx
      have := hg x hx; have := hb x hx; have := h.neotr
      simp only [mA, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_, hE⟩
      obtain ⟨m, hm⟩ : ∃ m, n x = 2 * m := ⟨n x / 2, by omega⟩
      have := h.zan m (by omega) (by omega)
      have e : x - d * n x = x - 2 * d * m := by rw [hm]; ring
      rwa [e]
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
      exact nomK_stolb (hn x hx.1.1) (hn x' hx'.1.1) he (by omega)
  have hB : ((X.filter fun x => x - d * n x ∉ E).filter fun x => ¬ n x % 2 = 0).card
      ≤ (mB E V a b c d).card := by
    refine card_le_card_of_injOn (fun x => x - d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have h := hn x hx
      have := hg x hx; have := hb x hx; have := h.neotr
      simp only [mB, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      obtain ⟨m, hm⟩ : ∃ m, n x = 2 * m + 1 := ⟨n x / 2, by omega⟩
      refine ⟨by omega, hE, ?_, by omega, ?_⟩
      · have := h.zan (m + 1) (by omega) (by omega)
        have e : x - d * n x - d = x - 2 * d * (m + 1) := by rw [hm]; ring
        rwa [e]
      · have := h.zan m (by omega) (by omega)
        have e : x - d * n x + d = x - 2 * d * m := by rw [hm]; ring
        rwa [e]
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
      exact nomK_stolb (hn x hx.1.1) (hn x' hx'.1.1) he (by omega)
  have hC : ((X.filter fun x => ¬ x - d * n x ∉ E).filter fun x => x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V).card
      ≤ (mC U V a b c).card := by
    refine card_le_card_of_injOn (fun x => x + 2 * d) (fun x hx => ?_) (fun x _ x' _ he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq, not_not] at hx
      obtain ⟨⟨hx, hE⟩, h2, h3⟩ := hx
      have := hg x hx
      simp only [mC, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      exact ⟨by omega, hsum x hx hE, h3⟩
    · simp only at he; omega
  have hD : ((X.filter fun x => ¬ x - d * n x ∉ E).filter
      fun x => ¬ (x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V)).card ≤ (mD U V a b c d).card := by
    refine card_le_card_of_injOn (fun x => x + d) (fun x hx => ?_) (fun x _ x' _ he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have := hg x hx; have := hb x hx
      have e : x + d + d = x + 2 * d := by ring
      simp only [mD, coe_filter, mem_Icc, Set.mem_ofPred_eq, e, add_sub_cancel_right]
      exact ⟨by omega, hx0 x hx, hsum x hx (not_not.1 hE), h2⟩
    · simp only at he; omega
  have s0 := card_filter_add_card_filter_not (s := X) (fun x => x - d * n x ∉ E)
  have s1 := card_filter_add_card_filter_not (s := X.filter fun x => x - d * n x ∉ E) (fun x => n x % 2 = 0)
  have s2 := card_filter_add_card_filter_not (s := X.filter fun x => ¬ x - d * n x ∉ E)
    (fun x => x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V)
  omega

/-- Номер места не больше 27, то есть в куске не больше 28 мест: из первых 28 мест хороших не меньше 23. -/
private theorem nomK_mal {E F U V : Finset ℤ} {a b c d x m : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hc : c ∈ F)
    (hcd : c + d ∈ F) (hc2 : c + 2 * d ∈ F) (h5 : ((Icc (3 : ℤ) 29).filter fun j => c + j * d ∉ F).card ≤ 5)
    (h22 : potStr E U V a b c + potStr E U V a b (c + d) ≤ 22) (hx : x ≤ b) (h : NomK V a c d x m) : m ≤ 27 := by
  classical
  by_contra hm
  -- место с номером j-2 для свободной строки c+jd
  set J : Finset ℤ := (Icc (2 : ℤ) 29).filter fun j => c + j * d ∈ F with hJ
  have hJ23 : 23 ≤ J.card := by
    have s := card_filter_add_card_filter_not (s := Icc (2 : ℤ) 29) (fun j => c + j * d ∈ F)
    rw [← hJ] at s
    have e : ((Icc (2 : ℤ) 29).filter fun j => ¬ c + j * d ∈ F) ⊆ (Icc (3 : ℤ) 29).filter fun j => c + j * d ∉ F := by
      intro j hj
      simp only [mem_filter, mem_Icc] at hj ⊢
      refine ⟨⟨?_, hj.1.2⟩, hj.2⟩
      by_contra h3
      have : j = 2 := by omega
      subst this
      exact hj.2 hc2
    have := card_le_card e
    have h28 : (Icc (2 : ℤ) 29).card = 28 := by simp
    omega
  let g : ℤ → ℤ := fun j => x - 2 * d * (m + 2 - j)
  have hginj : Function.Injective g := fun j j' he => by
    have h1 : 2 * d * (j - j') = 0 := by simp only [g] at he; linear_combination he
    rcases mul_eq_zero.1 h1 with h2 | h2 <;> omega
  have hnom : ∀ j ∈ J, NomK V a c d (g j) (j - 2) := fun j hj => by
    simp only [hJ, mem_filter, mem_Icc] at hj
    have := nomK_sdvig h (i := m + 2 - j) (by omega) (by omega)
    have e : m - (m + 2 - j) = j - 2 := by ring
    rwa [e] at this
  have key := horoshie (b := b) hN hd hc hcd (J.image g) (fun y => Function.invFun g y - 2)
    (fun y hy => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      simpa only [Function.leftInverse_invFun hginj j] using hnom j hj)
    (fun y hy => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      simp only [hJ, mem_filter, mem_Icc] at hj
      have : 2 * d * 1 ≤ 2 * d * (m + 2 - j) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      simp only [g]; omega)
    (fun y hy => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      simp only [Function.leftInverse_invFun hginj j, sub_add_cancel]
      exact (mem_filter.1 hj).2)
  rw [card_image_of_injective _ hginj] at key
  omega

/-- Счёт без краёв `E` и с суммой потерь двух строк. Он сильнее нужного: 6·22+d вместо 6(22+d), потому что кусок
длиннее одного места начинается не правее `b-2d`, и исключения у правого края его начала не касаются. -/
theorem kuski_shag {E F U V : Finset ℤ} {a b c d : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hc : c ∈ F)
    (hcd : c + d ∈ F) (hc2 : c + 2 * d ∈ F) (h5 : ((Icc (3 : ℤ) 29).filter fun j => c + j * d ∉ F).card ≤ 5)
    (h22 : potStr E U V a b c + potStr E U V a b (c + d) ≤ 22) :
    ((vnutr V a b c d).card : ℤ) ≤ 6 * (potStr E U V a b c + potStr E U V a b (c + d)) + d := by
  classical
  set X := vnutr V a b c d with hX
  have hXn : ∀ x ∈ X, ∃ n, NomK V a c d x n := fun x hx => by
    simp only [hX, vnutr, mestaRaz, mem_filter, mem_Icc] at hx
    obtain ⟨⟨_, h1⟩, w, hw, h2, h3⟩ := hx
    exact nomK_est hd h1 hw.1 hw.2 h2 h3
  choose! n hn using hXn
  have hXg : ∀ x ∈ X, a ≤ x ∧ x ≤ b := fun x hx => by
    simp only [hX, vnutr, mestaRaz, mem_filter, mem_Icc] at hx
    exact hx.1.1
  have hn27 : ∀ x ∈ X, n x ≤ 27 := fun x hx => nomK_mal hN hd hc hcd hc2 h5 h22 (hXg x hx).2 (hn x hx)
  -- хорошие места: у правого края не больше d, остальные по лемме 2
  set G := X.filter fun x => c + (n x + 2) * d ∈ F with hG
  have hG1 : ((G.filter fun x => x ≤ b - d).card : ℤ) ≤ potStr E U V a b c + potStr E U V a b (c + d) :=
    horoshie (b := b) hN hd hc hcd (G.filter fun x => x ≤ b - d) n
      (fun x hx => hn x (mem_filter.1 (mem_filter.1 hx).1).1) (fun x hx => (mem_filter.1 hx).2)
      (fun x hx => (mem_filter.1 (mem_filter.1 hx).1).2)
  have hGc : G.card ≤ (G.filter fun x => x ≤ b - d).card + d.toNat := by
    have s := card_filter_add_card_filter_not (s := G) (fun x => x ≤ b - d)
    have h2 : (G.filter fun x => ¬ x ≤ b - d).card ≤ (Icc (b - d + 1) b).card := by
      refine card_le_card fun x hx => ?_
      simp only [hG, mem_filter] at hx
      have := hXg x hx.1.1
      rw [mem_Icc]; omega
    rw [Int.card_Icc] at h2
    omega
  -- на каждую дыру мест не больше, чем начал кусков длиннее одного места, а они хорошие и не у края
  have hH : (X.filter fun x => ¬ c + (n x + 2) * d ∈ F).card
      ≤ (G.filter fun x => x ≤ b - d).card * ((Icc (3 : ℤ) 29).filter fun j => c + j * d ∉ F).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun x => n x + 2) (fun x hx => ?_) _ (fun j hj => ?_)
    · simp only [mem_filter] at hx
      have h0 := (hn x hx.1).neotr
      have h1 := hn27 x hx.1
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, by omega⟩, hx.2⟩
      by_contra h3
      have e : n x = 0 := by omega
      apply hx.2
      rw [e, zero_add]; exact hc2
    · refine card_le_card_of_injOn (fun x => x - 2 * d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
      · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
        have hxX := hx.1.1
        have h := hn x hxX
        have hs := nomK_sdvig h h.neotr le_rfl
        rw [sub_self] at hs
        have h2 := hs.lev
        have hj3 := (mem_Icc.1 (mem_filter.1 hj).1).1
        have h3 : 2 * d * 1 ≤ 2 * d * n x := mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h4 := hXg x hxX
        have hmem : x - 2 * d * n x ∈ X := by
          simp only [hX, vnutr, mestaRaz, mem_filter, mem_Icc]
          refine ⟨⟨by omega, h.zan _ h.neotr le_rfl⟩, x - 2 * d * n x - 2 * d * (0 + 1), by omega, ?_, hs.svob⟩
          have e : x - 2 * d * n x - (x - 2 * d * n x - 2 * d * (0 + 1)) = 2 * d := by ring
          rw [e, Int.emod_self]
        have h0 : n (x - 2 * d * n x) = 0 := nomK_odin (hn _ hmem) hs
        simp only [hG, coe_filter, mem_filter, Set.mem_ofPred_eq]
        refine ⟨⟨hmem, ?_⟩, by omega⟩
        rw [h0, zero_add]; exact hc2
      · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
        have e : n x = n x' := by omega
        simp only [e] at he
        omega
  have s := card_filter_add_card_filter_not (s := X) (fun x => c + (n x + 2) * d ∈ F)
  rw [← hG] at s
  have h6 := le_trans hH (Nat.mul_le_mul_left (G.filter fun x => x ≤ b - d).card h5)
  omega

/-- **Пункт 2**: во внутренних кусках вместе не больше 6(22+d) мест. -/
theorem lemma_kuski_shag : LemmaKuskiShag := by
  intro E F U V a b c d hN _ hd hc hcd hc2 h5 h8 h14
  have := kuski_shag (a := a) (b := b) hN hd hc hcd hc2 h5 (by omega)
  omega

end Granica.Porog

#print axioms Granica.Porog.lemma_kuski_shag
