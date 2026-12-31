import Granica.Porog.Osnova13
import Granica.Porog.Otrazhenie9

/-!
# Лишние прямые у края с дырами (`dokazatelstva/pochti.md`, раздел 2, лемма 1)

Счёт тот же, что в `KuskiShag.lean`, но с любым окном и любым числом дыр: `kuski_dyry`. Место `x` строки `c` накрыто
разностью, `n` его номер: места `x, x-2d, ..., x-2dn` накрыты, `x-2d(n+1)` нет. Месту отвечает строка `c+(n+2)d`.
Место *хорошее*, если она свободна. Хорошие места с `x <= b-d` вкладываются в потери строк `c` и `c+d`.
-/

namespace Granica.Porog

open Finset

/-- Места строки `c`: разность занята, столбец не из `E`. -/
private def dyrA (E V : Finset ℤ) (a b c : ℤ) : Finset ℤ := (Icc a b).filter fun p => c - p ∈ V ∧ p ∉ E

/-- Места строки `c`: заняты и сумма, и разность. -/
private def dyrC (U V : Finset ℤ) (a b c : ℤ) : Finset ℤ := (Icc a b).filter fun p => p + c ∈ U ∧ c - p ∈ V

/-- Места строки `c+d`: столбец не из `E`, разности на `p-d` и `p+d` заняты. -/
private def dyrB (E V : Finset ℤ) (a b c d : ℤ) : Finset ℤ :=
  (Icc a b).filter fun p => p ∉ E ∧ c - (p - d) ∈ V ∧ p + d ≤ b ∧ c - (p + d) ∈ V

/-- Места строки `c+d`: разность на `p-d` занята, на `p+d` кусок кончился, сумма занята. -/
private def dyrD (U V : Finset ℤ) (a b c d : ℤ) : Finset ℤ :=
  (Icc a b).filter fun p => c - (p - d) ∈ V ∧ p + d + c ∈ U ∧ ¬ (p + d ≤ b ∧ c - (p + d) ∈ V)

private theorem card_summa_dyry (a b : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    (((Icc a b).filter P).card : ℤ) = ∑ p ∈ Icc a b, if P p then 1 else 0 := by
  rw [card_filter]; push_cast; rfl

/-- Потери строки `c` вмещают единицы обоих родов. -/
private theorem vmest_perv {E F U V : Finset ℤ} (hN : Nakryto E F U V) (a b : ℤ) {c : ℤ} (hc : c ∈ F) :
    ((dyrA E V a b c).card : ℤ) + (dyrC U V a b c).card ≤ potStr E U V a b c := by
  unfold dyrA dyrC potStr
  rw [card_summa_dyry, card_summa_dyry, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have h := fun hp => hN p hp c hc
  unfold otkl ind
  by_cases h1 : p + c ∈ U <;> by_cases h2 : c - p ∈ V <;> by_cases h3 : p ∈ E <;> simp_all

/-- Потери строки `c+d` вмещают свои единицы. -/
private theorem vmest_vtor {E F U V : Finset ℤ} (hN : Nakryto E F U V) (a b : ℤ) {c d : ℤ} (hc : c + d ∈ F) :
    ((dyrB E V a b c d).card : ℤ) + (dyrD U V a b c d).card ≤ potStr E U V a b (c + d) := by
  unfold dyrB dyrD potStr
  rw [card_summa_dyry, card_summa_dyry, ← sum_add_distrib]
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
private structure NomD (V : Finset ℤ) (a c d x n : ℤ) : Prop where
  neotr : 0 ≤ n
  zan : ∀ i, 0 ≤ i → i ≤ n → c - (x - 2 * d * i) ∈ V
  svob : c - (x - 2 * d * (n + 1)) ∉ V
  lev : a ≤ x - 2 * d * (n + 1)

private theorem nomD_est {V : Finset ℤ} {a c d x w : ℤ} (hd : 1 ≤ d) (hx : c - x ∈ V) (h1 : a ≤ w) (h2 : w ≤ x)
    (h3 : (x - w) % (2 * d) = 0) (h4 : c - w ∉ V) : ∃ n, NomD V a c d x n := by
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
private theorem nomD_odin {V : Finset ℤ} {a c d x n n' : ℤ} (h : NomD V a c d x n) (h' : NomD V a c d x n') :
    n = n' := by
  have h0 := h.neotr
  have h0' := h'.neotr
  rcases lt_trichotomy n n' with hl | hl | hl
  · exact absurd (h'.zan (n + 1) (by omega) (by omega)) h.svob
  · exact hl
  · exact absurd (h.zan (n' + 1) (by omega) (by omega)) h'.svob

/-- Место того же куска на `i` шагов левее. -/
private theorem nomD_sdvig {V : Finset ℤ} {a c d x n i : ℤ} (h : NomD V a c d x n) (h0 : 0 ≤ i) (h1 : i ≤ n) :
    NomD V a c d (x - 2 * d * i) (n - i) := by
  refine ⟨by omega, fun k hk0 hk => ?_, ?_, ?_⟩
  · have e : x - 2 * d * i - 2 * d * k = x - 2 * d * (i + k) := by ring
    rw [e]; exact h.zan _ (by omega) (by omega)
  · have e : x - 2 * d * i - 2 * d * (n - i + 1) = x - 2 * d * (n + 1) := by ring
    rw [e]; exact h.svob
  · have e : x - 2 * d * i - 2 * d * (n - i + 1) = x - 2 * d * (n + 1) := by ring
    rw [e]; exact h.lev

/-- Столбец `x-nd` и чётность номера определяют место. -/
private theorem nomD_stolb {V : Finset ℤ} {a c d x n x' n' : ℤ} (h : NomD V a c d x n) (h' : NomD V a c d x' n')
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
private theorem horoshie_dyry {E F U V : Finset ℤ} {a b c d : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hc : c ∈ F)
    (hcd : c + d ∈ F) (X : Finset ℤ) (n : ℤ → ℤ) (hn : ∀ x ∈ X, NomD V a c d x (n x)) (hb : ∀ x ∈ X, x ≤ b - d)
    (hF : ∀ x ∈ X, c + (n x + 2) * d ∈ F) :
    (X.card : ℤ) ≤ potStr E U V a b c + potStr E U V a b (c + d) := by
  classical
  have hv := vmest_perv hN a b hc
  have hv' := vmest_vtor hN a b hcd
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
  have hA : ((X.filter fun x => x - d * n x ∉ E).filter fun x => n x % 2 = 0).card ≤ (dyrA E V a b c).card := by
    refine card_le_card_of_injOn (fun x => x - d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have h := hn x hx
      have := hg x hx; have := hb x hx; have := h.neotr
      simp only [dyrA, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_, hE⟩
      obtain ⟨m, hm⟩ : ∃ m, n x = 2 * m := ⟨n x / 2, by omega⟩
      have := h.zan m (by omega) (by omega)
      have e : x - d * n x = x - 2 * d * m := by rw [hm]; ring
      rwa [e]
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
      exact nomD_stolb (hn x hx.1.1) (hn x' hx'.1.1) he (by omega)
  have hB : ((X.filter fun x => x - d * n x ∉ E).filter fun x => ¬ n x % 2 = 0).card
      ≤ (dyrB E V a b c d).card := by
    refine card_le_card_of_injOn (fun x => x - d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have h := hn x hx
      have := hg x hx; have := hb x hx; have := h.neotr
      simp only [dyrB, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      obtain ⟨m, hm⟩ : ∃ m, n x = 2 * m + 1 := ⟨n x / 2, by omega⟩
      refine ⟨by omega, hE, ?_, by omega, ?_⟩
      · have := h.zan (m + 1) (by omega) (by omega)
        have e : x - d * n x - d = x - 2 * d * (m + 1) := by rw [hm]; ring
        rwa [e]
      · have := h.zan m (by omega) (by omega)
        have e : x - d * n x + d = x - 2 * d * m := by rw [hm]; ring
        rwa [e]
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
      exact nomD_stolb (hn x hx.1.1) (hn x' hx'.1.1) he (by omega)
  have hC : ((X.filter fun x => ¬ x - d * n x ∉ E).filter fun x => x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V).card
      ≤ (dyrC U V a b c).card := by
    refine card_le_card_of_injOn (fun x => x + 2 * d) (fun x hx => ?_) (fun x _ x' _ he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq, not_not] at hx
      obtain ⟨⟨hx, hE⟩, h2, h3⟩ := hx
      have := hg x hx
      simp only [dyrC, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      exact ⟨by omega, hsum x hx hE, h3⟩
    · simp only at he; omega
  have hD : ((X.filter fun x => ¬ x - d * n x ∉ E).filter
      fun x => ¬ (x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V)).card ≤ (dyrD U V a b c d).card := by
    refine card_le_card_of_injOn (fun x => x + d) (fun x hx => ?_) (fun x _ x' _ he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have := hg x hx; have := hb x hx
      have e : x + d + d = x + 2 * d := by ring
      simp only [dyrD, coe_filter, mem_Icc, Set.mem_ofPred_eq, e, add_sub_cancel_right]
      exact ⟨by omega, hx0 x hx, hsum x hx (not_not.1 hE), h2⟩
    · simp only at he; omega
  have s0 := card_filter_add_card_filter_not (s := X) (fun x => x - d * n x ∉ E)
  have s1 := card_filter_add_card_filter_not (s := X.filter fun x => x - d * n x ∉ E) (fun x => n x % 2 = 0)
  have s2 := card_filter_add_card_filter_not (s := X.filter fun x => ¬ x - d * n x ∉ E)
    (fun x => x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V)
  omega

/-- Номер места не больше `M-2`: иначе среди строк `c+jd`, `2 <= j <= M`, свободных больше, чем потерь. -/
private theorem nomD_mal {E F U V : Finset ℤ} {a b c d x m M : ℤ} {h : ℕ} (hN : Nakryto E F U V) (hd : 1 ≤ d)
    (hc : c ∈ F) (hcd : c + d ∈ F) (hc2 : c + 2 * d ∈ F)
    (hh : ((Icc (3 : ℤ) M).filter fun j => c + j * d ∉ F).card ≤ h)
    (hM : potStr E U V a b c + potStr E U V a b (c + d) + h + 2 ≤ M) (hx : x ≤ b) (hm : NomD V a c d x m) :
    m + 2 ≤ M := by
  classical
  by_contra hmM
  -- место с номером j-2 для свободной строки c+jd
  set J : Finset ℤ := (Icc (2 : ℤ) M).filter fun j => c + j * d ∈ F with hJ
  have hJc : M - 1 - h ≤ J.card := by
    have s := card_filter_add_card_filter_not (s := Icc (2 : ℤ) M) (fun j => c + j * d ∈ F)
    rw [← hJ, Int.card_Icc] at s
    have e : ((Icc (2 : ℤ) M).filter fun j => ¬ c + j * d ∈ F) ⊆
        (Icc (3 : ℤ) M).filter fun j => c + j * d ∉ F := by
      intro j hj
      simp only [mem_filter, mem_Icc] at hj ⊢
      refine ⟨⟨?_, hj.1.2⟩, hj.2⟩
      by_contra h3
      have : j = 2 := by omega
      subst this
      exact hj.2 hc2
    have := card_le_card e
    omega
  let g : ℤ → ℤ := fun j => x - 2 * d * (m + 2 - j)
  have hginj : Function.Injective g := fun j j' he => by
    have h1 : 2 * d * (j - j') = 0 := by simp only [g] at he; linear_combination he
    rcases mul_eq_zero.1 h1 with h2 | h2 <;> omega
  have hnom : ∀ j ∈ J, NomD V a c d (g j) (j - 2) := fun j hj => by
    simp only [hJ, mem_filter, mem_Icc] at hj
    have := nomD_sdvig hm (i := m + 2 - j) (by omega) (by omega)
    have e : m - (m + 2 - j) = j - 2 := by ring
    rwa [e] at this
  have key := horoshie_dyry (b := b) hN hd hc hcd (J.image g) (fun y => Function.invFun g y - 2)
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

/-- **Общий счёт**: шаг `d`, строки `c`, `c+d`, `c+2d` свободны, среди `c+jd` при `3 <= j <= M` дыр не больше `h`,
потерь двух строк не больше `M-h-2`. Тогда мест во внутренних кусках не больше потери·(1+h) + d. -/
theorem kuski_dyry {E F U V : Finset ℤ} {a b c d M : ℤ} {h : ℕ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hc : c ∈ F)
    (hcd : c + d ∈ F) (hc2 : c + 2 * d ∈ F) (hh : ((Icc (3 : ℤ) M).filter fun j => c + j * d ∉ F).card ≤ h)
    (hM : potStr E U V a b c + potStr E U V a b (c + d) + h + 2 ≤ M) :
    ((vnutr V a b c d).card : ℤ) ≤ (potStr E U V a b c + potStr E U V a b (c + d)) * (1 + h) + d := by
  classical
  set X := vnutr V a b c d with hX
  have hXn : ∀ x ∈ X, ∃ n, NomD V a c d x n := fun x hx => by
    simp only [hX, vnutr, mestaRaz, mem_filter, mem_Icc] at hx
    obtain ⟨⟨_, h1⟩, w, hw, h2, h3⟩ := hx
    exact nomD_est hd h1 hw.1 hw.2 h2 h3
  choose! n hn using hXn
  have hXg : ∀ x ∈ X, a ≤ x ∧ x ≤ b := fun x hx => by
    simp only [hX, vnutr, mestaRaz, mem_filter, mem_Icc] at hx
    exact hx.1.1
  have hnM : ∀ x ∈ X, n x + 2 ≤ M := fun x hx => nomD_mal hN hd hc hcd hc2 hh hM (hXg x hx).2 (hn x hx)
  -- хорошие места: у правого края не больше d, остальные вкладываются в потери
  set G := X.filter fun x => c + (n x + 2) * d ∈ F with hG
  set G' := G.filter fun x => x ≤ b - d with hG'
  have hG1 : (G'.card : ℤ) ≤ potStr E U V a b c + potStr E U V a b (c + d) :=
    horoshie_dyry hN hd hc hcd G' n
      (fun x hx => hn x (mem_filter.1 (mem_filter.1 hx).1).1) (fun x hx => (mem_filter.1 hx).2)
      (fun x hx => (mem_filter.1 (mem_filter.1 hx).1).2)
  have hGc : G.card ≤ G'.card + d.toNat := by
    have s := card_filter_add_card_filter_not (s := G) (fun x => x ≤ b - d)
    rw [← hG'] at s
    have h2 : (G.filter fun x => ¬ x ≤ b - d).card ≤ (Icc (b - d + 1) b).card := by
      refine card_le_card fun x hx => ?_
      simp only [hG, mem_filter] at hx
      have := hXg x hx.1.1
      rw [mem_Icc]; omega
    rw [Int.card_Icc] at h2
    omega
  -- на каждую дыру мест не больше, чем начал кусков длиннее одного места, а они хорошие и не у края
  have hH : (X.filter fun x => ¬ c + (n x + 2) * d ∈ F).card
      ≤ G'.card * ((Icc (3 : ℤ) M).filter fun j => c + j * d ∉ F).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun x => n x + 2) (fun x hx => ?_) _ (fun j hj => ?_)
    · simp only [mem_filter] at hx
      have h0 := (hn x hx.1).neotr
      have h1 := hnM x hx.1
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, h1⟩, hx.2⟩
      by_contra h3
      have e : n x = 0 := by omega
      apply hx.2
      rw [e, zero_add]; exact hc2
    · refine card_le_card_of_injOn (fun x => x - 2 * d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
      · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
        have hxX := hx.1.1
        have hnx := hn x hxX
        have hs := nomD_sdvig hnx hnx.neotr le_rfl
        rw [sub_self] at hs
        have h2 := hs.lev
        have hj3 := (mem_Icc.1 (mem_filter.1 hj).1).1
        have h3 : 2 * d * 1 ≤ 2 * d * n x := mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h4 := hXg x hxX
        have hmem : x - 2 * d * n x ∈ X := by
          simp only [hX, vnutr, mestaRaz, mem_filter, mem_Icc]
          refine ⟨⟨by omega, hnx.zan _ hnx.neotr le_rfl⟩, x - 2 * d * n x - 2 * d * (0 + 1), by omega, ?_, hs.svob⟩
          have e : x - 2 * d * n x - (x - 2 * d * n x - 2 * d * (0 + 1)) = 2 * d := by ring
          rw [e, Int.emod_self]
        have h0 : n (x - 2 * d * n x) = 0 := nomD_odin (hn _ hmem) hs
        simp only [hG', hG, coe_filter, mem_filter, Set.mem_ofPred_eq]
        refine ⟨⟨hmem, ?_⟩, by omega⟩
        rw [h0, zero_add]; exact hc2
      · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
        have e : n x = n x' := by omega
        simp only [e] at he
        omega
  have s := card_filter_add_card_filter_not (s := X) (fun x => c + (n x + 2) * d ∈ F)
  rw [← hG] at s
  have h6 : ((G'.card * ((Icc (3 : ℤ) M).filter fun j => c + j * d ∉ F).card : ℕ) : ℤ) ≤
      (potStr E U V a b c + potStr E U V a b (c + d)) * h := by
    have h7 := Nat.mul_le_mul_left G'.card hh
    calc _ ≤ ((G'.card * h : ℕ) : ℤ) := by exact_mod_cast h7
      _ = (G'.card : ℤ) * h := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hG1 (by omega)
  rw [mul_add, mul_one]
  omega

/-! ## Шаг 1: лишние разности и суммы -/

/-- Лишние справа разности это внутренние места при `d = 1`. -/
private theorem lish_vnutr (V : Finset ℤ) (a b c : ℤ) :
    (lishPravo V (c - b) (c - a)).card ≤ (vnutr V a b c 1).card := by
  refine card_le_card_of_injOn (fun v => c - v) (fun v hv => ?_) (fun v _ v' _ he => ?_)
  · simp only [lishPravo, coe_filter, mem_inter, mem_Icc, Set.mem_ofPred_eq] at hv
    obtain ⟨⟨h1, h2, h3⟩, w, h4, h5, h6⟩ := hv
    simp only [vnutr, mestaRaz, coe_filter, mem_filter, mem_Icc, Set.mem_ofPred_eq, sub_sub_cancel]
    exact ⟨⟨by omega, h1⟩, c - w, by omega, by omega, by rwa [sub_sub_cancel]⟩
  · simp only at he; omega

private theorem dyry_potStr_otr (E U V : Finset ℤ) (a b y : ℤ) :
    potStr (otr E) V U (-b) (-a) y = potStr E U V a b y := by
  unfold potStr
  rw [otr_Icc, otr_sum]
  exact sum_congr rfl fun x _ => otr_otkl E U V y x

private theorem dyry_potStr_otr_y (E U V : Finset ℤ) (a b y : ℤ) :
    potStr E (otr V) (otr U) a b (-y) = potStr E U V a b y := by
  unfold potStr
  refine sum_congr rfl fun x _ => ?_
  unfold otkl
  rw [otr_ind, otr_ind]
  have e1 : -(x + -y) = y - x := by ring
  have e2 : -(-y - x) = x + y := by ring
  rw [e1, e2]; ring

private theorem dyry_nakryto_otr_y {E F U V : Finset ℤ} (h : Nakryto E F U V) :
    Nakryto E (otr F) (otr V) (otr U) := by
  intro x hx y hy
  rw [otr_mem] at hy
  rw [otr_mem, otr_mem]
  have e1 : -(x + y) = -y - x := by ring
  have e2 : -(y - x) = x + -y := by ring
  rw [e1, e2]
  exact (h x hx _ hy).symm

private theorem dyry_lish_otr (S : Finset ℤ) (l r : ℤ) :
    (lishPravo (otr S) (-r) (-l)).card = (lishLevo S l r).card := by
  have : lishPravo (otr S) (-r) (-l) = otr (lishLevo S l r) := by
    ext u
    simp only [lishPravo, lishLevo, otr_mem, mem_filter, mem_inter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, w, h4, h5, h6⟩
      exact ⟨⟨h1, by omega, by omega⟩, -w, by omega, by omega, h6⟩
    · rintro ⟨⟨h1, h2, h3⟩, w, h4, h5, h6⟩
      exact ⟨⟨h1, by omega, by omega⟩, -w, by omega, by omega, by rwa [neg_neg]⟩
  rw [this, otr_card]

/-- Нижняя строка, сильнее нужного: лишних каждого вида не больше потери·(1+h) + 1, окно и число дыр любые. -/
theorem dyry_niz {E F U V : Finset ℤ} {a b c M : ℤ} {h : ℕ} (hN : Nakryto E F U V) (hc : c ∈ F) (hc1 : c + 1 ∈ F)
    (hc2 : c + 2 ∈ F) (hh : dyryVverh F c 3 M ≤ h)
    (hM : potStr E U V a b c + potStr E U V a b (c + 1) + h + 2 ≤ M) :
    ((lishPravo U (a + c) (b + c)).card : ℤ) ≤ (potStr E U V a b c + potStr E U V a b (c + 1)) * (1 + h) + 1 ∧
    ((lishPravo V (c - b) (c - a)).card : ℤ) ≤ (potStr E U V a b c + potStr E U V a b (c + 1)) * (1 + h) + 1 := by
  have hh' : ((Icc (3 : ℤ) M).filter fun j => c + j * 1 ∉ F).card ≤ h := by
    simpa only [mul_one, dyryVverh] using hh
  constructor
  · have h1 := kuski_dyry (a := -b) (b := -a) (otr_nakryto hN) le_rfl hc hc1 (by simpa using hc2) hh'
      (by rwa [dyry_potStr_otr, dyry_potStr_otr])
    rw [dyry_potStr_otr, dyry_potStr_otr] at h1
    have h2 := lish_vnutr U (-b) (-a) c
    have e1 : c - -a = a + c := by ring
    have e2 : c - -b = b + c := by ring
    rw [e1, e2] at h2
    omega
  · have h1 := kuski_dyry (a := a) (b := b) hN le_rfl hc hc1 (by simpa using hc2) hh' hM
    have h2 := lish_vnutr V a b c
    omega

/-- Верхняя строка: отражение `y -> -y`. -/
theorem dyry_verh {E F U V : Finset ℤ} {a b t M : ℤ} {h : ℕ} (hN : Nakryto E F U V) (ht : t ∈ F) (ht1 : t - 1 ∈ F)
    (ht2 : t - 2 ∈ F) (hh : dyryVniz F t 3 M ≤ h)
    (hM : potStr E U V a b t + potStr E U V a b (t - 1) + h + 2 ≤ M) :
    ((lishLevo U (a + t) (b + t)).card : ℤ) ≤ (potStr E U V a b t + potStr E U V a b (t - 1)) * (1 + h) + 1 ∧
    ((lishLevo V (t - b) (t - a)).card : ℤ) ≤ (potStr E U V a b t + potStr E U V a b (t - 1)) * (1 + h) + 1 := by
  have e0 : ∀ i : ℤ, -(-t + i) = t - i := fun i => by ring
  have e0' : -t + 1 = -(t - 1) := by ring
  have hd : dyryVverh (otr F) (-t) 3 M = dyryVniz F t 3 M := by
    unfold dyryVverh dyryVniz
    simp only [otr_mem, e0]
  have h1 := dyry_niz (a := a) (b := b) (c := -t) (M := M) (h := h) (dyry_nakryto_otr_y hN)
    (by rwa [otr_mem, neg_neg]) (by rwa [otr_mem, e0]) (by rwa [otr_mem, e0]) (by rwa [hd])
    (by rwa [e0', dyry_potStr_otr_y, dyry_potStr_otr_y])
  rw [e0', dyry_potStr_otr_y, dyry_potStr_otr_y] at h1
  have e1 : a + -t = -(t - a) := by ring
  have e2 : b + -t = -(t - b) := by ring
  have e3 : -t - b = -(b + t) := by ring
  have e4 : -t - a = -(a + t) := by ring
  rw [e1, e2, e3, e4, dyry_lish_otr, dyry_lish_otr] at h1
  exact ⟨h1.2, h1.1⟩

private theorem dyry_slabee (P : ℤ) (h : ℕ) : P * (1 + h) + 1 ≤ (P + 1) * (1 + h) := by
  have e : (P + 1) * (1 + (h : ℤ)) = P * (1 + h) + 1 + h := by ring
  omega

/-- **Лемма 1**, нижняя строка. -/
theorem lemma_dyry_niz : LemmaDyryNiz := by
  intro E F U V a b c h hN _ hc hc1 hc2 hh h5 h30
  have h1 := dyry_niz (a := a) (b := b) hN hc hc1 hc2 hh (by omega)
  have h2 := dyry_slabee (potStr E U V a b c + potStr E U V a b (c + 1)) h
  exact ⟨h1.1.trans h2, h1.2.trans h2⟩

/-- **Лемма 1**, верхняя строка. -/
theorem lemma_dyry_verh : LemmaDyryVerh := by
  intro E F U V a b t h hN _ ht ht1 ht2 hh h5 h30
  have h1 := dyry_verh (a := a) (b := b) hN ht ht1 ht2 hh (by omega)
  have h2 := dyry_slabee (potStr E U V a b t + potStr E U V a b (t - 1)) h
  exact ⟨h1.1.trans h2, h1.2.trans h2⟩

end Granica.Porog

#print axioms Granica.Porog.lemma_dyry_niz
#print axioms Granica.Porog.lemma_dyry_verh
