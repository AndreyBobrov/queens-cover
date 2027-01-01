import Granica.Porog.Osnova12
import Granica.Porog.Sborka
import Granica.Porog.PolovinaSil
import Granica.Porog.Otrazhenie9

/-!
# Лемма о кусках для любых дыр (`dokazatelstva/ugol-poteri.md`, раздел 5)

Строки `f` и `f+d` свободны. Места строки `f` с занятой разностью разбиты на ряды с шагом 2d. Ряд, который обрывается
внутри доски (*внутренний кусок*), стоит потерь: кусок из N мест не меньше *цены* c(N), числа свободных строк среди
f+2d, ..., f+(N+1)d. Поэтому внутренних мест мало.

* `kuski`: сама лемма. `kuski_summy`, `kuski_stolb_raz`, `kuski_stolb_sum`: то же для сумм и для столбцов.
* `cena_iz_dyr`: если дыр не больше h, цена позволяет взять ρ = 1 + h.
* `poteri_s_dyrami`, `poteri_stroki`, `poteri_dvuh_strok`: потери строк вместе с известными дырами и прямыми мимо
  прямоугольника; для столбцов `poteri_stolbtsa`, `poteri_dvuh_stolbtsov`.
* `mest_ne_menshe`: на свободной строке много и разностей, и сумм (утверждение (4) текста).
* `pervaya_trojka`: три свободные строки подряд, ниже которых свободных не больше двух на каждую дыру.

ρ записано дробью p/q. Место `x` имеет номер `n` в своём куске, если места x, x-2d, ..., x-2dn заняты, а x-2d(n+1) нет.
Ему отвечает строка f+(n+2)d; место *хорошее*, если она свободна.
-/

namespace Granica.Porog

open Finset

/-- Цена куска из N мест: сколько свободных строк среди f+jd, 2 ≤ j ≤ N+1. -/
def cena (F : Finset ℤ) (f d N : ℤ) : ℤ := (((Icc 2 (N + 1)).filter fun j => f + j * d ∈ F).card : ℤ)

/-- ρ = p/q годится при потерях ℓ: N ≤ ρ·c(N) для всех N, у которых цена не больше ℓ. -/
def CenaDo (F : Finset ℤ) (f d p q ℓ : ℤ) : Prop := ∀ N, 1 ≤ N → cena F f d N ≤ ℓ → q * N ≤ p * cena F f d N

/-! ## Единицы потерь -/

/-- Места строки `c`: разность занята, столбец не из `E`. -/
private def edA (E V : Finset ℤ) (a b c : ℤ) : Finset ℤ := (Icc a b).filter fun p => c - p ∈ V ∧ p ∉ E

/-- Места строки `c`: заняты и сумма, и разность. -/
private def edC (U V : Finset ℤ) (a b c : ℤ) : Finset ℤ := (Icc a b).filter fun p => p + c ∈ U ∧ c - p ∈ V

/-- Места строки `c+d`: столбец не из `E`, разности на `p-d` и `p+d` заняты. -/
private def edB (E V : Finset ℤ) (a b c d : ℤ) : Finset ℤ :=
  (Icc a b).filter fun p => p ∉ E ∧ c - (p - d) ∈ V ∧ p + d ≤ b ∧ c - (p + d) ∈ V

/-- Места строки `c+d`: разность на `p-d` занята, на `p+d` кусок кончился, сумма занята. -/
private def edD (U V : Finset ℤ) (a b c d : ℤ) : Finset ℤ :=
  (Icc a b).filter fun p => c - (p - d) ∈ V ∧ p + d + c ∈ U ∧ ¬ (p + d ≤ b ∧ c - (p + d) ∈ V)

private theorem card_summa (a b : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    (((Icc a b).filter P).card : ℤ) = ∑ p ∈ Icc a b, if P p then 1 else 0 := by
  rw [card_filter]; push_cast; rfl

/-- Потери строки `c` вмещают единицы обоих родов. -/
private theorem vmest_perv {E F U V : Finset ℤ} (hN : Nakryto E F U V) (a b : ℤ) {c : ℤ} (hc : c ∈ F) :
    ((edA E V a b c).card : ℤ) + (edC U V a b c).card ≤ potStr E U V a b c := by
  unfold edA edC potStr
  rw [card_summa, card_summa, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have h := fun hp => hN p hp c hc
  unfold otkl ind
  by_cases h1 : p + c ∈ U <;> by_cases h2 : c - p ∈ V <;> by_cases h3 : p ∈ E <;> simp_all

/-- Потери строки `c+d` вмещают свои единицы. -/
private theorem vmest_vtor {E F U V : Finset ℤ} (hN : Nakryto E F U V) (a b : ℤ) {c d : ℤ} (hc : c + d ∈ F) :
    ((edB E V a b c d).card : ℤ) + (edD U V a b c d).card ≤ potStr E U V a b (c + d) := by
  unfold edB edD potStr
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
private structure Nomer (V : Finset ℤ) (a c d x n : ℤ) : Prop where
  neotr : 0 ≤ n
  zan : ∀ i, 0 ≤ i → i ≤ n → c - (x - 2 * d * i) ∈ V
  svob : c - (x - 2 * d * (n + 1)) ∉ V
  lev : a ≤ x - 2 * d * (n + 1)

private theorem nomer_est {V : Finset ℤ} {a c d x w : ℤ} (hd : 1 ≤ d) (hx : c - x ∈ V) (h1 : a ≤ w) (h2 : w ≤ x)
    (h3 : (x - w) % (2 * d) = 0) (h4 : c - w ∉ V) : ∃ n, Nomer V a c d x n := by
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
private theorem nomer_odin {V : Finset ℤ} {a c d x n n' : ℤ} (h : Nomer V a c d x n) (h' : Nomer V a c d x n') :
    n = n' := by
  have h0 := h.neotr
  have h0' := h'.neotr
  rcases lt_trichotomy n n' with hl | hl | hl
  · exact absurd (h'.zan (n + 1) (by omega) (by omega)) h.svob
  · exact hl
  · exact absurd (h.zan (n' + 1) (by omega) (by omega)) h'.svob

/-- Место того же куска на `i` шагов левее. -/
private theorem nomer_sdvig {V : Finset ℤ} {a c d x n i : ℤ} (h : Nomer V a c d x n) (h0 : 0 ≤ i) (h1 : i ≤ n) :
    Nomer V a c d (x - 2 * d * i) (n - i) := by
  refine ⟨by omega, fun k hk0 hk => ?_, ?_, ?_⟩
  · have e : x - 2 * d * i - 2 * d * k = x - 2 * d * (i + k) := by ring
    rw [e]; exact h.zan _ (by omega) (by omega)
  · have e : x - 2 * d * i - 2 * d * (n - i + 1) = x - 2 * d * (n + 1) := by ring
    rw [e]; exact h.svob
  · have e : x - 2 * d * i - 2 * d * (n - i + 1) = x - 2 * d * (n + 1) := by ring
    rw [e]; exact h.lev

/-- Столбец `x-nd` и чётность номера определяют место. -/
private theorem nomer_stolb {V : Finset ℤ} {a c d x n x' n' : ℤ} (h : Nomer V a c d x n) (h' : Nomer V a c d x' n')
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

/-- Хорошие места не правее `b-d` вкладываются в потери строк `c` и `c+d`. -/
private theorem horoshie {E F U V : Finset ℤ} {a b c d : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hc : c ∈ F)
    (hcd : c + d ∈ F) (X : Finset ℤ) (n : ℤ → ℤ) (hn : ∀ x ∈ X, Nomer V a c d x (n x)) (hb : ∀ x ∈ X, x ≤ b - d)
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
  have hA : ((X.filter fun x => x - d * n x ∉ E).filter fun x => n x % 2 = 0).card ≤ (edA E V a b c).card := by
    refine card_le_card_of_injOn (fun x => x - d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have h := hn x hx
      have := hg x hx; have := hb x hx; have := h.neotr
      simp only [edA, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_, hE⟩
      obtain ⟨m, hm⟩ : ∃ m, n x = 2 * m := ⟨n x / 2, by omega⟩
      have := h.zan m (by omega) (by omega)
      have e : x - d * n x = x - 2 * d * m := by rw [hm]; ring
      rwa [e]
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
      exact nomer_stolb (hn x hx.1.1) (hn x' hx'.1.1) he (by omega)
  have hB : ((X.filter fun x => x - d * n x ∉ E).filter fun x => ¬ n x % 2 = 0).card
      ≤ (edB E V a b c d).card := by
    refine card_le_card_of_injOn (fun x => x - d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have h := hn x hx
      have := hg x hx; have := hb x hx; have := h.neotr
      simp only [edB, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      obtain ⟨m, hm⟩ : ∃ m, n x = 2 * m + 1 := ⟨n x / 2, by omega⟩
      refine ⟨by omega, hE, ?_, by omega, ?_⟩
      · have := h.zan (m + 1) (by omega) (by omega)
        have e : x - d * n x - d = x - 2 * d * (m + 1) := by rw [hm]; ring
        rwa [e]
      · have := h.zan m (by omega) (by omega)
        have e : x - d * n x + d = x - 2 * d * m := by rw [hm]; ring
        rwa [e]
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
      exact nomer_stolb (hn x hx.1.1) (hn x' hx'.1.1) he (by omega)
  have hC : ((X.filter fun x => ¬ x - d * n x ∉ E).filter fun x => x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V).card
      ≤ (edC U V a b c).card := by
    refine card_le_card_of_injOn (fun x => x + 2 * d) (fun x hx => ?_) (fun x _ x' _ he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq, not_not] at hx
      obtain ⟨⟨hx, hE⟩, h2, h3⟩ := hx
      have := hg x hx
      simp only [edC, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      exact ⟨by omega, hsum x hx hE, h3⟩
    · simp only at he; omega
  have hD : ((X.filter fun x => ¬ x - d * n x ∉ E).filter
      fun x => ¬ (x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V)).card ≤ (edD U V a b c d).card := by
    refine card_le_card_of_injOn (fun x => x + d) (fun x hx => ?_) (fun x _ x' _ he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have := hg x hx; have := hb x hx
      have e : x + d + d = x + 2 * d := by ring
      simp only [edD, coe_filter, mem_Icc, Set.mem_ofPred_eq, e, add_sub_cancel_right]
      exact ⟨by omega, hx0 x hx, hsum x hx (not_not.1 hE), h2⟩
    · simp only at he; omega
  have s0 := card_filter_add_card_filter_not (s := X) (fun x => x - d * n x ∉ E)
  have s1 := card_filter_add_card_filter_not (s := X.filter fun x => x - d * n x ∉ E) (fun x => n x % 2 = 0)
  have s2 := card_filter_add_card_filter_not (s := X.filter fun x => ¬ x - d * n x ∉ E)
    (fun x => x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V)
  omega

/-! ## Лемма о кусках -/

/-- **Лемма о кусках.** Строки `f`, `f+d` свободны, потери их вместе с 4μ не больше ℓ, ρ = p/q ≥ 1 годится при ℓ. Тогда
внутренних мест и ещё μ вместе не больше ρℓ + d. Здесь μ число прямых, идущих мимо прямоугольника; можно взять μ = 0. -/
theorem kuski {E F U V : Finset ℤ} {a b f d p q ℓ μ : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hf : f ∈ F)
    (hfd : f + d ∈ F) (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hℓ : potStr E U V a b f + potStr E U V a b (f + d) + 4 * μ ≤ ℓ) (hρ : CenaDo F f d p q ℓ) :
    q * ((vnutr V a b f d).card + μ) ≤ p * ℓ + q * d := by
  classical
  set X := vnutr V a b f d with hX
  have hXn : ∀ x ∈ X, ∃ n, Nomer V a f d x n := fun x hx => by
    simp only [hX, vnutr, mestaRaz, mem_filter, mem_Icc] at hx
    obtain ⟨⟨_, h1⟩, w, hw, h2, h3⟩ := hx
    exact nomer_est hd h1 hw.1 hw.2 h2 h3
  choose! n hn using hXn
  have hXg : ∀ x ∈ X, a ≤ x ∧ x ≤ b := fun x hx => by
    simp only [hX, vnutr, mestaRaz, mem_filter, mem_Icc] at hx
    exact hx.1.1
  -- у правого края не больше d мест
  set X' := X.filter fun x => x ≤ b - d with hX'
  have hkraj : (X.card : ℤ) ≤ X'.card + d := by
    have s := card_filter_add_card_filter_not (s := X) (fun x => x ≤ b - d)
    rw [← hX'] at s
    have h2 : (X.filter fun x => ¬ x ≤ b - d).card ≤ (Icc (b - d + 1) b).card := card_le_card fun x hx => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hx
      have := hXg x h3
      rw [mem_Icc]; omega
    rw [Int.card_Icc, show b + 1 - (b - d + 1) = d by ring] at h2
    omega
  -- хорошие места вкладываются в потери
  set G := X'.filter fun x => f + (n x + 2) * d ∈ F with hG
  have hGl : (G.card : ℤ) ≤ ℓ - 4 * μ := by
    have := horoshie hN hd hf hfd G n (fun x hx => hn x (mem_filter.1 (mem_filter.1 hx).1).1)
      (fun x hx => (mem_filter.1 (mem_filter.1 hx).1).2) (fun x hx => (mem_filter.1 hx).2)
    omega
  -- кусок с началом s: N мест, среди них c(N) хороших
  set s : ℤ → ℤ := fun x => x - 2 * d * n x with hs
  have vniz : ∀ x ∈ X', ∀ i, 0 ≤ i → i ≤ n x → x - 2 * d * i ∈ X' ∧ n (x - 2 * d * i) = n x - i := by
    intro x hx i h0 h1
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    have h2 := nomer_sdvig (hn x hx1) h0 h1
    have h3 : 0 ≤ 2 * d * i := mul_nonneg (by omega) h0
    have h4 := h2.lev
    have h5 : 0 ≤ 2 * d * (n x - i) := mul_nonneg (by omega) (by omega)
    have h6 : 2 * d * (n x - i + 1) = 2 * d * (n x - i) + 2 * d := by ring
    have h7 := hXg x hx1
    have hm : x - 2 * d * i ∈ X := by
      simp only [hX, vnutr, mestaRaz, mem_filter, mem_Icc]
      refine ⟨⟨by omega, by simpa using h2.zan 0 le_rfl h2.neotr⟩, x - 2 * d * i - 2 * d * (n x - i + 1), by omega, ?_, h2.svob⟩
      rw [sub_sub_cancel]; exact Int.mul_emod_right _ _
    exact ⟨mem_filter.2 ⟨hm, by omega⟩, nomer_odin (hn _ hm) h2⟩
  have kusok : ∀ z ∈ X'.image s, q * ((X'.filter fun x => s x = z).card : ℤ) ≤ p * ((G.filter fun x => s x = z).card : ℤ) := by
    intro z hz
    obtain ⟨x₀, hx₀, hz₀⟩ := mem_image.1 hz
    obtain ⟨x, hx, hmax⟩ := exists_max_image (X'.filter fun x => s x = z) n ⟨x₀, mem_filter.2 ⟨hx₀, hz₀⟩⟩
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    have n0 := (hn x (mem_filter.1 hx1).1).neotr
    have hd2 : (0 : ℤ) < 2 * d := by omega
    have inj : Function.Injective fun i : ℤ => z + 2 * d * i := fun i j h => by
      have h' : z + 2 * d * i = z + 2 * d * j := h
      exact mul_left_cancel₀ hd2.ne' (add_left_cancel h')
    have mesto : ∀ i, 0 ≤ i → i ≤ n x → z + 2 * d * i ∈ X' ∧ n (z + 2 * d * i) = i := fun i h0 h1 => by
      have h2 := vniz x hx1 (n x - i) (by omega) (by omega)
      have e : x - 2 * d * (n x - i) = z + 2 * d * i := by rw [← hx2, hs]; ring
      rw [e] at h2
      exact ⟨h2.1, by rw [h2.2]; ring⟩
    have e1 : X'.filter (fun x => s x = z) = (Icc 0 (n x)).image fun i => z + 2 * d * i := by
      ext y; simp only [mem_filter, mem_image, mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨n y, ⟨(hn y (mem_filter.1 h1).1).neotr, hmax y (mem_filter.2 ⟨h1, h2⟩)⟩, by rw [← h2, hs]; ring⟩
      · rintro ⟨i, ⟨h0, h1⟩, rfl⟩
        obtain ⟨h2, h3⟩ := mesto i h0 h1
        refine ⟨h2, ?_⟩
        simp only [hs]; rw [h3]; ring
    have c1 : ((X'.filter fun x => s x = z).card : ℤ) = n x + 1 := by
      rw [e1, card_image_of_injective _ inj, Int.card_Icc]; omega
    have c2 : ((G.filter fun x => s x = z).card : ℤ) = cena F f d (n x + 1) := by
      have e2 : G.filter (fun x => s x = z) = ((Icc 2 (n x + 1 + 1)).filter fun j => f + j * d ∈ F).image fun j => z + 2 * d * (j - 2) := by
        ext y
        rw [hG, filter_filter, mem_filter]
        simp only [mem_image, mem_filter, mem_Icc]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have h4 := hmax y (mem_filter.2 ⟨h1, h3⟩)
          have h5 := (hn y (mem_filter.1 h1).1).neotr
          exact ⟨n y + 2, ⟨by omega, h2⟩, by rw [← h3, hs]; ring⟩
        · rintro ⟨j, ⟨⟨h0, h1⟩, h2⟩, rfl⟩
          obtain ⟨h3, h4⟩ := mesto (j - 2) (by omega) (by omega)
          refine ⟨h3, by rw [h4, sub_add_cancel]; exact h2, ?_⟩
          simp only [hs]; rw [h4]; ring
      rw [e2, card_image_of_injective _ fun i j h => sub_left_injective (inj h)]; rfl
    rw [c1, c2]
    refine hρ _ (by omega) ?_
    rw [← c2]
    have : ((G.filter fun x => s x = z).card : ℤ) ≤ G.card := by exact_mod_cast card_filter_le _ _
    omega
  have itog : q * (X'.card : ℤ) ≤ p * G.card := by
    rw [card_eq_sum_card_image s X', card_eq_sum_card_fiberwise (f := s) (s := G) (t := X'.image s)
      fun x hx => mem_coe.2 (mem_image_of_mem s (mem_filter.1 (mem_coe.1 hx)).1)]
    push_cast
    rw [mul_sum, mul_sum]
    exact sum_le_sum kusok
  have h1 := mul_le_mul_of_nonneg_left hGl (hq.trans hqp)
  have h2 := mul_le_mul_of_nonneg_left hkraj hq
  have h3 := mul_le_mul_of_nonneg_right hqp hμ
  have h4 := mul_nonneg (hq.trans hqp) hμ
  linarith

/-! ## Цена, если дыр мало -/

/-- **Цена из числа дыр.** Строка `f+2d` свободна, среди f+jd, 3 ≤ j ≤ M, дыр не больше h, и ℓ + h + 2 ≤ M. Тогда
годится ρ = 1 + h. -/
theorem cena_iz_dyr {F : Finset ℤ} {f d ℓ M : ℤ} {h : ℕ} (h2 : f + 2 * d ∈ F)
    (hh : ((Icc (3 : ℤ) M).filter fun j => f + j * d ∉ F).card ≤ h) (hM : ℓ + h + 2 ≤ M) : CenaDo F f d (1 + h) 1 ℓ := by
  intro N hN hc
  have c1 : 1 ≤ cena F f d N := by
    have : (1 : ℕ) ≤ ((Icc 2 (N + 1)).filter fun j => f + j * d ∈ F).card :=
      card_pos.2 ⟨2, mem_filter.2 ⟨mem_Icc.2 (by omega), h2⟩⟩
    unfold cena; exact_mod_cast this
  -- в окне до K = min(N+1, M) дыр не больше h
  have okno : ∀ K, 2 ≤ K → K ≤ N + 1 → K ≤ M → K - 1 - h ≤ cena F f d N := fun K k0 k1 k2 => by
    have s := card_filter_add_card_filter_not (s := Icc (2 : ℤ) K) (fun j => f + j * d ∈ F)
    rw [Int.card_Icc] at s
    have e1 : ((Icc (2 : ℤ) K).filter fun j => ¬ f + j * d ∈ F).card ≤ h := (card_le_card fun j hj => by
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      have j1 := mem_Icc.1 j1
      have : j ≠ 2 := fun e => j2 (e ▸ h2)
      exact mem_filter.2 ⟨mem_Icc.2 (by omega), j2⟩).trans hh
    have e2 : ((Icc (2 : ℤ) K).filter fun j => f + j * d ∈ F).card ≤ ((Icc 2 (N + 1)).filter fun j => f + j * d ∈ F).card :=
      card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl k1))
    unfold cena
    omega
  have hNM : N + 1 ≤ M := by
    by_contra hcon
    have := okno M (by omega) (by omega) le_rfl
    omega
  have c2 := okno (N + 1) (by omega) le_rfl hNM
  have c3 : (h : ℤ) * 1 ≤ h * cena F f d N := mul_le_mul_of_nonneg_left c1 (by omega)
  rw [add_mul]; linarith

/-- Сразу для разностей на строке: дыр не больше h, тогда внутренних мест и μ вместе не больше (1+h)ℓ + d. -/
theorem kuski_h {E F U V : Finset ℤ} {a b f d ℓ μ M : ℤ} {h : ℕ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hf : f ∈ F)
    (hfd : f + d ∈ F) (hf2 : f + 2 * d ∈ F) (hh : ((Icc (3 : ℤ) M).filter fun j => f + j * d ∉ F).card ≤ h)
    (hμ : 0 ≤ μ) (hℓ : potStr E U V a b f + potStr E U V a b (f + d) + 4 * μ ≤ ℓ) (hM : ℓ + h + 2 ≤ M) :
    ((vnutr V a b f d).card : ℤ) + μ ≤ (1 + h) * ℓ + d := by
  have := kuski hN hd hf hfd hμ (q := 1) (by norm_num) (by omega) hℓ (cena_iz_dyr hf2 hh hM)
  linarith

/-! ## Суммы и столбцы -/

/-- Места внутренних кусков сумм на строке `f`: шагами 2d вправо до края `b` встречается место без суммы. -/
def vnutrSum (U : Finset ℤ) (a b f d : ℤ) : Finset ℤ :=
  (Icc a b).filter fun x => x + f ∈ U ∧ ∃ w ∈ Icc x b, (w - x) % (2 * d) = 0 ∧ w + f ∉ U

/-- Внутренние куски разностей на столбце `e`: вниз до края `c` встречается место без разности. -/
def vnutrStolbRaz (V : Finset ℤ) (c t e d : ℤ) : Finset ℤ :=
  (Icc c t).filter fun y => y - e ∈ V ∧ ∃ w ∈ Icc c y, (y - w) % (2 * d) = 0 ∧ w - e ∉ V

/-- Внутренние куски сумм на столбце `e`: вверх до края `t` встречается место без суммы. -/
def vnutrStolbSum (U : Finset ℤ) (c t e d : ℤ) : Finset ℤ :=
  (Icc c t).filter fun y => e + y ∈ U ∧ ∃ w ∈ Icc y t, (w - y) % (2 * d) = 0 ∧ e + w ∉ U

lemma potStr_otr (E U V : Finset ℤ) (a b y : ℤ) : potStr (otr E) V U (-b) (-a) y = potStr E U V a b y := by
  unfold potStr
  rw [otr_Icc, otr_sum]
  exact sum_congr rfl fun x _ => otr_otkl E U V y x

/-- Обмен осей: накрытие. -/
lemma nakryto_obmen {E F U V : Finset ℤ} (h : Nakryto E F U V) : Nakryto F E U (otr V) := fun y hy x hx => by
  rw [otr_mem, neg_sub, add_comm]; exact h x hx y hy

/-- Обмен осей: потери столбца становятся потерями строки. -/
lemma potStr_obmen (F U V : Finset ℤ) (c t e : ℤ) : potStr F U (otr V) c t e = potStolb F U V c t e := by
  unfold potStr potStolb otkl
  refine sum_congr rfl fun y _ => ?_
  rw [otr_ind, neg_sub, add_comm y e]

/-- **Лемма о кусках для сумм** (отражение столбцов). -/
theorem kuski_summy {E F U V : Finset ℤ} {a b f d p q ℓ μ : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hf : f ∈ F)
    (hfd : f + d ∈ F) (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hℓ : potStr E U V a b f + potStr E U V a b (f + d) + 4 * μ ≤ ℓ) (hρ : CenaDo F f d p q ℓ) :
    q * ((vnutrSum U a b f d).card + μ) ≤ p * ℓ + q * d := by
  have h1 := kuski (a := -b) (b := -a) (otr_nakryto hN) hd hf hfd hμ hq hqp (by rw [potStr_otr, potStr_otr]; exact hℓ) hρ
  have h2 : (vnutrSum U a b f d).card ≤ (vnutr U (-b) (-a) f d).card := by
    refine card_le_card_of_injOn (fun x => -x) (fun x hx => ?_) fun x _ y _ h => neg_injective h
    obtain ⟨x1, x2, w, x3, x4, x5⟩ := mem_filter.1 (mem_coe.1 hx)
    have x1 := mem_Icc.1 x1
    have x3 := mem_Icc.1 x3
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), by rwa [sub_neg_eq_add, add_comm]⟩,
      -w, mem_Icc.2 (by dsimp only; omega), by rwa [neg_sub_neg], by rwa [sub_neg_eq_add, add_comm]⟩)
  have h3 : q * (((vnutrSum U a b f d).card : ℤ) + μ) ≤ q * ((vnutr U (-b) (-a) f d).card + μ) :=
    mul_le_mul_of_nonneg_left (by omega) hq
  exact h3.trans h1

/-- **Лемма о кусках для разностей на столбце** `e` (обмен осей). Цена считается по столбцам. -/
theorem kuski_stolb_raz {E F U V : Finset ℤ} {c t e d p q ℓ μ : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (he : e ∈ E)
    (hed : e + d ∈ E) (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hℓ : potStolb F U V c t e + potStolb F U V c t (e + d) + 4 * μ ≤ ℓ) (hρ : CenaDo E e d p q ℓ) :
    q * ((vnutrStolbRaz V c t e d).card + μ) ≤ p * ℓ + q * d := by
  have h1 := kuski (a := c) (b := t) (nakryto_obmen hN) hd he hed hμ hq hqp
    (by rw [potStr_obmen, potStr_obmen]; exact hℓ) hρ
  have h2 : vnutr (otr V) c t e d = vnutrStolbRaz V c t e d := by
    ext y
    simp only [vnutr, mestaRaz, vnutrStolbRaz, mem_filter, otr_mem, neg_sub, and_assoc]
  rwa [h2] at h1

/-- **Лемма о кусках для сумм на столбце** `e`. -/
theorem kuski_stolb_sum {E F U V : Finset ℤ} {c t e d p q ℓ μ : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (he : e ∈ E)
    (hed : e + d ∈ E) (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hℓ : potStolb F U V c t e + potStolb F U V c t (e + d) + 4 * μ ≤ ℓ) (hρ : CenaDo E e d p q ℓ) :
    q * ((vnutrStolbSum U c t e d).card + μ) ≤ p * ℓ + q * d := by
  have h1 := kuski_summy (a := c) (b := t) (nakryto_obmen hN) hd he hed hμ hq hqp
    (by rw [potStr_obmen, potStr_obmen]; exact hℓ) hρ
  have h2 : vnutrSum U c t e d = vnutrStolbSum U c t e d := by
    ext y
    simp only [vnutrSum, vnutrStolbSum, mem_filter, add_comm e]
  rwa [h2] at h1

/-! ## Потери строк вместе с дырами и прямыми мимо -/

/-- Прямые, не задевающие край, стоят по 2. -/
private theorem mimo_po_dva (W : Finset ℤ) (h : ℤ → ℤ) (l r : ℤ) (h2 : ∀ s, h s ≤ 2) (h0 : ∀ s, s < l ∨ r < s → h s = 0) :
    2 * ((W.filter fun u => u < l ∨ r < u).card : ℤ) ≤ ∑ s ∈ W, (2 - h s) := by
  have e : 2 * ((W.filter fun u => u < l ∨ r < u).card : ℤ) = ∑ s ∈ W.filter fun u => u < l ∨ r < u, (2 - h s) := by
    rw [sum_congr rfl fun s hs => by rw [h0 s (mem_filter.1 hs).2], sum_const, nsmul_eq_mul]
    ring
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ => by linarith [h2 s]

/-- Сколько прямых идёт мимо прямоугольника [a,b]×[c,t]: суммы и разности. -/
def mimo (U V : Finset ℤ) (a b c t : ℤ) : ℤ :=
  ((U.filter fun u => u < a + c ∨ b + t < u).card : ℤ) + (V.filter fun v => v < c - b ∨ t - a < v).card

/-- Занятая строка, на которой крайний столбец `x` накрыт: потеря этого столбца. -/
def DyryStolbtsa (F U V : Finset ℤ) (x c t : ℤ) (D : Finset ℤ) : Prop :=
  ∀ y ∈ D, c < y ∧ y < t ∧ y ∉ F ∧ (x + y ∈ U ∨ y - x ∈ V)

/-- **Потери двух строк, дыры, прямые мимо.** У прямоугольника [a,b]×[c,t] потери нижней и верхней строки, дыры `Da`,
`Db` на столбцах `a` и `b` и удвоенное число прямых мимо вместе не больше 2g. -/
theorem poteri_s_dyrami {E F U V : Finset ℤ} {a b c t : ℤ} (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t)
    (hab : a < b) (hct : c < t) {Da Db : Finset ℤ} (ha : DyryStolbtsa F U V a c t Da) (hb : DyryStolbtsa F U V b c t Db) :
    potStr E U V a b c + potStr E U V a b t + Da.card + Db.card + 2 * mimo U V a b c t ≤ 2 * zapas E F U V := by
  have hr := kray_ravenstvo E F U V a b c t hE hF hab hct
  set R₁ := (Icc a b).image fun x => ((x, c) : ℤ × ℤ) with hR₁
  set R₂ := (Icc a b).image fun x => ((x, t) : ℤ × ℤ) with hR₂
  set L₁ := Da.image fun y => ((a, y) : ℤ × ℤ) with hL₁
  set L₂ := Db.image fun y => ((b, y) : ℤ × ℤ) with hL₂
  have d1 : Disjoint R₁ R₂ := disjoint_left.2 fun P h1 h2 => by
    obtain ⟨x, _, rfl⟩ := mem_image.1 h1
    obtain ⟨y, _, h⟩ := mem_image.1 h2
    exact hct.ne' (congrArg Prod.snd h)
  have d2 : Disjoint L₁ L₂ := disjoint_left.2 fun P h1 h2 => by
    obtain ⟨x, _, rfl⟩ := mem_image.1 h1
    obtain ⟨y, _, h⟩ := mem_image.1 h2
    exact hab.ne' (congrArg Prod.fst h)
  have vn : ∀ P ∈ L₁ ∪ L₂, c < P.2 ∧ P.2 < t ∧ (P.1 = a ∨ P.1 = b) ∧ 1 ≤ poterya E F U V P := fun P hP => by
    have ed : ∀ x y : ℤ, y ∉ F → (x + y ∈ U ∨ y - x ∈ V) → 1 ≤ poterya E F U V (x, y) := fun x y h1 h2 => by
      have h0 : ind F y = 0 := ite_eq_right h1
      simp only [poterya, h0, mul_zero, sub_zero]
      unfold ind
      rcases h2 with h | h <;> simp only [h, ite_true] <;> split_ifs <;> norm_num
    rcases mem_union.1 hP with h | h <;> obtain ⟨y, hy, rfl⟩ := mem_image.1 h
    · obtain ⟨y1, y2, y3, y4⟩ := ha y hy
      exact ⟨y1, y2, Or.inl rfl, ed a y y3 y4⟩
    · obtain ⟨y1, y2, y3, y4⟩ := hb y hy
      exact ⟨y1, y2, Or.inr rfl, ed b y y3 y4⟩
  have d3 : Disjoint (R₁ ∪ R₂) (L₁ ∪ L₂) := disjoint_left.2 fun P h1 h2 => by
    obtain ⟨y1, y2, _⟩ := vn P h2
    rcases mem_union.1 h1 with h | h <;> obtain ⟨x, _, rfl⟩ := mem_image.1 h <;> dsimp only at y1 y2 <;> omega
  have hs : (R₁ ∪ R₂) ∪ (L₁ ∪ L₂) ⊆ granitsa a b c t := fun P hP => by
    rw [granitsa, mem_filter, mem_product, mem_Icc, mem_Icc]
    rcases mem_union.1 hP with hP | hP
    · rcases mem_union.1 hP with h | h <;> obtain ⟨x, hx, rfl⟩ := mem_image.1 h <;> have := mem_Icc.1 hx
      · exact ⟨⟨this, le_rfl, hct.le⟩, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨⟨this, hct.le, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩
    · obtain ⟨y1, y2, y3, _⟩ := vn P hP
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have h1 := sum_le_sum_of_subset_of_nonneg hs fun P _ _ => poterya_neotr hN P
  rw [sum_union d3, sum_union d1, sum_image fun x _ y _ h => congrArg Prod.fst h,
    sum_image fun x _ y _ h => congrArg Prod.fst h] at h1
  have e1 : ∑ x ∈ Icc a b, poterya E F U V (x, c) = potStr E U V a b c := sum_congr rfl fun x _ => poterya_stroka hF.levyj x
  have e2 : ∑ x ∈ Icc a b, poterya E F U V (x, t) = potStr E U V a b t := sum_congr rfl fun x _ => poterya_stroka hF.pravyj x
  have h2 : ((Da.card : ℤ) + Db.card) ≤ ∑ P ∈ L₁ ∪ L₂, poterya E F U V P := by
    have := sum_le_sum fun P hP => (vn P hP).2.2.2
    rw [sum_const, nsmul_eq_mul, mul_one, card_union_of_disjoint d2, hL₁, hL₂,
      card_image_of_injective _ fun x y h => congrArg Prod.snd h,
      card_image_of_injective _ fun x y h => congrArg Prod.snd h] at this
    push_cast at this
    exact this
  have pS := fun s => (popadaniya a b c t s hab hct).1
  have pD := fun s => (popadaniya a b c t s hab hct).2
  have hU := mimo_po_dva U (popadS a b c t) (a + c) (b + t) (fun s => by rw [pS]; split_ifs <;> norm_num)
    fun s hs => by rw [pS, ite_eq_left hs]
  have hV := mimo_po_dva V (popadD a b c t) (c - b) (t - a) (fun s => by rw [pD]; split_ifs <;> norm_num)
    fun s hs => by rw [pD, ite_eq_left hs]
  unfold mimo
  linarith

/-- Строки ниже `f` убраны: осталось накрытие с нижней строкой `f`. -/
lemma bez_nizhnih {E F U V : Finset ℤ} {c t f : ℤ} (hN : Nakryto E F U V) (hF : Kraya F c t) (hf : f ∈ F) :
    Nakryto E (F.filter (f ≤ ·)) U V ∧ Kraya (F.filter (f ≤ ·)) f t :=
  ⟨fun x hx y hy => hN x hx y (mem_filter.1 hy).1, mem_filter.2 ⟨hf, le_rfl⟩,
    mem_filter.2 ⟨hF.pravyj, (hF.mezhdu f hf).2⟩, fun y hy => ⟨(mem_filter.1 hy).2, (hF.mezhdu y (mem_filter.1 hy).1).2⟩⟩

/-- **Потери строки `f`**, ниже которой i свободных строк, вместе с дырами выше неё на столбцах `a`, `b` и удвоенным
числом прямых мимо [a,b]×[f,t] не больше 2(g+i). Это (2) из текста с добавлениями. -/
theorem poteri_stroki {E F U V : Finset ℤ} {a b c t f : ℤ} (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t)
    (hab : a < b) (hf : f ∈ F) (hft : f < t) {Da Db : Finset ℤ} (ha : DyryStolbtsa F U V a f t Da)
    (hb : DyryStolbtsa F U V b f t Db) :
    potStr E U V a b f + Da.card + Db.card + 2 * mimo U V a b f t ≤ 2 * (zapas E F U V + (F.filter (· < f)).card) := by
  obtain ⟨hN', hF'⟩ := bez_nizhnih hN hF hf
  have pere : ∀ {x : ℤ} {D : Finset ℤ}, DyryStolbtsa F U V x f t D → DyryStolbtsa (F.filter (f ≤ ·)) U V x f t D :=
    fun h y hy => ⟨(h y hy).1, (h y hy).2.1, fun r => (h y hy).2.2.1 (mem_filter.1 r).1, (h y hy).2.2.2⟩
  have h1 := poteri_s_dyrami hN' hE hF' hab hft (pere ha) (pere hb)
  rw [zapas_bez_nizhnih] at h1
  have h2 : 0 ≤ potStr E U V a b t := sum_nonneg fun x _ => by
    rw [← poterya_stroka hF.pravyj]; exact poterya_neotr hN _
  linarith

/-- **Две строки сразу, в виде, нужном для `kuski`.** Ниже `f` ровно i свободных строк, ниже `f+d` ровно i'. Потери обеих
строк, дыры выше `f+d` (каждая считается дважды) и учетверённое число прямых мимо [a,b]×[f,t] не больше 4g+2i+2i'. -/
theorem poteri_dvuh_strok {E F U V : Finset ℤ} {a b c t f d : ℤ} (hN : Nakryto E F U V) (hE : Kraya E a b)
    (hF : Kraya F c t) (hab : a < b) (hd : 1 ≤ d) (hf : f ∈ F) (hfd : f + d ∈ F) (hft : f + d < t) {Da Db : Finset ℤ}
    (ha : DyryStolbtsa F U V a (f + d) t Da) (hb : DyryStolbtsa F U V b (f + d) t Db) :
    potStr E U V a b f + potStr E U V a b (f + d) + 2 * Da.card + 2 * Db.card + 4 * mimo U V a b f t
      ≤ 4 * zapas E F U V + 2 * (F.filter (· < f)).card + 2 * (F.filter (· < f + d)).card := by
  have nizhe : ∀ {x : ℤ} {D : Finset ℤ}, DyryStolbtsa F U V x (f + d) t D → DyryStolbtsa F U V x f t D := fun h y hy =>
    ⟨by have := (h y hy).1; omega, (h y hy).2⟩
  have h1 := poteri_stroki hN hE hF hab hf (by omega) (nizhe ha) (nizhe hb)
  have h2 := poteri_stroki hN hE hF hab hfd hft ha hb
  have h3 : mimo U V a b f t ≤ mimo U V a b (f + d) t := by
    unfold mimo
    exact add_le_add (Int.ofNat_le.2 (card_le_card fun u hu => by
      have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, by omega⟩)) (Int.ofNat_le.2 (card_le_card fun u hu => by
      have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, by omega⟩))
  linarith

/-! ## Мест с разностями и с суммами много -/

/-- **(4) текста.** Ниже свободной строки `f` ровно i свободных строк. На ней не меньше k - 4,5 - 1,5i мест с разностью и
не меньше стольких же с суммой. Достаточно размеров: столбцов и строк не меньше 2k, сумм и разностей не больше 2k+1. -/
theorem mest_ne_menshe {k : ℕ} {E F U V : Finset ℤ} {a b c t f : ℤ} (hN : Nakryto E F U V) (hE : Kraya E a b)
    (hF : Kraya F c t) (hf : f ∈ F) (h1 : 2 * k ≤ E.card) (h2 : 2 * k ≤ F.card) (h3 : U.card ≤ 2 * k + 1)
    (h4 : V.card ≤ 2 * k + 1) :
    2 * (k : ℤ) - 9 - 3 * (F.filter (· < f)).card ≤ 2 * (mestaRaz V a b f).card ∧
    2 * (k : ℤ) - 9 - 3 * (F.filter (· < f)).card ≤ 2 * ((Icc a b).filter fun x => x + f ∈ U).card := by
  obtain ⟨hN', hF'⟩ := bez_nizhnih hN hF hf
  have hz := zapas_bez_nizhnih E F U V f
  have hi : (F.filter (· < f)).card + (F.filter (f ≤ ·)).card = F.card := by
    have := card_filter_add_card_filter_not (s := F) (· < f)
    simpa only [not_lt] using this
  have n1 : E.card ≤ (U.filter (· ≤ f + b)).card + (mestaRaz V a b f).card := by
    rw [← card_image_of_injective (U.filter (· ≤ f + b)) (sub_left_injective (b := f))]
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    have h6 := hE.mezhdu x hx
    rcases hN x hx f hf with h | h
    · exact mem_union_left _ (mem_image.2 ⟨x + f, mem_filter.2 ⟨h, by omega⟩, by ring⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 h6, h⟩)
  have n2 : E.card ≤ (V.filter (· ≤ f - a)).card + ((Icc a b).filter fun x => x + f ∈ U).card := by
    rw [← card_image_of_injective (V.filter (· ≤ f - a)) (sub_right_injective (b := f))]
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    have h6 := hE.mezhdu x hx
    rcases hN x hx f hf with h | h
    · exact mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 h6, h⟩)
    · exact mem_union_left _ (mem_image.2 ⟨f - x, mem_filter.2 ⟨h, by omega⟩, by ring⟩)
  obtain ⟨p1, p2⟩ := lemma_polovina_sil E (F.filter (f ≤ ·)) U V a b f t hN' hE hF'
  rw [hz] at p1 p2
  unfold zapas at p1 p2
  rcases le_or_gt (b - a) (t - f) with h | h
  · have q := p1 h
    constructor <;> omega
  · have q := p2 h
    constructor <;> omega

/-! ## То же для столбцов -/

/-- Занятый столбец, на котором крайняя строка `y` накрыта: потеря этой строки. -/
def DyryStroki (E U V : Finset ℤ) (y a b : ℤ) (D : Finset ℤ) : Prop :=
  ∀ x ∈ D, a < x ∧ x < b ∧ x ∉ E ∧ (x + y ∈ U ∨ y - x ∈ V)

/-- Потери столбца `e`, левее которого i свободных столбцов, вместе с дырами правее него на строках `c` и `t` и удвоенным
числом прямых мимо [e,b]×[c,t] не больше 2(g+i). -/
theorem poteri_stolbtsa {E F U V : Finset ℤ} {a b c t e : ℤ} (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t)
    (hct : c < t) (he : e ∈ E) (heb : e < b) {Dc Dt : Finset ℤ} (hc : DyryStroki E U V c e b Dc)
    (ht : DyryStroki E U V t e b Dt) :
    potStolb F U V c t e + Dc.card + Dt.card + 2 * mimo U V e b c t ≤ 2 * (zapas E F U V + (E.filter (· < e)).card) := by
  have pere : ∀ {y : ℤ} {D : Finset ℤ}, DyryStroki E U V y e b D → DyryStolbtsa E U (otr V) y e b D := fun h x hx =>
    ⟨(h x hx).1, (h x hx).2.1, (h x hx).2.2.1, by rw [otr_mem, neg_sub, add_comm]; exact (h x hx).2.2.2⟩
  have h1 := poteri_stroki (nakryto_obmen hN) hF hE hct he heb (pere hc) (pere ht)
  have h2 : mimo U (otr V) c t e b = mimo U V e b c t := by
    have : (otr V).filter (fun v => v < e - t ∨ b - c < v) = otr (V.filter fun v => v < c - b ∨ t - e < v) := by
      ext v; simp only [mem_filter, otr_mem]
      exact and_congr_right fun _ => by omega
    unfold mimo
    rw [this, otr_card, add_comm c e, add_comm t b]
  have h3 : zapas F E U (otr V) = zapas E F U V := by unfold zapas; rw [otr_card]; ring
  rw [potStr_obmen, h2, h3] at h1
  exact h1

/-- Два столбца сразу: то же, что `poteri_dvuh_strok`, для `kuski_stolb_raz` и `kuski_stolb_sum`. -/
theorem poteri_dvuh_stolbtsov {E F U V : Finset ℤ} {a b c t e d : ℤ} (hN : Nakryto E F U V) (hE : Kraya E a b)
    (hF : Kraya F c t) (hct : c < t) (hd : 1 ≤ d) (he : e ∈ E) (hed : e + d ∈ E) (heb : e + d < b) {Dc Dt : Finset ℤ}
    (hc : DyryStroki E U V c (e + d) b Dc) (ht : DyryStroki E U V t (e + d) b Dt) :
    potStolb F U V c t e + potStolb F U V c t (e + d) + 2 * Dc.card + 2 * Dt.card + 4 * mimo U V e b c t
      ≤ 4 * zapas E F U V + 2 * (E.filter (· < e)).card + 2 * (E.filter (· < e + d)).card := by
  have levee : ∀ {y : ℤ} {D : Finset ℤ}, DyryStroki E U V y (e + d) b D → DyryStroki E U V y e b D := fun h x hx =>
    ⟨by have := (h x hx).1; omega, (h x hx).2⟩
  have h1 := poteri_stolbtsa hN hE hF hct he (by omega) (levee hc) (levee ht)
  have h2 := poteri_stolbtsa hN hE hF hct hed heb hc ht
  have h3 : mimo U V e b c t ≤ mimo U V (e + d) b c t := by
    unfold mimo
    exact add_le_add (Int.ofNat_le.2 (card_le_card fun u hu => by
      have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, by omega⟩)) (Int.ofNat_le.2 (card_le_card fun u hu => by
      have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, by omega⟩))
  linarith

/-- (4) для столбцов: левее свободного столбца `e` ровно i свободных, тогда на нём не меньше k - 4,5 - 1,5i мест с
разностью и столько же с суммой. -/
theorem mest_ne_menshe_stolb {k : ℕ} {E F U V : Finset ℤ} {a b c t e : ℤ} (hN : Nakryto E F U V) (hE : Kraya E a b)
    (hF : Kraya F c t) (he : e ∈ E) (h1 : 2 * k ≤ E.card) (h2 : 2 * k ≤ F.card) (h3 : U.card ≤ 2 * k + 1)
    (h4 : V.card ≤ 2 * k + 1) :
    2 * (k : ℤ) - 9 - 3 * (E.filter (· < e)).card ≤ 2 * ((Icc c t).filter fun y => y - e ∈ V).card ∧
    2 * (k : ℤ) - 9 - 3 * (E.filter (· < e)).card ≤ 2 * ((Icc c t).filter fun y => e + y ∈ U).card := by
  have h := mest_ne_menshe (nakryto_obmen hN) hF hE he h2 h1 h3 (by rwa [otr_card])
  have e1 : mestaRaz (otr V) c t e = (Icc c t).filter fun y => y - e ∈ V := by
    ext y; simp only [mestaRaz, mem_filter, otr_mem, neg_sub]
  simp only [e1, add_comm _ e] at h
  exact h

/-! ## Первая тройка -/

/-- **Первая тройка.** Среди строк с номерами s, ..., M (строка с номером j это c+jd) дыр не больше h и s + 3h + 2 ≤ M.
Тогда есть три свободные подряд j₀, j₀+1, j₀+2, до которых свободных не больше двух на каждую дыру. -/
theorem pervaya_trojka {F : Finset ℤ} {c d M : ℤ} (h : ℕ) : ∀ s : ℤ,
    ((Icc s M).filter fun j => c + j * d ∉ F).card ≤ h → s + 3 * h + 2 ≤ M →
    ∃ j₀, s ≤ j₀ ∧ j₀ + 2 ≤ M ∧ c + j₀ * d ∈ F ∧ c + (j₀ + 1) * d ∈ F ∧ c + (j₀ + 2) * d ∈ F ∧
      ((Ico s j₀).filter fun j => c + j * d ∈ F).card ≤ 2 * ((Ico s j₀).filter fun j => c + j * d ∉ F).card := by
  induction h with
  | zero =>
    intro s h1 h2
    have vse : ∀ j, s ≤ j → j ≤ M → c + j * d ∈ F := fun j j0 j1 => by
      by_contra hc
      have : 0 < ((Icc s M).filter fun j => c + j * d ∉ F).card := card_pos.2 ⟨j, mem_filter.2 ⟨mem_Icc.2 ⟨j0, j1⟩, hc⟩⟩
      omega
    exact ⟨s, le_rfl, by omega, vse _ le_rfl (by omega), vse _ (by omega) (by omega), vse _ (by omega) (by omega), by simp⟩
  | succ h ih =>
    intro s h1 h2
    by_cases hc : c + s * d ∈ F ∧ c + (s + 1) * d ∈ F ∧ c + (s + 2) * d ∈ F
    · exact ⟨s, le_rfl, by push_cast at h2; omega, hc.1, hc.2.1, hc.2.2, by simp⟩
    -- дыра z среди первых трёх: дальше начинаем с z+1
    obtain ⟨z, z0, z1, z2⟩ : ∃ z, s ≤ z ∧ z ≤ s + 2 ∧ c + z * d ∉ F := by
      by_contra hz
      push Not at hz
      exact hc ⟨hz s le_rfl (by omega), hz _ (by omega) (by omega), hz _ (by omega) le_rfl⟩
    push_cast at h2
    obtain ⟨j₀, a1, a2, a3, a4, a5, a6⟩ := ih (z + 1) (by
      have : ((Icc (z + 1) M).filter fun j => c + j * d ∉ F).card < ((Icc s M).filter fun j => c + j * d ∉ F).card :=
        card_lt_card ⟨filter_subset_filter _ (Icc_subset_Icc (by omega) le_rfl), fun hh => by
          have := (mem_Icc.1 (mem_filter.1 (hh (mem_filter.2 ⟨mem_Icc.2 ⟨z0, by omega⟩, z2⟩))).1).1
          omega⟩
      omega) (by omega)
    refine ⟨j₀, by omega, a2, a3, a4, a5, ?_⟩
    have e1 : ((Ico s j₀).filter fun j => c + j * d ∈ F).card ≤ 2 + ((Ico (z + 1) j₀).filter fun j => c + j * d ∈ F).card := by
      refine (card_le_card (t := Ico s z ∪ (Ico (z + 1) j₀).filter fun j => c + j * d ∈ F) fun j hj => ?_).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (by rw [Int.card_Ico]; omega) _))
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      have j1 := mem_Ico.1 j1
      have : j ≠ z := fun e => z2 (e ▸ j2)
      rw [mem_union, mem_filter, mem_Ico, mem_Ico]
      rcases lt_or_ge j z with r | r
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, j2⟩
    have e2 : 1 + ((Ico (z + 1) j₀).filter fun j => c + j * d ∉ F).card ≤ ((Ico s j₀).filter fun j => c + j * d ∉ F).card := by
      have : insert z ((Ico (z + 1) j₀).filter fun j => c + j * d ∉ F) ⊆ (Ico s j₀).filter fun j => c + j * d ∉ F := fun j hj => by
        rcases mem_insert.1 hj with r | r
        · exact r ▸ mem_filter.2 ⟨mem_Ico.2 (by omega), z2⟩
        · obtain ⟨j1, j2⟩ := mem_filter.1 r
          have j1 := mem_Ico.1 j1
          exact mem_filter.2 ⟨mem_Ico.2 (by omega), j2⟩
      have := card_le_card this
      rw [card_insert_of_notMem (by simp)] at this
      omega
    omega

end Granica.Porog
