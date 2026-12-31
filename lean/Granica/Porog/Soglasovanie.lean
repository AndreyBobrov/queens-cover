import Granica.Porog.Osnova13
import Mathlib.Tactic

/-! # Лемма 2 (`pochti.md`): согласование четырёх краёв

Одна общая лемма об одной линии (`liniya`) применяется к строкам c, t и столбцам a, b. -/

namespace Granica.Porog

open Finset

private lemma sg_ind_ge (A : Finset ℤ) (u : ℤ) : 0 ≤ ind A u := by unfold ind; split_ifs <;> simp

private lemma sg_ind_1 {A : Finset ℤ} {u : ℤ} (h : u ∈ A) : ind A u = 1 := by simp [ind, h]

private lemma sg_ind_0 {A : Finset ℤ} {u : ℤ} (h : u ∉ A) : ind A u = 0 := by simp [ind, h]

/-- Чисел p, p + 2, ..., q ровно (q - p)/2 + 1. -/
private lemma sg_schet (p q : ℤ) (hpq : (q - p) % 2 = 0) (hle : p ≤ q + 2) :
    2 * (((Icc p q).filter fun x => (x - p) % 2 = 0).card : ℤ) = q - p + 2 := by
  have h1 : ((Icc p q).filter fun x => (x - p) % 2 = 0) = (Icc 0 ((q - p) / 2)).image fun i : ℤ => p + 2 * i := by
    ext x
    simp only [mem_filter, mem_image, mem_Icc]
    constructor
    · intro h
      exact ⟨(x - p) / 2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [h1, card_image_of_injective _ (fun i j hij => by simpa using hij), Int.card_Icc]
  omega

/-- Сумма единиц по местам. -/
private lemma sg_summa (X A : Finset ℤ) (h : A ⊆ X) : ∑ x ∈ X, ind A x = A.card := by
  simp only [ind, sum_boole]
  rw [filter_mem_eq_inter, inter_eq_right.2 h]

/-- **Одна линия.** Места [a, b], занятые места `E`; числа f x покрывают все места чётности ε от `p` до `b`,
числа g x от `a` до `q`. Разность между числом накрытых кусками мест и числом занятых не больше потерь `L` и не
меньше минус числа лишних. -/
private lemma liniya {E P Q M M' : Finset ℤ} {a b ε p q L : ℤ} {f g w : ℤ → ℤ}
    (hE : ∀ x ∈ E, a ≤ x ∧ x ≤ b) (hf : Function.Injective f) (hg : Function.Injective g)
    (hw : ∀ x, w x = ind P (f x) + ind Q (g x) - ind E x)
    (h0 : ∀ x, 0 ≤ w x) (hL : ∑ x ∈ Icc a b, w x ≤ L)
    (hpε : p % 2 = ε) (hqε : q % 2 = ε) (hp : a ≤ p) (hp' : p ≤ b + 1) (hq : a ≤ q + 1) (hq' : q ≤ b)
    (h1 : ∀ x, p ≤ x → x ≤ b → x % 2 = ε → f x ∈ P)
    (h2 : ∀ x, a ≤ x → x ≤ q → x % 2 = ε → g x ∈ Q)
    (h3 : ∀ x ∈ E, x % 2 = ε → x < p → q < x → f x ∈ M ∨ g x ∈ M') :
    (b - p + 2 - (b - p) % 2) + (q - a + 2 - (q - a) % 2) - 2 * ((E.filter fun x => x % 2 = ε).card : ℤ) ≤ 2 * L ∧
    -2 * ((M.card : ℤ) + M'.card) ≤
      (b - p + 2 - (b - p) % 2) + (q - a + 2 - (q - a) % 2) - 2 * ((E.filter fun x => x % 2 = ε).card : ℤ) := by
  set X := (Icc a b).filter fun x => x % 2 = ε with hX
  set E' := E.filter fun x => x % 2 = ε with hE'
  -- места двух кусков
  set A := (Icc p (b - (b - p) % 2)).filter fun x => (x - p) % 2 = 0 with hA
  set B := (Icc (a + (q - a) % 2) q).filter fun x => (x - (a + (q - a) % 2)) % 2 = 0 with hB
  have cA := sg_schet p (b - (b - p) % 2) (by omega) (by omega)
  have cB := sg_schet (a + (q - a) % 2) q (by omega) (by omega)
  rw [← hA] at cA
  rw [← hB] at cB
  have mA : ∀ x, x ∈ A ↔ p ≤ x ∧ x ≤ b ∧ x % 2 = ε := by
    intro x; rw [hA, mem_filter, mem_Icc]; omega
  have mB : ∀ x, x ∈ B ↔ a ≤ x ∧ x ≤ q ∧ x % 2 = ε := by
    intro x; rw [hB, mem_filter, mem_Icc]; omega
  have mX : ∀ x, x ∈ X ↔ a ≤ x ∧ x ≤ b ∧ x % 2 = ε := by
    intro x; rw [hX, mem_filter, mem_Icc]; omega
  have sA : A ⊆ X := fun x hx => by rw [mA] at hx; rw [mX]; omega
  have sB : B ⊆ X := fun x hx => by rw [mB] at hx; rw [mX]; omega
  have sE : E' ⊆ X := fun x hx => by
    obtain ⟨g1, g2⟩ := mem_filter.1 hx
    have := hE x g1
    rw [mX]; omega
  constructor
  · -- потери
    have g1 : ∑ x ∈ X, (ind A x + ind B x - ind E' x) ≤ ∑ x ∈ X, w x := by
      refine sum_le_sum fun x hx => ?_
      have hx' := (mX x).1 hx
      have e1 : ind E' x = ind E x := by
        unfold ind; simp only [hE', mem_filter, hx'.2.2, and_true]
      have e2 : ind A x ≤ ind P (f x) := by
        by_cases h : x ∈ A
        · have h' := (mA x).1 h
          rw [sg_ind_1 h, sg_ind_1 (h1 x h'.1 h'.2.1 h'.2.2)]
        · rw [sg_ind_0 h]; exact sg_ind_ge _ _
      have e3 : ind B x ≤ ind Q (g x) := by
        by_cases h : x ∈ B
        · have h' := (mB x).1 h
          rw [sg_ind_1 h, sg_ind_1 (h2 x h'.1 h'.2.1 h'.2.2)]
        · rw [sg_ind_0 h]; exact sg_ind_ge _ _
      rw [hw, e1]; omega
    have g2 : ∑ x ∈ X, w x ≤ ∑ x ∈ Icc a b, w x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => h0 x
    rw [sum_sub_distrib, sum_add_distrib, sg_summa X A sA, sg_summa X B sB, sg_summa X E' sE] at g1
    omega
  · -- лишние
    have g1 : E' ⊆ (A ∪ B) ∪ ((E'.filter fun x => f x ∈ M) ∪ (E'.filter fun x => g x ∈ M')) := by
      intro x hx
      obtain ⟨k1, k2⟩ := mem_filter.1 hx
      have k3 := hE x k1
      simp only [mem_union, mA, mB, mem_filter]
      by_cases k4 : p ≤ x
      · left; left; omega
      by_cases k5 : x ≤ q
      · left; right; omega
      right
      rcases h3 x k1 k2 (by omega) (by omega) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    have g2 : (E'.filter fun x => f x ∈ M).card ≤ M.card :=
      card_le_card_of_injOn f (fun x hx => (mem_filter.1 hx).2) hf.injOn
    have g3 : (E'.filter fun x => g x ∈ M').card ≤ M'.card :=
      card_le_card_of_injOn g (fun x hx => (mem_filter.1 hx).2) hg.injOn
    have g4 := (card_le_card g1).trans (card_union_le _ _)
    have g5 := card_union_le A B
    have g6 := card_union_le (E'.filter fun x => f x ∈ M) (E'.filter fun x => g x ∈ M')
    omega

/-- Лишние одной чётности. -/
private def sgLish (U : Finset ℤ) (s t : ℤ → ℤ) (π : ℤ) : Finset ℤ := (lishnie U s t).filter fun u => u % 2 = π

private lemma sgLish_mem {U : Finset ℤ} {s t : ℤ → ℤ} {π u : ℤ} (hu : u ∈ U) (hπ : u % 2 = π)
    (h : u < s π ∨ t π < u) : u ∈ sgLish U s t π := by
  simp only [sgLish, lishnie, mem_filter, hπ]
  exact ⟨⟨hu, h⟩, trivial⟩

private lemma sgLish_sum (U : Finset ℤ) (s t : ℤ → ℤ) :
    ((sgLish U s t 0).card : ℤ) + (sgLish U s t 1).card ≤ (lishnie U s t).card := by
  have hd : Disjoint (sgLish U s t 0) (sgLish U s t 1) := by
    rw [disjoint_left]
    intro u h1 h2
    have h3 := (mem_filter.1 h1).2
    have h4 := (mem_filter.1 h2).2
    omega
  have : (sgLish U s t 0 ∪ sgLish U s t 1).card ≤ (lishnie U s t).card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint hd] at this
  exact_mod_cast this

/-- Две противоположные стороны: сложение восьми неравенств. `S π` сумма (или разность) удвоенных середин, `E₀`,
`E₁` числа занятых мест двух чётностей, `M₀`, `M₁` лишние. -/
private lemma para {y z a b E₀ E₁ e La Lb M₀ M₁ : ℤ} {p q p' q' : ℤ → ℤ} {n : ℤ → ℤ}
    (hn0 : n 0 = E₀) (hn1 : n 1 = E₁) (he : |E₀ - E₁| ≤ e)
    (h : ∀ π, π = 0 ∨ π = 1 → p π % 2 = (π + y) % 2 ∧ q π % 2 = (π + y) % 2 ∧
      p' π % 2 = (π + z) % 2 ∧ q' π % 2 = (π + z) % 2)
    (h1 : ∀ π, π = 0 ∨ π = 1 → (b - p π + 2 - (b - p π) % 2) + (q π - a + 2 - (q π - a) % 2)
      - 2 * n ((π + y) % 2) ≤ 2 * La)
    (h2 : ∀ π, π = 0 ∨ π = 1 → (b - p' π + 2 - (b - p' π) % 2) + (q' π - a + 2 - (q' π - a) % 2)
      - 2 * n ((π + z) % 2) ≤ 2 * Lb)
    (h3 : ∀ π, π = 0 ∨ π = 1 → -2 * (if π = 0 then M₀ else M₁) ≤
      (b - p π + 2 - (b - p π) % 2) + (q π - a + 2 - (q π - a) % 2) - 2 * n ((π + y) % 2))
    (h4 : ∀ π, π = 0 ∨ π = 1 → -2 * (if π = 0 then M₀ else M₁) ≤
      (b - p' π + 2 - (b - p' π) % 2) + (q' π - a + 2 - (q' π - a) % 2) - 2 * n ((π + z) % 2)) :
    |((p 0 - q 0) - (p' 0 - q' 0)) - ((p 1 - q 1) - (p' 1 - q' 1))| ≤
      4 * e + 4 + 2 * (La + Lb) + 2 * (M₀ + M₁) := by
  have z0 : (0 : ℤ) = 0 ∨ (0 : ℤ) = 1 := Or.inl rfl
  have z1 : (1 : ℤ) = 0 ∨ (1 : ℤ) = 1 := Or.inr rfl
  have a0 := h 0 z0
  have a1 := h 1 z1
  have b0 := h1 0 z0
  have b1 := h1 1 z1
  have c0 := h2 0 z0
  have c1 := h2 1 z1
  have d0 := h3 0 z0
  have d1 := h3 1 z1
  have f0 := h4 0 z0
  have f1 := h4 1 z1
  simp only [ite_true, one_ne_zero, ite_false] at d0 d1 f0 f1
  rw [abs_le] at he ⊢
  rcases Int.emod_two_eq_zero_or_one y with hy | hy <;> rcases Int.emod_two_eq_zero_or_one z with hz | hz
  · rw [show (0 + y) % 2 = 0 by omega] at *
    rw [show (1 + y) % 2 = 1 by omega] at *
    rw [show (0 + z) % 2 = 0 by omega] at *
    rw [show (1 + z) % 2 = 1 by omega] at *
    rw [hn0] at *
    rw [hn1] at *
    omega
  · rw [show (0 + y) % 2 = 0 by omega] at *
    rw [show (1 + y) % 2 = 1 by omega] at *
    rw [show (0 + z) % 2 = 1 by omega] at *
    rw [show (1 + z) % 2 = 0 by omega] at *
    rw [hn0] at *
    rw [hn1] at *
    omega
  · rw [show (0 + y) % 2 = 1 by omega] at *
    rw [show (1 + y) % 2 = 0 by omega] at *
    rw [show (0 + z) % 2 = 0 by omega] at *
    rw [show (1 + z) % 2 = 1 by omega] at *
    rw [hn0] at *
    rw [hn1] at *
    omega
  · rw [show (0 + y) % 2 = 1 by omega] at *
    rw [show (1 + y) % 2 = 0 by omega] at *
    rw [show (0 + z) % 2 = 1 by omega] at *
    rw [show (1 + z) % 2 = 0 by omega] at *
    rw [hn0] at *
    rw [hn1] at *
    omega

/-- **Лемма 2**: согласование четырёх краёв. -/
theorem lemma_soglasovanie : LemmaSoglasovanie := by
  intro E F U V a b c t e₁ e₂ N₁ N₂ L₁ L₂ s₁ t₁ s₂ t₂ hN hE hF hab hct hW he₁ he₂ hL₁ hL₂ kU kV hN₁ hN₂
  -- потери неотрицательны
  have hr : ∀ y ∈ F, ∀ x, 0 ≤ ind U (x + y) + ind V (y - x) - ind E x := by
    intro y hy x
    have g1 := sg_ind_ge U (x + y)
    have g2 := sg_ind_ge V (y - x)
    by_cases hx : x ∈ E
    · rw [sg_ind_1 hx]
      rcases hN x hx y hy with h | h
      · rw [sg_ind_1 h]; omega
      · rw [sg_ind_1 h]; omega
    · rw [sg_ind_0 hx]; omega
  have hs : ∀ x ∈ E, ∀ y, 0 ≤ ind U (x + y) + ind V (y - x) - ind F y := by
    intro x hx y
    have g1 := sg_ind_ge U (x + y)
    have g2 := sg_ind_ge V (y - x)
    by_cases hy : y ∈ F
    · rw [sg_ind_1 hy]
      rcases hN x hx y hy with h | h
      · rw [sg_ind_1 h]; omega
      · rw [sg_ind_1 h]; omega
    · rw [sg_ind_0 hy]; omega
  -- числа из кусков
  have inU : ∀ π, π = 0 ∨ π = 1 → ∀ u, u % 2 = π → s₁ π ≤ u → u ≤ t₁ π → u ∈ U := by
    intro π _ u hu h1 h2
    exact kU.polno u (by rw [hu]; exact h1) (by rw [hu]; exact h2)
  have inV : ∀ π, π = 0 ∨ π = 1 → ∀ v, v % 2 = π → s₂ π ≤ v → v ≤ t₂ π → v ∈ V := by
    intro π _ v hv h1 h2
    exact kV.polno v (by rw [hv]; exact h1) (by rw [hv]; exact h2)
  -- концы кусков
  have hk : ∀ π, π = 0 ∨ π = 1 → (s₁ π % 2 = π ∧ t₁ π % 2 = π ∧ s₂ π % 2 = π ∧ t₂ π % 2 = π) ∧
      (a + c ≤ s₁ π ∧ s₁ π ≤ a + t + 1 ∧ b + c - 1 ≤ t₁ π ∧ t₁ π ≤ b + t) ∧
      (c - b ≤ s₂ π ∧ s₂ π ≤ t - b + 1 ∧ c - a - 1 ≤ t₂ π ∧ t₂ π ≤ t - a) := fun π hπ =>
    ⟨⟨kU.chS π hπ, kU.chT π hπ, kV.chS π hπ, kV.chT π hπ⟩, ⟨kU.lev π hπ, kU.nach π hπ, kU.kon π hπ, kU.prav π hπ⟩,
      ⟨kV.lev π hπ, kV.nach π hπ, kV.kon π hπ, kV.prav π hπ⟩⟩
  -- четыре стороны
  have rc : ∀ π : ℤ, π = 0 ∨ π = 1 → _ := fun π hπ => by
    obtain ⟨⟨q1, q2, q3, q4⟩, ⟨q5, q6, q7, q8⟩, ⟨q9, q10, q11, q12⟩⟩ := hk π hπ
    exact liniya (E := E) (P := U) (Q := V) (M := sgLish U s₁ t₁ π) (M' := sgLish V s₂ t₂ π) (a := a) (b := b)
      (ε := (π + c) % 2) (p := s₁ π - c) (q := c - s₂ π) (L := potStr E U V a b c) (f := fun x => x + c)
      (g := fun x => c - x) (w := fun x => ind U (x + c) + ind V (c - x) - ind E x)
      hE.mezhdu (fun i j hij => by simpa using hij) (fun i j hij => by simpa using hij) (fun _ => rfl)
      (hr c hF.levyj) (le_of_eq rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun x h1 h2 h3 => inU π hπ _ (by omega) (by omega) (by omega))
      (fun x h1 h2 h3 => inV π hπ _ (by omega) (by omega) (by omega))
      (fun x hx h1 h2 h3 => (hN x hx c hF.levyj).imp
        (fun h => sgLish_mem h (by omega) (by omega)) (fun h => sgLish_mem h (by omega) (by omega)))
  have rt : ∀ π : ℤ, π = 0 ∨ π = 1 → _ := fun π hπ => by
    obtain ⟨⟨q1, q2, q3, q4⟩, ⟨q5, q6, q7, q8⟩, ⟨q9, q10, q11, q12⟩⟩ := hk π hπ
    exact liniya (E := E) (P := V) (Q := U) (M := sgLish V s₂ t₂ π) (M' := sgLish U s₁ t₁ π) (a := a) (b := b)
      (ε := (π + t) % 2) (p := t - t₂ π) (q := t₁ π - t) (L := potStr E U V a b t) (f := fun x => t - x)
      (g := fun x => x + t) (w := fun x => ind U (x + t) + ind V (t - x) - ind E x)
      hE.mezhdu (fun i j hij => by simpa using hij) (fun i j hij => by simpa using hij) (fun _ => by ring)
      (hr t hF.pravyj) (le_of_eq rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun x h1 h2 h3 => inV π hπ _ (by omega) (by omega) (by omega))
      (fun x h1 h2 h3 => inU π hπ _ (by omega) (by omega) (by omega))
      (fun x hx h1 h2 h3 => (hN x hx t hF.pravyj).symm.imp
        (fun h => sgLish_mem h (by omega) (by omega)) (fun h => sgLish_mem h (by omega) (by omega)))
  have ca : ∀ π : ℤ, π = 0 ∨ π = 1 → _ := fun π hπ => by
    obtain ⟨⟨q1, q2, q3, q4⟩, ⟨q5, q6, q7, q8⟩, ⟨q9, q10, q11, q12⟩⟩ := hk π hπ
    exact liniya (E := F) (P := U) (Q := V) (M := sgLish U s₁ t₁ π) (M' := sgLish V s₂ t₂ π) (a := c) (b := t)
      (ε := (π + a) % 2) (p := s₁ π - a) (q := a + t₂ π) (L := potStolb F U V c t a) (f := fun y => a + y)
      (g := fun y => y - a) (w := fun y => ind U (a + y) + ind V (y - a) - ind F y)
      hF.mezhdu (fun i j hij => by simpa using hij) (fun i j hij => by simpa using hij) (fun _ => rfl)
      (hs a hE.levyj) (le_of_eq rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun x h1 h2 h3 => inU π hπ _ (by omega) (by omega) (by omega))
      (fun x h1 h2 h3 => inV π hπ _ (by omega) (by omega) (by omega))
      (fun y hy h1 h2 h3 => (hN a hE.levyj y hy).imp
        (fun h => sgLish_mem h (by omega) (by omega)) (fun h => sgLish_mem h (by omega) (by omega)))
  have cb : ∀ π : ℤ, π = 0 ∨ π = 1 → _ := fun π hπ => by
    obtain ⟨⟨q1, q2, q3, q4⟩, ⟨q5, q6, q7, q8⟩, ⟨q9, q10, q11, q12⟩⟩ := hk π hπ
    exact liniya (E := F) (P := V) (Q := U) (M := sgLish V s₂ t₂ π) (M' := sgLish U s₁ t₁ π) (a := c) (b := t)
      (ε := (π + b) % 2) (p := b + s₂ π) (q := t₁ π - b) (L := potStolb F U V c t b) (f := fun y => y - b)
      (g := fun y => b + y) (w := fun y => ind U (b + y) + ind V (y - b) - ind F y)
      hF.mezhdu (fun i j hij => by simpa using hij) (fun i j hij => by simpa using hij) (fun _ => by ring)
      (hs b hE.pravyj) (le_of_eq rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun x h1 h2 h3 => inV π hπ _ (by omega) (by omega) (by omega))
      (fun x h1 h2 h3 => inU π hπ _ (by omega) (by omega) (by omega))
      (fun y hy h1 h2 h3 => (hN b hE.pravyj y hy).symm.imp
        (fun h => sgLish_mem h (by omega) (by omega)) (fun h => sgLish_mem h (by omega) (by omega)))
  have m1 := sgLish_sum U s₁ t₁
  have m2 := sgLish_sum V s₂ t₂
  -- лишние двух сторон складываются с разными знаками
  have hM : ∀ π, π = 0 ∨ π = 1 → (if π = 0 then ((sgLish U s₁ t₁ 0).card : ℤ) + (sgLish V s₂ t₂ 0).card
      else ((sgLish U s₁ t₁ 1).card : ℤ) + (sgLish V s₂ t₂ 1).card) =
      ((sgLish U s₁ t₁ π).card : ℤ) + (sgLish V s₂ t₂ π).card := by
    rintro π (rfl | rfl) <;> simp
  have stroki := para (y := c) (z := t) (a := a) (b := b) (p := fun π => s₁ π - c) (q := fun π => c - s₂ π)
    (p' := fun π => t - t₂ π) (q' := fun π => t₁ π - t)
    (n := fun ε => ((E.filter fun x => x % 2 = ε).card : ℤ)) rfl rfl he₁
    (fun π hπ => by have := (hk π hπ).1; omega)
    (fun π hπ => (rc π hπ).1) (fun π hπ => (rt π hπ).1)
    (fun π hπ => by rw [hM π hπ]; exact (rc π hπ).2)
    (fun π hπ => by rw [hM π hπ, add_comm ((sgLish U s₁ t₁ π).card : ℤ)]; exact (rt π hπ).2)
  have stolbtsy := para (y := a) (z := b) (a := c) (b := t) (p := fun π => s₁ π - a) (q := fun π => a + t₂ π)
    (p' := fun π => b + s₂ π) (q' := fun π => t₁ π - b)
    (n := fun ε => ((F.filter fun x => x % 2 = ε).card : ℤ)) rfl rfl he₂
    (fun π hπ => by have := (hk π hπ).1; omega)
    (fun π hπ => (ca π hπ).1) (fun π hπ => (cb π hπ).1)
    (fun π hπ => by rw [hM π hπ]; exact (ca π hπ).2)
    (fun π hπ => by rw [hM π hπ, add_comm ((sgLish U s₁ t₁ π).card : ℤ)]; exact (cb π hπ).2)
  rw [abs_le] at stroki stolbtsy
  rw [abs_le, abs_le]
  omega

#print axioms lemma_soglasovanie

end Granica.Porog
