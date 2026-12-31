import Granica.Porog.PoteriKraya
import Granica.Porog.Sborka2

/-!
# Сплошные края: сборка (splosh.md, разделы 3-5)

Из пяти лемм: если с каждой стороны 19 крайних свободных линий подряд, нарушителей нет при k ≥ 587 (n ≥ 2349).
-/

namespace Granica.Porog

open Finset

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

/-- Разделы 1-4: суммы и разности набора линий это почти отрезки (прямоугольник не уже, чем выше). -/
theorem splosh_linii (h1 : LemmaKrajNiz) (h2 : LemmaKrajVerh) (h3 : LemmaOtrezki) (h4 : LemmaSerediny)
    {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hk : 100 ≤ k) (hL : Linii k A B S D) (hA : Kraya A a b)
    (hB : Kraya B c t) (hW : t - c ≤ b - a) (hs : ∀ i, 0 ≤ i → i ≤ 18 → c + i ∈ B ∧ t - i ∈ B) :
    PochtiOtrezok S 22 (k + 2) 329 ∧ PochtiOtrezok D 22 (k + 2) 473 := by
  have razA := hL.razA
  have razB := hL.razB
  have razS := hL.razS
  have razD := hL.razD
  -- прямоугольник большой
  have hab : a + 20 < b := by
    have := card_le_card fun x hx => mem_Icc.2 (hA.mezhdu x hx)
    rw [Int.card_Icc] at this; omega
  have hct : c + 40 < t := by
    have := card_le_card fun x hx => mem_Icc.2 (hB.mezhdu x hx)
    rw [Int.card_Icc] at this; omega
  obtain ⟨p1, p2⟩ := lemma_poteri_kraya A B S D a b c t hL.nakryto hA hB (by omega) (by omega)
  -- без крайних строк
  have hc1 : c + 1 ∈ B := (hs 1 (by norm_num) (by norm_num)).1
  have ht1 : t - 1 ∈ B := (hs 1 (by norm_num) (by norm_num)).2
  have hB' : Kraya ((B.erase c).erase t) (c + 1) (t - 1) := by
    refine ⟨mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hc1⟩⟩, mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, ht1⟩⟩,
      fun x hx => ?_⟩
    obtain ⟨e1, hx⟩ := mem_erase.1 hx
    obtain ⟨e2, hx⟩ := mem_erase.1 hx
    have := hB.mezhdu x hx
    omega
  have hN' : Nakryto A ((B.erase c).erase t) S D :=
    fun x hx y hy => hL.nakryto x hx y (mem_of_mem_erase (mem_of_mem_erase hy))
  have p3 := (lemma_poteri_kraya A _ S D a b (c + 1) (t - 1) hN' hA hB' (by omega) (by omega)).1
  have hz' : zapas A ((B.erase c).erase t) S D = zapas A B S D + 2 := by
    have e1 := card_erase_of_mem hB.levyj
    have e2 := card_erase_of_mem (mem_erase.2 ⟨by omega, hB.pravyj⟩ : t ∈ B.erase c)
    unfold zapas; omega
  have hz : zapas A B S D ≤ 4 := by unfold zapas; omega
  -- потери неотрицательны
  have neo : ∀ y ∈ B, 0 ≤ potStr A S D a b y := fun y hy => sum_nonneg fun x _ => by
    rw [← poterya_stroka hy]; exact poterya_neotr hL.nakryto _
  have n1 := neo c hB.levyj
  have n2 := neo t hB.pravyj
  have n3 := neo _ hc1
  have n4 := neo _ ht1
  have k1 := h1 A B S D a b c hL.nakryto hA (fun i h h' => (hs i h h').1) (by omega)
  have k2 := h2 A B S D a b t hL.nakryto hA (fun i h h' => (hs i h h').2) (by omega)
  have hz0 : 0 ≤ zapas A B S D := by omega
  -- в каждой чётности много чисел
  have cS := po_chetnosti S
  have cD := po_chetnosti D
  have cS0 := hL.chetS 0
  have cS1 := hL.chetS 1
  have cD0 := hL.chetD 0
  have cD1 := hL.chetD 1
  have hSD : A.card + B.card ≤ S.card + D.card + 2 := by unfold zapas at hz0; omega
  obtain ⟨s₁, t₁, K₁, l₁⟩ := h3 S (a + c) (a + t) (b + c) (b + t) 22 (by omega) (by omega) (by omega) (by omega)
    (by rintro π (rfl | rfl) <;> omega)
  obtain ⟨s₂, t₂, K₂, l₂⟩ := h3 D (c - b) (t - b) (c - a) (t - a) 22 (by omega) (by omega) (by omega) (by omega)
    (by rintro π (rfl | rfl) <;> omega)
  have d10 := dlina K₁ l₁ (Or.inl rfl)
  have d11 := dlina K₁ l₁ (Or.inr rfl)
  have d20 := dlina K₂ l₂ (Or.inl rfl)
  have d21 := dlina K₂ l₂ (Or.inr rfl)
  obtain ⟨m1, m2⟩ := h4 A B S D a b c t (2 * k - 62) 32 4 22 22 8 12 8 s₁ t₁ s₂ t₂ hL.nakryto hA hB (by omega)
    (by omega) hc1 hW (by omega) (by norm_num) (by omega) (by omega) (by omega) K₁ K₂ (by exact_mod_cast l₁)
    (by exact_mod_cast l₂) (by rintro π (rfl | rfl) <;> omega)
  constructor
  · refine ⟨s₁, t₁, ?_, m1.trans (by norm_num), l₁⟩
    rintro π (rfl | rfl)
    · exact ⟨K₁.chS 0 (Or.inl rfl), K₁.chT 0 (Or.inl rfl), K₁.por 0 (Or.inl rfl), by push_cast; omega⟩
    · exact ⟨K₁.chS 1 (Or.inr rfl), K₁.chT 1 (Or.inr rfl), K₁.por 1 (Or.inr rfl), by push_cast; omega⟩
  · refine ⟨s₂, t₂, ?_, m2.trans (by norm_num), l₂⟩
    rintro π (rfl | rfl)
    · exact ⟨K₂.chS 0 (Or.inl rfl), K₂.chT 0 (Or.inl rfl), K₂.por 0 (Or.inl rfl), by push_cast; omega⟩
    · exact ⟨K₂.chS 1 (Or.inr rfl), K₂.chT 1 (Or.inr rfl), K₂.por 1 (Or.inr rfl), by push_cast; omega⟩

/-! ## Перестановка осей -/

private theorem minus_card (U : Finset ℤ) (f : ℤ → Prop) [DecidablePred f] :
    ((U.image fun x => -x).filter f).card = (U.filter fun x => f (-x)).card := by
  rw [filter_image, card_image_of_injective _ neg_injective]

/-- Столбцы и строки поменялись местами: суммы те же, разности с другим знаком. -/
private theorem perestanovka {k : ℕ} {A B S D : Finset ℤ} (h : Linii k A B S D) :
    Linii k B A S (D.image fun x => -x) where
  nakryto := fun y hy x hx => by
    rcases h.nakryto x hx y hy with h | h
    · exact Or.inl (by rwa [add_comm])
    · exact Or.inr (mem_image.2 ⟨_, h, by ring⟩)
  doskaA := h.doskaB
  doskaB := h.doskaA
  razA := h.razB
  razB := h.razA
  razS := h.razS
  razD := by rw [card_image_of_injective _ neg_injective]; exact h.razD
  chetS := h.chetS
  chetD := fun r => by
    rw [minus_card]
    rcases Int.emod_two_eq_zero_or_one r with hr | hr
    all_goals
      refine (card_le_card fun x hx => ?_).trans (h.chetD r)
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨h1, by omega⟩

private theorem pochti_minus {U : Finset ℤ} {N M : ℕ} {Δ : ℤ} (h : PochtiOtrezok (U.image fun x => -x) N M Δ) :
    PochtiOtrezok U N M Δ := by
  obtain ⟨s, t, h1, h2, h3⟩ := h
  refine ⟨fun π => -t π, fun π => -s π, fun π hπ => ?_, ?_, ?_⟩
  · obtain ⟨e1, e2, e3, e4⟩ := h1 π hπ
    dsimp only
    rcases hπ with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega⟩
  · dsimp only
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [h2.1, h2.2]
  · refine le_trans (le_of_eq ?_) h3
    unfold lishnie
    rw [minus_card]
    congr 1
    ext x
    have e : (-x) % 2 = x % 2 := by omega
    simp only [mem_filter, e]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by omega⟩

/-- Без условия на стороны прямоугольника. -/
theorem splosh_linii' (h1 : LemmaKrajNiz) (h2 : LemmaKrajVerh) (h3 : LemmaOtrezki) (h4 : LemmaSerediny)
    {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hk : 100 ≤ k) (hL : Linii k A B S D) (hA : Kraya A a b)
    (hB : Kraya B c t) (hs : SploshnyeKraya A B a b c t) :
    PochtiOtrezok S 22 (k + 2) 329 ∧ PochtiOtrezok D 22 (k + 2) 473 := by
  rcases le_total (t - c) (b - a) with hW | hW
  · exact splosh_linii h1 h2 h3 h4 hk hL hA hB hW fun i h h' => ⟨(hs i h h').2.2.1, (hs i h h').2.2.2⟩
  · obtain ⟨e1, e2⟩ := splosh_linii h1 h2 h3 h4 hk (perestanovka hL) hB hA hW
      fun i h h' => ⟨(hs i h h').1, (hs i h h').2.1⟩
    exact ⟨e1, pochti_minus e2⟩

/-! ## Финиш -/

/-- Арифметика финиша. `K` это k, `x`, `y`, `u`, `v` числа разных столбцов, строк, сумм и разностей, R = 2k - 44. -/
private theorem finish_chisla {K R x y u v sX sY sU sV : ℚ} (hR : 1130 ≤ R) (hK : 2 * K = R + 44)
    (v1 : R * (R + 1) * (2 * R + 1) / 24 + (x - R - 1) * R ^ 2 / 4 ≤ sX)
    (v2 : R * (R + 1) * (2 * R + 1) / 24 + (y - R - 1) * R ^ 2 / 4 ≤ sY)
    (u1 : sU ≤ 2 * ((K + 2) * ((K + 2) ^ 2 - 1) / 3) + 2 * (K + 2) * (329 / 2) ^ 2 + 22 * R ^ 2)
    (u2 : sV ≤ 2 * ((K + 2) * ((K + 2) ^ 2 - 1) / 3) + 2 * (K + 2) * (473 / 2) ^ 2 + 22 * R ^ 2)
    (f : 2 * sX + 2 * sY ≤ sU + sV + ((2 * K + 1 - u) + (2 * K + 1 - v)) * R ^ 2)
    (q1 : (4 * K + 2 - x - y) + (4 * K + 2 - u - v) ≤ 4) (q2 : 0 ≤ 4 * K + 2 - x - y) : False := by
  obtain rfl : K = (R + 44) / 2 := by linarith
  have hR2 : 0 ≤ R ^ 2 := by positivity
  have q3 := mul_le_mul_of_nonneg_right q1 hR2
  have q4 := mul_nonneg q2 hR2
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℚ, 0 ≤ z ∧ R = 1130 + z := ⟨R - 1130, by linarith, by ring⟩
  have h2 : 0 ≤ z ^ 2 := by positivity
  have h3 : 0 ≤ z ^ 3 := by positivity
  linarith

/-- **Сплошные края, k ≥ 587.** -/
theorem splosh_587 (h1 : LemmaKrajNiz) (h2 : LemmaKrajVerh) (h3 : LemmaOtrezki) (h4 : LemmaSerediny)
    (h5 : LemmaOsi) (h6 : LemmaKuski) (h7 : LemmaFerzi) : SploshDo 587 := by
  intro k C a₁ a₂ b₁ b₂ hk hC hA hB hs
  have hL := svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2
  obtain ⟨o1, o2⟩ := splosh_linii' h1 h2 h3 h4 (by omega) hL hA hB hs
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R + 44 = 2 * k := ⟨2 * k - 44, by omega⟩
  obtain ⟨s₀, u1⟩ := h6 _ _ _ _ (R : ℚ) o1
  obtain ⟨d₀, u2⟩ := h6 _ _ _ _ (R : ℚ) o2
  have f := h7 C (2 * k) R s₀ d₀
  -- те же множества, что в наборе линий
  have eS : (C.image fun c => c.1 + c.2 - 2 * (2 * k : ℤ)) = zanSummy k C := by
    unfold zanSummy; congr 1; ext c; ring
  have eD : (C.image fun c => c.2 - c.1) = zanRaznosti C := rfl
  rw [eS, eD] at f
  set X := C.image fun c => c.1 - 2 * (k : ℤ) with hX
  set Y := C.image fun c => c.2 - 2 * (k : ℤ) with hY
  -- сколько разных столбцов и строк
  have hAc : 4 * k + 1 ≤ (svobStolbtsy k C).card + X.card := by
    have := le_card_sdiff X (Icc (-(2 * k : ℤ)) (2 * k))
    rw [Int.card_Icc] at this
    have e : svobStolbtsy k C = Icc (-(2 * k : ℤ)) (2 * k) \ X := rfl
    rw [e]; omega
  have hBc : 4 * k + 1 ≤ (svobStroki k C).card + Y.card := by
    have := le_card_sdiff Y (Icc (-(2 * k : ℤ)) (2 * k))
    rw [Int.card_Icc] at this
    have e : svobStroki k C = Icc (-(2 * k : ℤ)) (2 * k) \ Y := rfl
    rw [e]; omega
  have hXc : X.card ≤ 2 * k + 1 := card_image_le.trans hC.1.le
  have hYc : Y.card ≤ 2 * k + 1 := card_image_le.trans hC.1.le
  have hab : a₁ < a₂ := by
    have := card_le_card fun x hx => mem_Icc.2 (hA.mezhdu x hx)
    rw [Int.card_Icc] at this; have := hL.razA; omega
  have hct : b₁ < b₂ := by
    have := card_le_card fun x hx => mem_Icc.2 (hB.mezhdu x hx)
    rw [Int.card_Icc] at this; have := hL.razB; omega
  have hz : 0 ≤ zapas (svobStolbtsy k C) (svobStroki k C) (zanSummy k C) (zanRaznosti C) := by
    have := (krayChast _ _ _ _ a₁ a₂ b₁ b₂ hL.nakryto hA hB hab hct).2 ∅ (empty_subset _)
    rw [sum_empty] at this; omega
  have razA := hL.razA
  have razB := hL.razB
  have razS := hL.razS
  have razD := hL.razD
  unfold zapas at hz
  have v1 := h5 X ((s₀ - d₀) / 2) R (by omega)
  have v2 := h5 Y ((s₀ + d₀) / 2) R (by omega)
  have hC1 : (C.card : ℚ) = 2 * k + 1 := by exact_mod_cast hC.1
  rw [hC1] at f
  -- повторов всего не больше четырёх
  have q1 : (4 * (k : ℚ) + 2 - X.card - Y.card) + (4 * k + 2 - (zanSummy k C).card - (zanRaznosti C).card) ≤ 4 := by
    have : (4 * (k : ℤ) + 2 - X.card - Y.card) + (4 * k + 2 - (zanSummy k C).card - (zanRaznosti C).card) ≤ 4 := by
      omega
    exact_mod_cast this
  have q2 : (0 : ℚ) ≤ 4 * (k : ℚ) + 2 - X.card - Y.card := by
    have : (0 : ℤ) ≤ 4 * (k : ℤ) + 2 - X.card - Y.card := by omega
    exact_mod_cast this
  have hRk : 2 * (k : ℚ) = R + 44 := by
    have : 2 * (k : ℤ) = R + 44 := by omega
    exact_mod_cast this
  have hR0 : (1130 : ℚ) ≤ R := by exact_mod_cast (by omega : 1130 ≤ R)
  push_cast at u1 u2 f
  exact finish_chisla hR0 hRk v1 v2 u1 u2 f q1 q2

end Granica.Porog

#print axioms Granica.Porog.splosh_587
