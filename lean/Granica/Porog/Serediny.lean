import Granica.Porog.Osnova11
import Mathlib.Tactic

/-! # Лемма 4 (`splosh.md`): обе чётности на одном месте -/

namespace Granica.Porog

open Finset

/-! ## Счёт мест -/

/-- Множество, где есть все p, p + 2, ..., q. -/
private lemma schet_niz (S : Finset ℤ) (p q : ℤ) (hpq : (q - p) % 2 = 0)
    (h : ∀ x, p ≤ x → x ≤ q → (x - p) % 2 = 0 → x ∈ S) : q + 2 ≤ p + 2 * (S.card : ℤ) := by
  by_cases hle : p ≤ q
  · have h1 : ((Icc 0 ((q - p) / 2)).image fun i : ℤ => p + 2 * i) ⊆ S := by
      intro x hx
      simp only [mem_image, mem_Icc] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact h _ (by omega) (by omega) (by omega)
    have h2 := card_le_card h1
    rw [card_image_of_injective _ (fun i j hij => by simpa using hij), Int.card_Icc] at h2
    omega
  · have : (0 : ℤ) ≤ S.card := by positivity
    omega

/-- Множество, лежащее в p, p + 2, ..., q. -/
private lemma schet_verh (S : Finset ℤ) (p q K : ℤ) (hK : 0 ≤ K) (hK' : q + 2 - p ≤ K)
    (h : ∀ x ∈ S, p ≤ x ∧ x ≤ q ∧ (x - p) % 2 = 0) : 2 * (S.card : ℤ) ≤ K := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simpa using hK
  have hz' := h z hz
  have h1 : S ⊆ (Icc 0 ((q - p) / 2)).image fun i : ℤ => p + 2 * i := by
    intro x hx
    have := h x hx
    simp only [mem_image, mem_Icc]
    exact ⟨(x - p) / 2, by omega, by omega⟩
  have h2 := (card_le_card h1).trans card_image_le
  rw [Int.card_Icc] at h2
  omega

private lemma ind_ge (A : Finset ℤ) (u : ℤ) : 0 ≤ ind A u := by unfold ind; split_ifs <;> simp

private lemma ind_1 {A : Finset ℤ} {u : ℤ} (h : u ∈ A) : ind A u = 1 := by simp [ind, h]

private lemma ind_0 {A : Finset ℤ} {u : ℤ} (h : u ∉ A) : ind A u = 0 := by simp [ind, h]

private lemma summa_ind (X A : Finset ℤ) (f : ℤ → ℤ) (hf : Function.Injective f) :
    ∑ x ∈ X, ind A (f x) ≤ A.card := by
  have h : ∑ x ∈ X, ind A (f x) = ((X.filter fun x => f x ∈ A).card : ℤ) := by
    simp [ind, sum_boole]
  rw [h]
  exact_mod_cast card_le_card_of_injOn f (fun x hx => (mem_filter.1 hx).2) hf.injOn

/-- Каждое место оплачено числом из `A`, числом из `B` или потерей. -/
private lemma schet_summa (X A B : Finset ℤ) (f g w : ℤ → ℤ) (hf : Function.Injective f)
    (hg : Function.Injective g) (h : ∀ x ∈ X, 1 ≤ ind A (f x) + ind B (g x) + w x) :
    (X.card : ℤ) ≤ A.card + B.card + ∑ x ∈ X, w x := by
  have h1 := sum_le_sum h
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h1
  linarith [summa_ind X A f hf, summa_ind X B g hg]

/-- Места с потерей. -/
private lemma schet_poter (X I : Finset ℤ) (w : ℤ → ℤ) (L : ℤ) (hXI : X ⊆ I) (h0 : ∀ x ∈ I, 0 ≤ w x)
    (hL : ∑ x ∈ I, w x ≤ L) (h : ∀ x ∈ X, 1 ≤ w x) : (X.card : ℤ) ≤ L := by
  have h1 := sum_le_sum h
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  linarith [sum_le_sum_of_subset_of_nonneg hXI fun x hx _ => h0 x hx]

private lemma otkl_ge {E F U V : Finset ℤ} (hN : Nakryto E F U V) {y : ℤ} (hy : y ∈ F) (x : ℤ) :
    0 ≤ otkl E U V y x := by
  unfold otkl
  have h1 := ind_ge U (x + y)
  have h2 := ind_ge V (y - x)
  by_cases hx : x ∈ E
  · rw [ind_1 hx]
    rcases hN x hx y hy with h | h
    · rw [ind_1 h]; omega
    · rw [ind_1 h]; omega
  · rw [ind_0 hx]; omega

/-! ## Одна строка -/

/-- Лишние одной чётности. -/
private def lishP (U : Finset ℤ) (s t : ℤ → ℤ) (π : ℤ) : Finset ℤ := (lishnie U s t).filter fun u => u % 2 = π

private lemma lishP_sum (U : Finset ℤ) (s t : ℤ → ℤ) (π : ℤ) :
    ((lishP U s t π).card : ℤ) + (lishP U s t (1 - π)).card ≤ (lishnie U s t).card := by
  have hd : Disjoint (lishP U s t π) (lishP U s t (1 - π)) := by
    rw [disjoint_left]
    intro u h1 h2
    have h3 := (mem_filter.1 h1).2
    have h4 := (mem_filter.1 h2).2
    omega
  have : (lishP U s t π ∪ lishP U s t (1 - π)).card ≤ (lishnie U s t).card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint hd] at this
  exact_mod_cast this

/-- Мест, где столбцы `E` расходятся с руками, не больше, чем лишних этой чётности и потерь. -/
private lemma stroka {E F U V : Finset ℤ} {a b y L ε π : ℤ} {s₁ t₁ s₂ t₂ : ℤ → ℤ}
    (hN : Nakryto E F U V) (hy : y ∈ F) (hL : potStr E U V a b y ≤ L)
    (hπ : ∀ x : ℤ, x % 2 = ε → (x + y) % 2 = π ∧ (y - x) % 2 = π)
    (h1 : ∀ x, a ≤ x → x ≤ b → x % 2 = ε → s₁ π ≤ x + y → x + y ∈ U ∨ x ∈ E)
    (h2 : ∀ x, a ≤ x → x ≤ b → x % 2 = ε → s₂ π ≤ y - x → y - x ∈ V ∨ x ∈ E)
    (X : Finset ℤ) (hX : ∀ x ∈ X, a ≤ x ∧ x ≤ b ∧ x % 2 = ε ∧ ¬(x ∈ E ↔ (s₂ π ≤ y - x ∨ s₁ π ≤ x + y))) :
    (X.card : ℤ) ≤ (lishP U s₁ t₁ π).card + (lishP V s₂ t₂ π).card + L := by
  have h3 := schet_summa X (lishP U s₁ t₁ π) (lishP V s₂ t₂ π) (fun x => x + y) (fun x => y - x) (otkl E U V y)
    (fun i j hij => by simpa using hij) (fun i j hij => by simpa using hij) ?_
  · have h4 : ∑ x ∈ X, otkl E U V y x ≤ ∑ x ∈ Icc a b, otkl E U V y x :=
      sum_le_sum_of_subset_of_nonneg (fun x hx => mem_Icc.2 ⟨(hX x hx).1, (hX x hx).2.1⟩)
        fun x _ _ => otkl_ge hN hy x
    unfold potStr at hL
    linarith
  · intro x hx
    obtain ⟨ha, hb, he, hx⟩ := hX x hx
    obtain ⟨p1, p2⟩ := hπ x he
    have g1 := ind_ge (lishP U s₁ t₁ π) (x + y)
    have g2 := ind_ge (lishP V s₂ t₂ π) (y - x)
    have g3 := otkl_ge hN hy x
    by_cases hE : x ∈ E
    · have hx' : ¬(s₂ π ≤ y - x ∨ s₁ π ≤ x + y) := fun h => hx ⟨fun _ => h, fun _ => hE⟩
      rcases hN x hE y hy with h | h
      · have : x + y ∈ lishP U s₁ t₁ π := by
          simp only [lishP, lishnie, mem_filter, p1]
          exact ⟨⟨h, by omega⟩, trivial⟩
        rw [ind_1 this]; omega
      · have : y - x ∈ lishP V s₂ t₂ π := by
          simp only [lishP, lishnie, mem_filter, p2]
          exact ⟨⟨h, by omega⟩, trivial⟩
        rw [ind_1 this]; omega
    · have hx' : s₂ π ≤ y - x ∨ s₁ π ≤ x + y := by
        by_contra h
        exact hx ⟨fun h' => absurd h' hE, fun h' => absurd h' h⟩
      have : 1 ≤ otkl E U V y x := by
        unfold otkl
        have q1 := ind_ge U (x + y)
        have q2 := ind_ge V (y - x)
        rw [ind_0 hE]
        rcases hx' with h | h
        · rw [ind_1 ((h2 x ha hb he h).resolve_right hE)]; omega
        · rw [ind_1 ((h1 x ha hb he h).resolve_right hE)]; omega
      omega

/-- Если промежуток (l, r) длинный, а расходятся промежутки (l, r) и (l', r') мало, то близки и концы. -/
private lemma razoshlis {a b ε D l r l' r' : ℤ} (hl : l % 2 = ε) (hr : r % 2 = ε) (hl' : l' % 2 = ε)
    (hr' : r' % 2 = ε) (ha : a ≤ l + 1) (hb : r ≤ b + 1) (ha' : a ≤ l' + 1) (hb' : r' ≤ b + 1)
    (h : ∀ X : Finset ℤ, (∀ x ∈ X, a ≤ x ∧ x ≤ b ∧ x % 2 = ε ∧
      ¬((x ≤ l ∨ r ≤ x) ↔ (x ≤ l' ∨ r' ≤ x))) → (X.card : ℤ) ≤ D)
    (hD : 2 * D + 4 ≤ r - l) :
    l - l' ≤ 2 * D ∧ l' - l ≤ 2 * D ∧ r - r' ≤ 2 * D ∧ r' - r ≤ 2 * D := by
  have key : ∀ p q : ℤ, p % 2 = ε → q % 2 = ε → a ≤ p → q ≤ b →
      (∀ x, p ≤ x → x ≤ q → ¬((x ≤ l ∨ r ≤ x) ↔ (x ≤ l' ∨ r' ≤ x))) → q + 2 ≤ p + 2 * D := by
    intro p q hp hq hap hqb hx
    have h1 := h ((Icc p q).filter fun x => x % 2 = ε) (by
      intro x hx'
      simp only [mem_filter, mem_Icc] at hx'
      exact ⟨by omega, by omega, hx'.2, hx x hx'.1.1 hx'.1.2⟩)
    have h2 := schet_niz ((Icc p q).filter fun x => x % 2 = ε) p q (by omega) (by
      intro x h1 h2 h3
      simp only [mem_filter, mem_Icc]
      omega)
    omega
  have k1 : l + 4 ≤ r' := by
    by_contra hc
    have := key (l + 2) (r - 2) (by omega) (by omega) (by omega) (by omega) (fun x h1 h2 => by omega)
    omega
  have k2 : l' + 4 ≤ r := by
    by_contra hc
    have := key (l + 2) (r - 2) (by omega) (by omega) (by omega) (by omega) (fun x h1 h2 => by omega)
    omega
  have k3 := key (l + 2) l' (by omega) (by omega) (by omega) (by omega) (fun x h1 h2 => by omega)
  have k4 := key (l' + 2) l (by omega) (by omega) (by omega) (by omega) (fun x h1 h2 => by omega)
  have k5 := key r (r' - 2) (by omega) (by omega) (by omega) (by omega) (fun x h1 h2 => by omega)
  have k6 := key r' (r - 2) (by omega) (by omega) (by omega) (by omega) (fun x h1 h2 => by omega)
  omega

/-! ## Обе строки и столбец -/

/-- Сильная форма. Или концы кусков двух чётностей почти совпадают (случай 1), или середины близки (случай 2);
для разностей длины кусков при этом не нужны. -/
theorem serediny_sil (E F U V : Finset ℤ) (a b c t m ρ e : ℤ) (N₁ N₂ L₁ L₂ L₃ D : ℤ) (s₁ t₁ s₂ t₂ : ℤ → ℤ)
    (hN : Nakryto E F U V) (hE : Kraya E a b) (hF : Kraya F c t) (hc1 : c + 1 ∈ F)
    (hW : t - c ≤ b - a) (hEF : (E.card : ℤ) ≤ F.card + e)
    (hL₁ : potStr E U V a b c ≤ L₁) (hL₂ : potStr E U V a b (c + 1) ≤ L₂) (hL₃ : potStolb F U V c t a ≤ L₃)
    (kU : Kusok U (a + c) (b + t) (a + t) (b + c) s₁ t₁) (kV : Kusok V (c - b) (t - a) (t - b) (c - a) s₂ t₂)
    (hN₁ : ((lishnie U s₁ t₁).card : ℤ) ≤ N₁) (hN₂ : ((lishnie V s₂ t₂).card : ℤ) ≤ N₂)
    (hm : ∀ π, π = 0 ∨ π = 1 →
      m ≤ t₁ π - s₁ π ∧ t₁ π - s₁ π ≤ m + 2 * ρ ∧ m ≤ t₂ π - s₂ π ∧ t₂ π - s₂ π ≤ m + 2 * ρ)
    (hD : D = N₁ + N₂ + L₁ + L₂) :
    (|s₁ 0 - s₁ 1| ≤ 2 * D + 1 ∧ |s₂ 0 - s₂ 1| ≤ 2 * D + 1) ∨
    (|(s₁ 0 + t₁ 0) - (s₁ 1 + t₁ 1)| ≤ 4 * ρ + (2 * D + 2 * L₁) + (2 * (2 * D + L₁ + e + N₁ + N₂) + 2 * L₃) ∧
     |(s₂ 0 + t₂ 0) - (s₂ 1 + t₂ 1)| ≤ (2 * D + 2 * L₁) + (2 * (2 * D + L₁ + e + N₁ + N₂) + 2 * L₃)) := by
  have hcF := hF.levyj
  have haE := hE.levyj
  have hab := (hE.mezhdu b hE.pravyj).1
  have hct := (hF.mezhdu t hF.pravyj).1
  -- знаки
  have hL₁0 : 0 ≤ L₁ := (sum_nonneg fun x _ => otkl_ge hN hcF x).trans hL₁
  have hL₂0 : 0 ≤ L₂ := (sum_nonneg fun x _ => otkl_ge hN hc1 x).trans hL₂
  have hN₁0 : 0 ≤ N₁ := le_trans (by positivity) hN₁
  have hN₂0 : 0 ≤ N₂ := le_trans (by positivity) hN₂
  -- числа из кусков
  have inU : ∀ π, π = 0 ∨ π = 1 → ∀ u, u % 2 = π → s₁ π ≤ u → u ≤ b + c → u ∈ U := by
    intro π hπ u hu h1 h2
    have h3 := kU.kon π hπ
    have h4 := kU.chT π hπ
    exact kU.polno u (by rw [hu]; exact h1) (by rw [hu]; omega)
  have inV : ∀ π, π = 0 ∨ π = 1 → ∀ v, v % 2 = π → s₂ π ≤ v → v ≤ c - a → v ∈ V := by
    intro π hπ v hv h1 h2
    have h3 := kV.kon π hπ
    have h4 := kV.chT π hπ
    exact kV.polno v (by rw [hv]; exact h1) (by rw [hv]; omega)
  have inV' : ∀ π, π = 0 ∨ π = 1 → ∀ v, v % 2 = π → v ≤ t₂ π → c - a ≤ v → v ∈ V := by
    intro π hπ v hv h1 h2
    have h3 := kV.nach π hπ
    have h4 := kV.chS π hπ
    exact kV.polno v (by rw [hv]; omega) (by rw [hv]; exact h1)
  -- места, где промежутки двух строк расходятся
  have rash : ∀ π, π = 0 ∨ π = 1 → ∀ X : Finset ℤ, (∀ x ∈ X, a ≤ x ∧ x ≤ b ∧ x % 2 = (π + c) % 2 ∧
      ¬((x ≤ c - s₂ π ∨ s₁ π - c ≤ x) ↔ (x ≤ c + 1 - s₂ (1 - π) ∨ s₁ (1 - π) - (c + 1) ≤ x))) →
      (X.card : ℤ) ≤ D := by
    intro π hπ X hX
    have hπ' : 1 - π = 0 ∨ 1 - π = 1 := by omega
    have h1 := stroka (t₁ := t₁) (t₂ := t₂) (ε := (π + c) % 2) (π := π) hN hcF hL₁
      (fun x hx => by omega)
      (fun x h1 h2 h3 h4 => Or.inl (inU π hπ _ (by omega) h4 (by omega)))
      (fun x h1 h2 h3 h4 => Or.inl (inV π hπ _ (by omega) h4 (by omega)))
      (X.filter fun x => ¬(x ∈ E ↔ (s₂ π ≤ c - x ∨ s₁ π ≤ x + c)))
      (fun x hx => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hx
        obtain ⟨h3, h4, h5, _⟩ := hX x h1
        exact ⟨h3, h4, h5, h2⟩)
    have h2 := stroka (t₁ := t₁) (t₂ := t₂) (ε := (π + c) % 2) (π := 1 - π) hN hc1 hL₂
      (fun x hx => by omega)
      (fun x h1 h2 h3 h4 => by
        by_cases hx : x = b
        · exact Or.inr (hx ▸ hE.pravyj)
        · exact Or.inl (inU _ hπ' _ (by omega) h4 (by omega)))
      (fun x h1 h2 h3 h4 => by
        by_cases hx : x = a
        · exact Or.inr (hx ▸ hE.levyj)
        · exact Or.inl (inV _ hπ' _ (by omega) h4 (by omega)))
      (X.filter fun x => ¬(x ∈ E ↔ (s₂ (1 - π) ≤ c + 1 - x ∨ s₁ (1 - π) ≤ x + (c + 1))))
      (fun x hx => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hx
        obtain ⟨h3, h4, h5, _⟩ := hX x h1
        exact ⟨h3, h4, h5, h2⟩)
    have h3 : X ⊆ (X.filter fun x => ¬(x ∈ E ↔ (s₂ π ≤ c - x ∨ s₁ π ≤ x + c))) ∪
        (X.filter fun x => ¬(x ∈ E ↔ (s₂ (1 - π) ≤ c + 1 - x ∨ s₁ (1 - π) ≤ x + (c + 1)))) := by
      intro x hx
      obtain ⟨_, _, _, h4⟩ := hX x hx
      rw [mem_union, mem_filter, mem_filter]
      by_contra hc
      rw [not_or, not_and_not_right, not_and_not_right] at hc
      have h5 := hc.1 hx
      have h6 := hc.2 hx
      apply h4
      have e1 : (x ≤ c - s₂ π ∨ s₁ π - c ≤ x) ↔ (s₂ π ≤ c - x ∨ s₁ π ≤ x + c) := by omega
      have e2 : (x ≤ c + 1 - s₂ (1 - π) ∨ s₁ (1 - π) - (c + 1) ≤ x) ↔
        (s₂ (1 - π) ≤ c + 1 - x ∨ s₁ (1 - π) ≤ x + (c + 1)) := by omega
      rw [e1, e2, ← h5, ← h6]
    have h4 := (card_le_card h3).trans (card_union_le _ _)
    have h5 := lishP_sum U s₁ t₁ π
    have h6 := lishP_sum V s₂ t₂ π
    omega
  by_cases hdl : ∃ π, (π = 0 ∨ π = 1) ∧ 2 * D + 4 ≤ s₁ π + s₂ π - 2 * c
  · -- случай 1: промежуток длинный
    left
    obtain ⟨π, hπ, hdl⟩ := hdl
    have hπ' : 1 - π = 0 ∨ 1 - π = 1 := by omega
    have q1 := kU.chS π hπ
    have q2 := kV.chS π hπ
    have q3 := kU.chS _ hπ'
    have q4 := kV.chS _ hπ'
    have q5 := kU.nach π hπ
    have q6 := kV.nach π hπ
    have q7 := kU.nach _ hπ'
    have q8 := kV.nach _ hπ'
    have := razoshlis (ε := (π + c) % 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (rash π hπ) (by omega)
    rw [abs_le, abs_le]
    rcases hπ with rfl | rfl
    · rw [show (1 : ℤ) - 0 = 1 by norm_num] at this
      omega
    · rw [show (1 : ℤ) - 1 = 0 by norm_num] at this
      omega
  · -- случай 2: оба промежутка короткие
    right
    have hθ : ∀ π, π = 0 ∨ π = 1 → s₁ π + s₂ π - 2 * c ≤ 2 * D + 2 := by
      intro π hπ
      have h1 : ¬(2 * D + 4 ≤ s₁ π + s₂ π - 2 * c) := fun h => hdl ⟨π, hπ, h⟩
      have q1 := kU.chS π hπ
      have q2 := kV.chS π hπ
      omega
    -- перекрытие рук на строке c
    have hθ' : ∀ π, π = 0 ∨ π = 1 → 2 - 2 * L₁ ≤ s₁ π + s₂ π - 2 * c := by
      intro π hπ
      have q1 := kU.chS π hπ
      have q2 := kV.chS π hπ
      have q3 := kU.lev π hπ
      have q4 := kV.lev π hπ
      set X := (Icc (s₁ π - c) (c - s₂ π)).filter fun x => (x + c) % 2 = π with hX
      have h1 := schet_niz X (s₁ π - c) (c - s₂ π) (by omega) (by
        intro x h1 h2 h3
        rw [hX, mem_filter, mem_Icc]; omega)
      have h2 := schet_poter X (Icc a b) (otkl E U V c) L₁
        (fun x hx => by rw [hX, mem_filter, mem_Icc] at hx; rw [mem_Icc]; omega)
        (fun x _ => otkl_ge hN hcF x) hL₁ (by
          intro x hx
          rw [hX, mem_filter, mem_Icc] at hx
          unfold otkl
          rw [ind_1 (inU π hπ (x + c) (by omega) (by omega) (by omega)),
            ind_1 (inV π hπ (c - x) (by omega) (by omega) (by omega))]
          unfold ind; split_ifs <;> norm_num)
      omega
    -- сколько столбцов не хватает
    have hE' : b - a + 1 - E.card ≤ 2 * D + L₁ := by
      have hsub : E ⊆ Icc a b := fun x hx => mem_Icc.2 (hE.mezhdu x hx)
      have h0 : ((Icc a b \ E).card : ℤ) = b - a + 1 - E.card := by
        have h := card_sdiff_add_card_eq_card hsub
        rw [Int.card_Icc] at h; omega
      set G : ℤ → Finset ℤ := fun π =>
        (Icc a b).filter fun x => (x + c) % 2 = π ∧ c - s₂ π < x ∧ x < s₁ π - c with hG
      set P := (Icc a b).filter fun x => 1 ≤ otkl E U V c x with hP
      have hGc : ∀ π, π = 0 ∨ π = 1 → ((G π).card : ℤ) ≤ D := by
        intro π hπ
        have q1 := kU.chS π hπ
        have q2 := kV.chS π hπ
        have q3 := hθ π hπ
        have := schet_verh (G π) (c - s₂ π + 2) (s₁ π - c - 2) (2 * D) (by omega) (by omega) (by
          intro x hx
          rw [hG] at hx
          simp only [mem_filter, mem_Icc] at hx
          omega)
        omega
      have hPc := schet_poter P (Icc a b) (otkl E U V c) L₁ (filter_subset _ _)
        (fun x _ => otkl_ge hN hcF x) hL₁ (fun x hx => (mem_filter.1 hx).2)
      have h1 : Icc a b \ E ⊆ (G 0 ∪ G 1) ∪ P := by
        intro x hx
        rw [mem_sdiff] at hx
        obtain ⟨hx1, hx2⟩ := hx
        have hx3 := mem_Icc.1 hx1
        have hpar : ∃ π, (π = 0 ∨ π = 1) ∧ (x + c) % 2 = π := ⟨_, by omega, rfl⟩
        obtain ⟨π, hπ, hxπ⟩ := hpar
        by_cases hg : c - s₂ π < x ∧ x < s₁ π - c
        · have : x ∈ G π := by rw [hG]; exact mem_filter.2 ⟨hx1, hxπ, hg⟩
          rcases hπ with rfl | rfl
          · exact mem_union_left _ (mem_union_left _ this)
          · exact mem_union_left _ (mem_union_right _ this)
        · apply mem_union_right
          rw [hP, mem_filter]
          refine ⟨hx1, ?_⟩
          have g1 := ind_ge U (x + c)
          have g2 := ind_ge V (c - x)
          unfold otkl
          rw [ind_0 hx2]
          by_cases hl : c - s₂ π < x
          · rw [ind_1 (inU π hπ (x + c) hxπ (by omega) (by omega))]; omega
          · rw [ind_1 (inV π hπ (c - x) (by omega) (by omega) (by omega))]; omega
      have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have h3 := hGc 0 (Or.inl rfl)
      have h4 := hGc 1 (Or.inr rfl)
      omega
    -- и сколько строк
    have hsubF : F ⊆ Icc c t := fun y hy => mem_Icc.2 (hF.mezhdu y hy)
    have hF' : ((Icc c t \ F).card : ℤ) ≤ 2 * D + L₁ + e := by
      have h := card_sdiff_add_card_eq_card hsubF
      rw [Int.card_Icc] at h; omega
    -- столбец a: промежуток
    have hφ : ∀ π, π = 0 ∨ π = 1 → s₁ π - t₂ π - 2 * a ≤ 2 * (2 * D + L₁ + e + N₁ + N₂) + 2 := by
      intro π hπ
      have q1 := kU.chS π hπ
      have q2 := kV.chT π hπ
      have q3 := kU.nach π hπ
      have q4 := kV.kon π hπ
      set Y := (Icc (a + t₂ π + 2) (s₁ π - a - 2)).filter fun y => (y + a) % 2 = π with hY
      have h1 := schet_niz Y (a + t₂ π + 2) (s₁ π - a - 2) (by omega) (by
        intro x h1 h2 h3
        rw [hY, mem_filter, mem_Icc]; omega)
      have h2 : Y ⊆ (Y ∩ F) ∪ (Icc c t \ F) := by
        intro y hy
        by_cases hyF : y ∈ F
        · exact mem_union_left _ (mem_inter.2 ⟨hy, hyF⟩)
        · refine mem_union_right _ (mem_sdiff.2 ⟨?_, hyF⟩)
          rw [hY, mem_filter, mem_Icc] at hy
          rw [mem_Icc]; omega
      have h3 := schet_summa (Y ∩ F) (lishnie U s₁ t₁) (lishnie V s₂ t₂) (fun y => a + y) (fun y => y - a)
        (fun _ => 0) (fun i j hij => by simpa using hij) (fun i j hij => by simpa using hij) (by
          intro y hy
          obtain ⟨hy, hyF⟩ := mem_inter.1 hy
          rw [hY, mem_filter, mem_Icc] at hy
          have g1 := ind_ge (lishnie U s₁ t₁) (a + y)
          have g2 := ind_ge (lishnie V s₂ t₂) (y - a)
          rcases hN a haE y hyF with h | h
          · have : a + y ∈ lishnie U s₁ t₁ := by
              rw [lishnie, mem_filter, show (a + y) % 2 = π by omega]
              exact ⟨h, by omega⟩
            rw [ind_1 this]; omega
          · have : y - a ∈ lishnie V s₂ t₂ := by
              rw [lishnie, mem_filter, show (y - a) % 2 = π by omega]
              exact ⟨h, by omega⟩
            rw [ind_1 this]; omega)
      rw [sum_const_zero] at h3
      have h4 := (card_le_card h2).trans (card_union_le _ _)
      omega
    -- столбец a: перекрытие
    have hφ' : ∀ π, π = 0 ∨ π = 1 → 2 - 2 * L₃ ≤ s₁ π - t₂ π - 2 * a := by
      intro π hπ
      have q1 := kU.chS π hπ
      have q2 := kV.chT π hπ
      have q3 := kU.lev π hπ
      have q4 := kV.prav π hπ
      set Y := (Icc (s₁ π - a) (a + t₂ π)).filter fun y => (y + a) % 2 = π with hY
      have h1 := schet_niz Y (s₁ π - a) (a + t₂ π) (by omega) (by
        intro x h1 h2 h3
        rw [hY, mem_filter, mem_Icc]; omega)
      have h2 := schet_poter Y (Icc c t) (fun y => ind U (a + y) + ind V (y - a) - ind F y) L₃
        (fun x hx => by rw [hY, mem_filter, mem_Icc] at hx; rw [mem_Icc]; omega)
        (fun y _ => by
          have g1 := ind_ge U (a + y)
          have g2 := ind_ge V (y - a)
          by_cases hy : y ∈ F
          · rw [ind_1 hy]
            rcases hN a haE y hy with h | h
            · rw [ind_1 h]; omega
            · rw [ind_1 h]; omega
          · rw [ind_0 hy]; omega) hL₃ (by
          intro y hy
          rw [hY, mem_filter, mem_Icc] at hy
          rw [ind_1 (inU π hπ (a + y) (by omega) (by omega) (by omega)),
            ind_1 (inV' π hπ (y - a) (by omega) (by omega) (by omega))]
          unfold ind; split_ifs <;> norm_num)
      omega
    have z0 : (0 : ℤ) = 0 ∨ (0 : ℤ) = 1 := Or.inl rfl
    have z1 : (1 : ℤ) = 0 ∨ (1 : ℤ) = 1 := Or.inr rfl
    have a1 := hθ 0 z0
    have a2 := hθ 1 z1
    have a3 := hθ' 0 z0
    have a4 := hθ' 1 z1
    have a5 := hφ 0 z0
    have a6 := hφ 1 z1
    have a7 := hφ' 0 z0
    have a8 := hφ' 1 z1
    have b0 := hm 0 z0
    have b1 := hm 1 z1
    rw [abs_le, abs_le]
    omega

/-- **Лемма 4**: обе чётности лежат почти на одном месте. -/
theorem lemma_serediny : LemmaSerediny := by
  intro E F U V a b c t m ρ e N₁ N₂ L₁ L₂ L₃ s₁ t₁ s₂ t₂ hN hE hF _ _ hc1 hW hEF he hL₁ hL₂ hL₃ kU kV hN₁ hN₂ hm
  have hL₁0 : 0 ≤ L₁ := (sum_nonneg fun x _ => otkl_ge hN hF.levyj x).trans hL₁
  have hL₂0 : 0 ≤ L₂ := (sum_nonneg fun x _ => otkl_ge hN hc1 x).trans hL₂
  have hN₁0 : 0 ≤ N₁ := le_trans (by positivity) hN₁
  have hN₂0 : 0 ≤ N₂ := le_trans (by positivity) hN₂
  have hL₃0 : 0 ≤ L₃ := by
    refine (sum_nonneg fun y _ => ?_).trans hL₃
    have g1 := ind_ge U (a + y)
    have g2 := ind_ge V (y - a)
    by_cases hy : y ∈ F
    · rw [ind_1 hy]
      rcases hN a hE.levyj y hy with h | h
      · rw [ind_1 h]; omega
      · rw [ind_1 h]; omega
    · rw [ind_0 hy]; omega
  have b0 := hm 0 (Or.inl rfl)
  have b1 := hm 1 (Or.inr rfl)
  have h := serediny_sil E F U V a b c t m ρ e N₁ N₂ L₁ L₂ L₃ _ s₁ t₁ s₂ t₂ hN hE hF hc1 hW hEF hL₁ hL₂ hL₃
    kU kV hN₁ hN₂ hm rfl
  rw [abs_le, abs_le, abs_le, abs_le] at h
  rw [abs_le, abs_le]
  omega

#print axioms serediny_sil
#print axioms lemma_serediny

end Granica.Porog
