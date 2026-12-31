import Granica.Porog.Osnova9
import Granica.Porog.PolovinaSil

/-!
# Лемма H, шаг 3: одна пара классов (porog400.md, раздел 5, неравенство (1'))

Каждое место `x` класса `r` с G(x) = -1 даёт занятую разность `p - x`. Кроме мест с потерями (их не больше
одного), там стоит свободный столбец, поэтому `e ≤ x` и `p - x ≤ p - e`. Дальше `LemmaPolovinaSil` для классов
`A_ρ` и `B'_j`, где `B'` строки не ниже `p`.
-/

namespace Granica.Porog

open Finset

private theorem otkl_o {A B S D : Finset ℤ} (hN : Nakryto A B S D) {y : ℤ} (hy : y ∈ B) (x : ℤ) :
    0 ≤ otkl A S D y x := by
  have h := hN x
  unfold otkl ind
  by_cases hx : x ∈ A
  · rcases h hx y hy with h | h <;> simp only [h, hx, ite_true] <;> split_ifs <;> omega
  · simp only [hx, ite_false]; split_ifs <;> omega

private theorem ost_o {x y m : ℤ} (h : m ∣ x - y) : x % m = y % m :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)

/-- G = -1 значит, что разность строки `p` занята. -/
private theorem minus_raznost {S D : Finset ℤ} {p q x : ℤ} (h : razn S D p q x = -1) : p - x ∈ D := by
  unfold razn ind at h
  by_contra hd
  simp only [hd, ite_false] at h
  split_ifs at h <;> omega

/-- Без потери на таком месте стоит свободный столбец. -/
private theorem minus_stolbets {A S D : Finset ℤ} {p x : ℤ} (hd : p - x ∈ D) (h : otkl A S D p x = 0) :
    x ∈ A := by
  unfold otkl ind at h
  by_contra ha
  simp only [hd, ha, ite_true, ite_false] at h
  split_ifs at h <;> omega

/-- Места с G = -1 вкладываются в класс разностей. -/
private theorem vlozhenie {S D M : Finset ℤ} {a b p m r : ℤ} {t : ℤ} (hM : M ⊆ minusy S D a b p m r)
    (ht : ∀ x ∈ M, p - x ≤ t) :
    M.card ≤ ((klass D m ((p - r) % m)).filter (· ≤ t)).card := by
  refine card_le_card_of_injOn (fun x => p - x) (fun x hx => ?_) fun x _ y _ h => by
    have h' : p - x = p - y := h
    omega
  have h1 := mem_filter.1 (hM hx)
  have h2 := (mem_filter.1 h1.1).2
  refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨minus_raznost h1.2, ?_⟩, ht x hx⟩)
  exact ost_o ⟨-(x / m), by have := Int.emod_add_mul_ediv x m; rw [h2] at this; linarith⟩

/-- Мест с потерями среди минусов не больше одного. -/
private theorem minusy_schet {A B S D : Finset ℤ} (hN : Nakryto A B S D) {a b p m r : ℤ} (hp : p ∈ B)
    (hl : ∑ x ∈ mesta a b m r, otkl A S D p x ≤ 1) :
    (minusy S D a b p m r).card ≤ 1 + ((minusy S D a b p m r).filter fun x => otkl A S D p x = 0).card := by
  have h1 : (((minusy S D a b p m r).filter fun x => ¬otkl A S D p x = 0).card : ℤ)
      ≤ ∑ x ∈ mesta a b m r, otkl A S D p x := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg
      ((filter_subset _ _).trans (filter_subset _ _)) fun x _ _ => otkl_o hN hp x)
    have h2 := (mem_filter.1 hx).2
    have h3 := otkl_o hN hp x
    push_cast
    omega
  have h4 := card_filter_add_card_filter_not (s := minusy S D a b p m r) (fun x => otkl A S D p x = 0)
  omega

theorem lemma_odna_para : LemmaOdnaPara := by
  intro k A B S D a b p m r ρ e hN hp hm _ _ _ _ he heρ hel hl
  -- прямой счёт: минусов не больше, чем разностей в классе
  have hU : (minusy S D a b p m r).card ≤ (klass D m ((p - r) % m)).card := by
    refine (vlozhenie (Subset.refl _) (t := p - a) fun x hx => ?_).trans (card_filter_le _ _)
    have := mem_Icc.1 (mem_filter.1 (mem_filter.1 hx).1).1
    omega
  have hm0 : 0 ≤ m := by omega
  have hD : m * ((klass D m ((p - r) % m)).card : ℤ) - 2 * k ≤ izbyt k D m ((p - r) % m) := le_max_right _ _
  have hS : m * ((klass S m ((p - r + 2 * ρ) % m)).card : ℤ) - 2 * k ≤ izbyt k S m ((p - r + 2 * ρ) % m) :=
    le_max_right _ _
  have hA : 2 * k - m * ((klass A m ρ).card : ℤ) ≤ nedost k A m ρ := le_max_right _ _
  have hB : 2 * k - m * ((klass (B.filter (p ≤ ·)) m ((p - r + ρ) % m)).card : ℤ)
      ≤ nedost k (B.filter (p ≤ ·)) m ((p - r + ρ) % m) := le_max_right _ _
  have hD0 : 0 ≤ izbyt k D m ((p - r) % m) := le_max_left _ _
  have hS0 : 0 ≤ izbyt k S m ((p - r + 2 * ρ) % m) := le_max_left _ _
  have hA0 : 0 ≤ nedost k A m ρ := le_max_left _ _
  have hB0 : 0 ≤ nedost k (B.filter (p ≤ ·)) m ((p - r + ρ) % m) := le_max_left _ _
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  rcases (klass (B.filter (p ≤ ·)) m ((p - r + ρ) % m)).eq_empty_or_nonempty with h0 | hF
  · -- строк нужного класса выше `p` нет: хватает прямого счёта
    rw [h0, card_empty, Nat.cast_zero, mul_zero] at hB
    have h1 := mul_le_mul_of_nonneg_left (Int.ofNat_le.2 hU) hm0
    linarith
  · have hE : (klass A m ρ).Nonempty := ⟨e, mem_filter.2 ⟨he, heρ⟩⟩
    have hN' : Nakryto (klass A m ρ) (klass (B.filter (p ≤ ·)) m ((p - r + ρ) % m))
        (klass S m ((p - r + 2 * ρ) % m)) (klass D m ((p - r) % m)) := by
      intro x hx y hy
      obtain ⟨hx, hxρ⟩ := mem_filter.1 hx
      obtain ⟨hy, hyj⟩ := mem_filter.1 hy
      obtain ⟨c, hc⟩ := Int.ModEq.dvd (show ρ % m = x % m by rw [← hxρ, Int.emod_emod])
      obtain ⟨d, hd⟩ := Int.ModEq.dvd (show (p - r + ρ) % m = y % m from hyj.symm)
      rcases hN x hx y (mem_filter.1 hy).1 with h | h
      · exact Or.inl (mem_filter.2 ⟨h, ost_o ⟨c + d, by rw [mul_add]; linarith⟩⟩)
      · exact Or.inr (mem_filter.2 ⟨h, ost_o ⟨d - c, by rw [mul_sub]; linarith⟩⟩)
    have hc : p ≤ (klass (B.filter (p ≤ ·)) m ((p - r + ρ) % m)).min' hF :=
      (mem_filter.1 (mem_filter.1 (min'_mem _ hF)).1).2
    have ha : (klass A m ρ).min' hE ≤ e := min'_le _ _ (mem_filter.2 ⟨he, heρ⟩)
    -- минусы без потерь дают разности не больше c - a
    have hV := vlozhenie (S := S) (D := D) (a := a) (b := b) (p := p) (m := m) (r := r)
      (filter_subset (fun x => otkl A S D p x = 0) _)
      (t := (klass (B.filter (p ≤ ·)) m ((p - r + ρ) % m)).min' hF - (klass A m ρ).min' hE) fun x hx => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hx
        obtain ⟨h3, h4⟩ := mem_filter.1 h1
        have := hel x (minus_stolbets (minus_raznost h4) h2) (mem_filter.1 h3).2
        omega
    have hM := minusy_schet hN hp hl
    obtain ⟨h1, h2⟩ := lemma_polovina_sil _ _ _ _ _ _ _ _ hN'
      ⟨min'_mem _ hE, max'_mem _ hE, fun x hx => ⟨min'_le _ x hx, le_max' _ x hx⟩⟩
      ⟨min'_mem _ hF, max'_mem _ hF, fun x hx => ⟨min'_le _ x hx, le_max' _ x hx⟩⟩
    unfold zapas at h1 h2
    rcases le_or_gt ((klass A m ρ).max' hE - (klass A m ρ).min' hE)
      ((klass (B.filter (p ≤ ·)) m ((p - r + ρ) % m)).max' hF
        - (klass (B.filter (p ≤ ·)) m ((p - r + ρ) % m)).min' hF) with h | h
    · have h3 : 2 * ((minusy S D a b p m r).card : ℤ) ≤ 2 * (klass D m ((p - r) % m)).card
          + (klass S m ((p - r + 2 * ρ) % m)).card - (klass A m ρ).card
          - (klass (B.filter (p ≤ ·)) m ((p - r + ρ) % m)).card + 5 := by
        have := (h1 h).1
        omega
      have h4 := mul_le_mul_of_nonneg_left h3 hm0
      linarith
    · have h3 : 2 * ((minusy S D a b p m r).card : ℤ) ≤ 3 * (klass D m ((p - r) % m)).card
          + 2 * (klass S m ((p - r + 2 * ρ) % m)).card - (klass A m ρ).card
          - 3 * (klass (B.filter (p ≤ ·)) m ((p - r + ρ) % m)).card + 6 := by
        have := (h2 h).1
        omega
      have h4 := mul_le_mul_of_nonneg_left h3 hm0
      linarith

end Granica.Porog

#print axioms Granica.Porog.lemma_odna_para
