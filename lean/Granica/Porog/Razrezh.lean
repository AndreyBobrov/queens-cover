import Granica.Porog.Sborka
import Granica.Porog.Svedenie2

/-!
# Очень разреженный край невозможен (`dokazatelstva/razrezh.md`)

`net_razrezhennyh`: три крайние свободные строки не стоят далеко друг от друга. Условие чётности не нужно.
Всё держится на лемме о двух строках (`lemmaDveStroki`, лемма A1 из `porog12.md`): плохих классов вычетов мало.
-/

namespace Granica.Porog

open Finset

/-- В классе вычетов по модулю `t` на отрезке не больше (b-a)/t+1 мест. -/
private theorem mest_v_klasse {a b t r : ℤ} (ht : 0 < t) :
    (((Icc a b).filter fun x => x % t = r).card : ℤ) ≤ max 0 ((b - a) / t + 1) := by
  rcases (((Icc a b).filter fun x => x % t = r)).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  obtain ⟨u, hu, hmin⟩ := exists_min_image _ id h
  have hu' := mem_filter.1 hu
  have hub := mem_Icc.1 hu'.1
  have hs : ((Icc a b).filter fun x => x % t = r) ⊆ (Icc (0 : ℤ) ((b - a) / t)).image fun i => u + i * t := fun x hx => by
    have hx' := mem_filter.1 hx
    have hxb := mem_Icc.1 hx'.1
    have hle : u ≤ x := hmin x hx
    have hd : t ∣ x - u := Int.ModEq.dvd (hu'.2.trans hx'.2.symm)
    obtain ⟨i, hi⟩ := hd
    refine mem_image.2 ⟨i, mem_Icc.2 ⟨?_, ?_⟩, by rw [mul_comm]; omega⟩
    · by_contra hc
      have : t * i < 0 := mul_neg_of_pos_of_neg ht (by omega)
      omega
    · rw [Int.le_ediv_iff_mul_le ht, mul_comm]; omega
  have h1 := (card_le_card hs).trans card_image_le
  have h2 : 0 ≤ (b - a) / t := Int.ediv_nonneg (by omega) ht.le
  rw [Int.card_Icc] at h1
  have : (((Icc a b).filter fun x => x % t = r).card : ℤ) ≤ (b - a) / t + 1 := by omega
  exact this.trans (le_max_right _ _)

/-- Места отрезка из `n` классов вычетов. -/
private theorem mest_v_klassah {a b t : ℤ} (ht : 0 < t) (hab : a ≤ b) (P : Finset ℤ) (n : ℤ) (hP : (P.card : ℤ) ≤ n) :
    (((Icc a b).filter fun x => x % t ∈ P).card : ℤ) ≤ n * ((b - a) / t + 1) := by
  have h2 : 0 ≤ (b - a) / t := Int.ediv_nonneg (by omega) ht.le
  have h1 : (Icc a b).filter (fun x => x % t ∈ P) ⊆ P.biUnion fun r => (Icc a b).filter fun x => x % t = r := fun x hx => by
    have := mem_filter.1 hx
    exact mem_biUnion.2 ⟨_, this.2, mem_filter.2 ⟨this.1, rfl⟩⟩
  have h3 : (((Icc a b).filter fun x => x % t ∈ P).card : ℤ) ≤ ∑ r ∈ P, ((b - a) / t + 1) := by
    have h4 : (((Icc a b).filter fun x => x % t ∈ P).card : ℤ) ≤ ∑ r ∈ P, (((Icc a b).filter fun x => x % t = r).card : ℤ) := by
      exact_mod_cast (card_le_card h1).trans card_biUnion_le
    refine h4.trans ?_
    exact sum_le_sum fun r _ => (mest_v_klasse ht).trans (by rw [max_eq_right (by omega)])
  rw [sum_const, nsmul_eq_mul] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right hP (by omega))

/-- Плохие классы пары строк `p < q`: на них сумма верхней и разность нижней строки где-нибудь не согласованы. -/
private def plohie (U V : Finset ℤ) (a b p q : ℤ) : Finset ℤ :=
  ((Icc a b).filter fun x => razn U V p q x ≠ 0 ∨ razn U V p q (x - (q - p)) ≠ 0).image (· % (q - p))

private theorem horoshij {U V : Finset ℤ} {a b p q x : ℤ} (hx : x ∈ Icc a b) (h : x % (q - p) ∉ plohie U V a b p q) :
    (x + q ∈ U ↔ p - x ∈ V) ∧ (x + p ∈ U ↔ q - x ∈ V) := by
  have h' : razn U V p q x = 0 ∧ razn U V p q (x - (q - p)) = 0 := by
    by_contra hc
    exact h (mem_image.2 ⟨x, mem_filter.2 ⟨hx, by tauto⟩, rfl⟩)
  unfold razn ind at h'
  rw [show x - (q - p) + q = x + p by ring, show p - (x - (q - p)) = q - x by ring] at h'
  constructor
  · have := h'.1; by_cases h1 : x + q ∈ U <;> by_cases h2 : p - x ∈ V <;> simp_all
  · have := h'.2; by_cases h1 : x + p ∈ U <;> by_cases h2 : q - x ∈ V <;> simp_all

/-- Общая часть: если вне `n` мест сумма и разность крайней строки согласованы, то столбцов не больше 8 + n. -/
private theorem schet {E F U V : Finset ℤ} {a b c : ℤ} {n : ℤ} (hN : Nakryto E F U V) (hE : Kraya E a b) (hab : a < b)
    (hz : zapas E F U V ≤ 4) (hc : c ∈ F) (hmin : ∀ y ∈ F, c ≤ y) (hv : ∃ z ∈ F, c < z) (P : Finset ℤ)
    (hP : (P.card : ℤ) ≤ n) (h : ∀ x ∈ Icc a b, x ∉ P → (x + c ∈ U ↔ c - x ∈ V)) : (E.card : ℤ) ≤ 8 + n := by
  obtain ⟨h1, h2⟩ := lemmaStroka E F U V a b c hN hE hab hc hv
  have h0 : (F.filter (· < c)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; intro y hy; have := hmin y hy; omega
  rw [h0] at h2
  have h3 : ((E \ P).card : ℤ) ≤ ∑ x ∈ Icc a b, otkl E U V c x := by
    have hs : E \ P ⊆ Icc a b := fun x hx => mem_Icc.2 (hE.mezhdu x (mem_sdiff.1 hx).1)
    calc ((E \ P).card : ℤ) = ∑ x ∈ E \ P, 1 := by simp
      _ ≤ ∑ x ∈ E \ P, otkl E U V c x := sum_le_sum fun x hx => by
          have hx' := mem_sdiff.1 hx
          have g := h x (hs hx) hx'.2
          have g' := hN x hx'.1 c hc
          unfold otkl ind
          by_cases q1 : x + c ∈ U <;> by_cases q2 : c - x ∈ V <;> simp_all
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun x hx _ => h1 x hx
  have h4 : E.card ≤ (E \ P).card + P.card := by
    have := card_le_card (show E ⊆ (E \ P) ∪ P from fun x hx => by by_cases q : x ∈ P <;> simp [hx, q])
    exact this.trans (card_union_le _ _)
  have : (E.card : ℤ) ≤ (E \ P).card + P.card := by exact_mod_cast h4
  push_cast at h2
  omega

/-- 4k/t с большим t. -/
private theorem chastnoe {W k t T : ℤ} (hW : W ≤ 4 * k) (hk : 0 ≤ k) (hT : 0 < T) (h : T ≤ t) : W / t ≤ 4 * k / T := by
  have ht : 0 < t := by omega
  rw [Int.le_ediv_iff_mul_le hT]
  rcases le_or_gt 0 (W / t) with h0 | h0
  · have h1 := Int.ediv_mul_le W ht.ne'
    have h2 : W / t * T ≤ W / t * t := mul_le_mul_of_nonneg_left h h0
    omega
  · have : W / t * T < 0 := mul_neg_of_neg_of_pos h0 hT
    omega

/-- **Разреженный край, линии.** `f₀ < f₁ < f₂` три крайние строки из `F`. Промежутки не бывают оба ≥ 59,
а равные не бывают ≥ 33. -/
theorem razrezh_linii (k : ℤ) (E F U V : Finset ℤ) (a b f₀ f₁ f₂ : ℤ) (hk : 587 ≤ k) (hN : Nakryto E F U V)
    (hE : Kraya E a b) (hW : b - a ≤ 4 * k) (hcE : 2 * k ≤ E.card) (hz : zapas E F U V ≤ 4) (h0 : f₀ ∈ F)
    (h1 : f₁ ∈ F) (h2 : f₂ ∈ F) (h01 : f₀ < f₁) (h12 : f₁ < f₂) (hv : ∃ z ∈ F, f₂ < z)
    (hmin : ∀ y ∈ F, y = f₀ ∨ y = f₁ ∨ f₂ ≤ y)
    (h : (59 ≤ f₁ - f₀ ∧ 59 ≤ f₂ - f₁) ∨ (f₂ - f₁ = f₁ - f₀ ∧ 33 ≤ f₁ - f₀)) : False := by
  have hE' : E ⊆ Icc a b := fun x hx => mem_Icc.2 (hE.mezhdu x hx)
  have hWn : 2 * k ≤ b - a + 1 := by
    have := card_le_card hE'
    rw [Int.card_Icc] at this
    omega
  have hab : a < b := by omega
  have c1 : (F.filter (· < f₁)).card ≤ 1 := by
    refine (card_le_card (t := {f₀}) fun y hy => ?_).trans (card_singleton _).le
    have := mem_filter.1 hy
    have := hmin y this.1
    rw [mem_singleton]; omega
  have c2 : (F.filter (· < f₂)).card ≤ 2 := by
    refine (card_le_card (t := {f₀, f₁}) fun y hy => ?_).trans card_le_two
    have := mem_filter.1 hy
    have := hmin y this.1
    rw [mem_insert, mem_singleton]; omega
  obtain ⟨z, hz1, hz2⟩ := hv
  have b1 : ((plohie U V a b f₀ f₁).card : ℤ) ≤ 10 :=
    (lemmaDveStroki E F U V a b f₀ f₁ hN hE hab h0 h1 h01 ⟨f₂, h2, h12⟩).trans (by omega)
  have b2 : ((plohie U V a b f₀ f₂).card : ℤ) ≤ 12 :=
    (lemmaDveStroki E F U V a b f₀ f₂ hN hE hab h0 h2 (by omega) ⟨z, hz1, hz2⟩).trans (by omega)
  have b3 : ((plohie U V a b f₁ f₂).card : ℤ) ≤ 12 :=
    (lemmaDveStroki E F U V a b f₁ f₂ hN hE hab h1 h2 h12 ⟨z, hz1, hz2⟩).trans (by omega)
  have hm : ∀ y ∈ F, f₀ ≤ y := fun y hy => by have := hmin y hy; omega
  set P₁ := (Icc a b).filter fun x => x % (f₁ - f₀) ∈ plohie U V a b f₀ f₁
  have p1 : (P₁.card : ℤ) ≤ 10 * ((b - a) / (f₁ - f₀) + 1) := mest_v_klassah (by omega) hab.le _ _ b1
  by_cases hbig : 59 ≤ f₁ - f₀ ∧ 59 ≤ f₂ - f₁
  · set P₂ := (Icc a b).filter fun x => x % (f₂ - f₀) ∈ plohie U V a b f₀ f₂
    set P₃ := (Icc a b).filter fun x => x % (f₂ - f₁) ∈ plohie U V a b f₁ f₂
    have p2 : (P₂.card : ℤ) ≤ 12 * ((b - a) / (f₂ - f₀) + 1) := mest_v_klassah (by omega) hab.le _ _ b2
    have p3 : (P₃.card : ℤ) ≤ 12 * ((b - a) / (f₂ - f₁) + 1) := mest_v_klassah (by omega) hab.le _ _ b3
    have q1 := chastnoe (t := f₁ - f₀) (T := 59) hW (by omega) (by omega) hbig.1
    have q2 := chastnoe (t := f₂ - f₀) (T := 118) hW (by omega) (by omega) (by omega)
    have q3 := chastnoe (t := f₂ - f₁) (T := 59) hW (by omega) (by omega) hbig.2
    have u : ((P₁ ∪ P₂ ∪ P₃).card : ℤ) ≤ P₁.card + P₂.card + P₃.card := by
      have := (card_union_le (P₁ ∪ P₂) P₃).trans (Nat.add_le_add_right (card_union_le P₁ P₂) _)
      exact_mod_cast this
    have := schet hN hE hab hz h0 hm ⟨f₁, h1, h01⟩ (P₁ ∪ P₂ ∪ P₃) le_rfl fun x hx hn => by
      simp only [mem_union, not_or] at hn
      have g1 := horoshij hx fun q => hn.1.1 (mem_filter.2 ⟨hx, q⟩)
      have g2 := horoshij hx fun q => hn.1.2 (mem_filter.2 ⟨hx, q⟩)
      have g3 := horoshij hx fun q => hn.2 (mem_filter.2 ⟨hx, q⟩)
      rw [g1.2, ← g3.1, g2.1]
    omega
  · have he : f₂ - f₁ = f₁ - f₀ ∧ 33 ≤ f₁ - f₀ ∧ f₁ - f₀ ≤ 58 := by omega
    set t := f₁ - f₀
    have e2 : f₂ - f₀ = 2 * t := by omega
    set Q := (plohie U V a b f₀ f₂).image fun r => (r + t) % (2 * t)
    have hQ : (Q.card : ℤ) ≤ 12 := by
      have : Q.card ≤ (plohie U V a b f₀ f₂).card := card_image_le
      omega
    set P₂ := (Icc a b).filter fun x => x % (2 * t) ∈ Q
    have p2 : (P₂.card : ℤ) ≤ 12 * ((b - a) / (2 * t) + 1) := mest_v_klassah (by omega) hab.le _ _ hQ
    have q1 := chastnoe (t := t) (T := 33) hW (by omega) (by omega) (by omega)
    have q2 := chastnoe (t := 2 * t) (T := 66) hW (by omega) (by omega) (by omega)
    have u : ((P₁ ∪ P₂).card : ℤ) ≤ P₁.card + P₂.card := by exact_mod_cast card_union_le P₁ P₂
    have := schet hN hE hab hz h0 hm ⟨f₁, h1, h01⟩ (P₁ ∪ P₂) le_rfl fun x hx hn => by
      simp only [mem_union, not_or] at hn
      have hxb := mem_Icc.1 hx
      have g1 := horoshij hx fun q => hn.1 (mem_filter.2 ⟨hx, q⟩)
      have kl : ∀ z, z % (2 * t) = (x - t) % (2 * t) → z % (f₂ - f₀) ∉ plohie U V a b f₀ f₂ := fun z hzx q => by
        refine hn.2 (mem_filter.2 ⟨hx, mem_image.2 ⟨_, q, ?_⟩⟩)
        rw [e2, hzx, Int.emod_add_emod, sub_add_cancel]
      have g2 : x + f₁ ∈ U ↔ f₁ - x ∈ V := by
        rcases le_or_gt a (x - t) with r | r
        · have g := (horoshij (mem_Icc.2 ⟨r, by omega⟩) (kl (x - t) rfl)).1
          rwa [show x - t + f₂ = x + f₁ by omega, show f₀ - (x - t) = f₁ - x by omega] at g
        · have g := (horoshij (x := x + t) (mem_Icc.2 ⟨by omega, by omega⟩) (kl (x + t) (by
            rw [show x + t = x - t + 2 * t by ring, Int.add_emod_right]))).2
          rwa [show x + t + f₀ = x + f₁ by omega, show f₂ - (x + t) = f₁ - x by omega] at g
      rw [g1.2, ← g2, g1.1]
    omega

/-- **Край не бывает очень разреженным.** Пусть n = 4k+1 ≥ 2349 и 2k+1 ферзей накрывают доску n×n (условие чётности не
требуется), `f₀ < f₁ < f₂` три самые нижние свободные строки. Тогда неверно, что оба промежутка не меньше 59, и неверно,
что промежутки равны и не меньше 33. Для других краёв то же следует из симметрии доски.
English: for n = 4k+1 ≥ 2349 and any 2k+1 queens dominating the n×n board (no parity condition), the three lowest empty
rows cannot have both gaps ≥ 59, nor two equal gaps ≥ 33. No unproved hypotheses. -/
theorem net_razrezhennyh (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : C.card = 2 * k + 1)
    (hN : Nakryvaet (4 * k + 1) C) (f₀ f₁ f₂ : ℤ) (h0 : f₀ ∈ svobStroki k C) (h1 : f₁ ∈ svobStroki k C)
    (h2 : f₂ ∈ svobStroki k C) (h01 : f₀ < f₁) (h12 : f₁ < f₂)
    (hmin : ∀ y ∈ svobStroki k C, y = f₀ ∨ y = f₁ ∨ f₂ ≤ y)
    (h : (59 ≤ f₁ - f₀ ∧ 59 ≤ f₂ - f₁) ∨ (f₂ - f₁ = f₁ - f₀ ∧ 33 ≤ f₁ - f₀)) : False := by
  have cE : 2 * k ≤ (svobStolbtsy k C).card := svob_razmer k C _ hC
  have cF : 2 * k ≤ (svobStroki k C).card := svob_razmer k C _ hC
  have cU : (zanSummy k C).card ≤ 2 * k + 1 := hC ▸ card_image_le
  have cV : (zanRaznosti C).card ≤ 2 * k + 1 := hC ▸ card_image_le
  have ne : (svobStolbtsy k C).Nonempty := card_pos.1 (by omega)
  have hE : Kraya (svobStolbtsy k C) ((svobStolbtsy k C).min' ne) ((svobStolbtsy k C).max' ne) :=
    ⟨min'_mem _ _, max'_mem _ _, fun x hx => ⟨min'_le _ _ hx, le_max' _ _ hx⟩⟩
  have l := mem_Icc.1 (mem_sdiff.1 hE.levyj).1
  have r := mem_Icc.1 (mem_sdiff.1 hE.pravyj).1
  refine razrezh_linii k _ _ _ _ _ _ f₀ f₁ f₂ (by exact_mod_cast hk) (svob_nakryto k C hN) hE (by omega)
    (by exact_mod_cast cE) (by unfold zapas; omega) h0 h1 h2 h01 h12 ?_ hmin h
  by_contra hc
  push Not at hc
  have : svobStroki k C ⊆ {f₀, f₁, f₂} := fun y hy => by
    have := hmin y hy; have := hc y hy
    simp only [mem_insert, mem_singleton]; omega
  have := (card_le_card this).trans card_le_three
  omega

end Granica.Porog

#print axioms Granica.Porog.net_razrezhennyh
