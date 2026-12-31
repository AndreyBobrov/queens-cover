import Granica.Porog.Osnova11
import Granica.Porog.Otrazhenie9

/-!
# Лишние у сплошного края (`dokazatelstva/splosh.md`, раздел 2)

`x` это место на нижней строке `c`, `n` номер лишнего: места `x, x+2, ..., x+2n` заняты суммами, `x+2n+2` нет.
Строка `c+n+2`, столбец `x+n`: сумма `x+2n+2+c` свободна, значит, столбец `x+n` не из `E` или `c-(x-2)` из `V`.
-/

namespace Granica.Porog

open Finset

/-- Места строки `c`: сумма занята, столбец не из `E`. -/
private def mestaA (E U : Finset ℤ) (a b c : ℤ) : Finset ℤ := (Icc a b).filter fun p => p + c ∈ U ∧ p ∉ E

/-- Места строки `c`: заняты и сумма, и разность. -/
private def mestaC (U V : Finset ℤ) (a b c : ℤ) : Finset ℤ := (Icc a b).filter fun p => p + c ∈ U ∧ c - p ∈ V

/-- Места строки `c+1`: столбец не из `E`, суммы на `p+1` и `p-1` заняты. -/
private def mestaB (E U : Finset ℤ) (a b c : ℤ) : Finset ℤ :=
  (Icc a b).filter fun p => p ∉ E ∧ p + 1 + c ∈ U ∧ a ≤ p - 1 ∧ p - 1 + c ∈ U

/-- Места строки `c+1`: сумма на `p+1` занята, на `p-1` кусок кончился, разность занята. -/
private def mestaD (U V : Finset ℤ) (a b c : ℤ) : Finset ℤ :=
  (Icc a b).filter fun p => p + 1 + c ∈ U ∧ c - (p - 1) ∈ V ∧ ¬ (a ≤ p - 1 ∧ p - 1 + c ∈ U)

private theorem card_kak_summa (a b : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    (((Icc a b).filter P).card : ℤ) = ∑ p ∈ Icc a b, if P p then 1 else 0 := by
  rw [card_filter]; push_cast; rfl

/-- Потери строки `c` вмещают единицы обоих родов. -/
private theorem vmest_niz {E F U V : Finset ℤ} (hN : Nakryto E F U V) (a b : ℤ) {c : ℤ} (hc : c ∈ F) :
    ((mestaA E U a b c).card : ℤ) + (mestaC U V a b c).card ≤ potStr E U V a b c := by
  unfold mestaA mestaC potStr
  rw [card_kak_summa, card_kak_summa, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have h := fun hp => hN p hp c hc
  unfold otkl ind
  by_cases h1 : p + c ∈ U <;> by_cases h2 : c - p ∈ V <;> by_cases h3 : p ∈ E <;> simp_all

/-- Потери строки `c+1` вмещают свои единицы. -/
private theorem vmest_verh {E F U V : Finset ℤ} (hN : Nakryto E F U V) (a b : ℤ) {c : ℤ} (hc : c + 1 ∈ F) :
    ((mestaB E U a b c).card : ℤ) + (mestaD U V a b c).card ≤ potStr E U V a b (c + 1) := by
  unfold mestaB mestaD potStr
  rw [card_kak_summa, card_kak_summa, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have e1 : p + (c + 1) = p + 1 + c := by ring
  have e2 : c + 1 - p = c - (p - 1) := by ring
  have h : p ∈ E → p + 1 + c ∈ U ∨ c - (p - 1) ∈ V := fun hp => by
    have := hN p hp (c + 1) hc
    rwa [e1, e2] at this
  unfold otkl ind
  rw [e1, e2]
  by_cases h1 : p + 1 + c ∈ U <;> by_cases h2 : c - (p - 1) ∈ V <;> by_cases h3 : p ∈ E <;>
    by_cases h4 : a ≤ p - 1 ∧ p - 1 + c ∈ U <;>
    first
    | exact absurd (h h3) (by tauto)
    | (simp only [h1, h2, h3, h4]; norm_num)

/-- Номер лишнего места. -/
private structure Nomer (U : Finset ℤ) (b c x n : ℤ) : Prop where
  neotr : 0 ≤ n
  zan : ∀ k, 0 ≤ k → k ≤ n → x + 2 * k + c ∈ U
  svob : x + 2 * n + 2 + c ∉ U
  prav : x + 2 * n + 2 ≤ b

private theorem nomer_est {U : Finset ℤ} {b c x w : ℤ} (hx : x + c ∈ U) (h1 : x ≤ w) (h2 : w ≤ b)
    (h3 : (w - x) % 2 = 0) (h4 : w + c ∉ U) : ∃ n, Nomer U b c x n := by
  classical
  have hex : ∃ m : ℕ, x + 2 * (m : ℤ) + c ∉ U := by
    refine ⟨((w - x) / 2).toNat, ?_⟩
    have e : x + 2 * (((w - x) / 2).toNat : ℤ) + c = w + c := by omega
    rw [e]; exact h4
  have hm := Nat.find_spec hex
  have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
  have hle : Nat.find hex ≤ ((w - x) / 2).toNat := by
    apply Nat.find_min' hex
    have e : x + 2 * (((w - x) / 2).toNat : ℤ) + c = w + c := by omega
    rw [e]; exact h4
  generalize Nat.find hex = m at *
  have hm0 : m ≠ 0 := by rintro rfl; apply hm; simpa using hx
  refine ⟨(m : ℤ) - 1, by omega, fun k hk0 hk => ?_, ?_, by omega⟩
  · have := hmin k.toNat (by omega)
    rw [not_not] at this
    have e : ((k.toNat : ℕ) : ℤ) = k := by omega
    rwa [e] at this
  · have e : x + 2 * ((m : ℤ) - 1) + 2 + c = x + 2 * (m : ℤ) + c := by ring
    rw [e]; exact hm

/-- Середина куска и чётность номера определяют место. -/
private theorem nomer_odin {U : Finset ℤ} {b c x n x' n' : ℤ} (h : Nomer U b c x n) (h' : Nomer U b c x' n')
    (hs : x + n = x' + n') (hp : (n - n') % 2 = 0) : x = x' := by
  rcases lt_trichotomy n n' with hl | hl | hl
  · refine absurd (h'.zan ((x + 2 * n + 2 - x') / 2) ?_ ?_) ?_
    · have := h.neotr; omega
    · omega
    · have e : x' + 2 * ((x + 2 * n + 2 - x') / 2) + c = x + 2 * n + 2 + c := by omega
      rw [e]; exact h.svob
  · omega
  · refine absurd (h.zan ((x' + 2 * n' + 2 - x) / 2) ?_ ?_) ?_
    · have := h'.neotr; omega
    · omega
    · have e : x + 2 * ((x' + 2 * n' + 2 - x) / 2) + c = x' + 2 * n' + 2 + c := by omega
      rw [e]; exact h'.svob

/-- Лемма 1: в оборванном куске не больше 17 мест. -/
private theorem nomer_mal {E F U V : Finset ℤ} {a b c x n : ℤ} (hN : Nakryto E F U V)
    (hF : ∀ i, 0 ≤ i → i ≤ 18 → c + i ∈ F) (h8 : potStr E U V a b c ≤ 8) (hx : a ≤ x) (h : Nomer U b c x n) :
    n ≤ 16 := by
  by_contra hn
  have hv := vmest_niz hN a b (c := c) (by simpa using hF 0 (by norm_num) (by norm_num))
  have hpr := h.prav
  -- место номер i (от 0 до 8) от правого конца, строка c + 2i + 2
  have hA : ((Icc (0 : ℤ) 8).filter fun i => x + 2 * n - 2 * i ∉ E).card ≤ (mestaA E U a b c).card := by
    refine card_le_card_of_injOn (fun i => x + 2 * n - 2 * i) (fun i hi => ?_) (fun i _ i' _ he => ?_)
    · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hi
      simp only [mestaA, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_, hi.2⟩
      have := h.zan (n - i) (by omega) (by omega)
      have e : x + 2 * n - 2 * i + c = x + 2 * (n - i) + c := by ring
      rwa [e]
    · simp only at he; omega
  have hC : ((Icc (0 : ℤ) 8).filter fun i => ¬ x + 2 * n - 2 * i ∉ E).card ≤ (mestaC U V a b c).card := by
    refine card_le_card_of_injOn (fun i => x + 2 * n - 4 * i - 2) (fun i hi => ?_) (fun i _ i' _ he => ?_)
    · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq, not_not] at hi
      simp only [mestaC, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_, ?_⟩
      · have := h.zan (n - 2 * i - 1) (by omega) (by omega)
        have e : x + 2 * n - 4 * i - 2 + c = x + 2 * (n - 2 * i - 1) + c := by ring
        rwa [e]
      · rcases hN _ hi.2 _ (hF (2 * i + 2) (by omega) (by omega)) with hu | hu
        · refine absurd hu ?_
          have e : x + 2 * n - 2 * i + (c + (2 * i + 2)) = x + 2 * n + 2 + c := by ring
          rw [e]; exact h.svob
        · have e : c - (x + 2 * n - 4 * i - 2) = c + (2 * i + 2) - (x + 2 * n - 2 * i) := by ring
          rwa [e]
    · simp only at he; omega
  have hs := card_filter_add_card_filter_not (s := Icc (0 : ℤ) 8) (fun i => x + 2 * n - 2 * i ∉ E)
  have h9 : (Icc (0 : ℤ) 8).card = 9 := by simp
  omega

/-- Леммы 1 и 2 для сумм на нижней строке. Края `E` не нужны. -/
theorem lishnie_summy_niz {E F U V : Finset ℤ} {a b c : ℤ} (hN : Nakryto E F U V)
    (hF : ∀ i, 0 ≤ i → i ≤ 18 → c + i ∈ F) (h8 : potStr E U V a b c ≤ 8) :
    ((lishPravo U (a + c) (b + c)).card : ℤ) ≤ potStr E U V a b c + potStr E U V a b (c + 1) + 1 := by
  classical
  have hv := vmest_niz hN a b (c := c) (by simpa using hF 0 (by norm_num) (by norm_num))
  have hv' := vmest_verh hN a b (c := c) (hF 1 (by norm_num) (by norm_num))
  -- все лишние места, кроме, может быть, x = a
  set X : Finset ℤ := (Icc (a + 1) b).filter fun x => ∃ n, Nomer U b c x n with hX
  have hcard : (lishPravo U (a + c) (b + c)).card ≤ X.card + 1 := by
    refine le_trans (card_le_card_of_injOn (t := insert a X) (fun s => s - c) (fun s hs => ?_)
      (fun s _ s' _ he => ?_)) (card_insert_le a X)
    · simp only [lishPravo, coe_filter, mem_inter, mem_Icc, Set.mem_ofPred_eq] at hs
      obtain ⟨⟨hsU, h1, h2⟩, w, hw, hw2, hwU⟩ := hs
      obtain ⟨n, hn⟩ := nomer_est (U := U) (b := b) (c := c) (x := s - c) (w := w - c)
        (by simpa using hsU) (by omega) (by omega) (by omega) (by simpa using hwU)
      simp only [coe_insert, Set.mem_insert_iff, mem_coe, hX, mem_filter, mem_Icc]
      by_cases hsa : s - c = a
      · exact Or.inl hsa
      · exact Or.inr ⟨by omega, n, hn⟩
    · simp only at he; omega
  have hXn : ∀ x ∈ X, ∃ n, Nomer U b c x n := fun x hx => (mem_filter.1 hx).2
  choose! n hn using hXn
  have hXg : ∀ x ∈ X, a + 1 ≤ x ∧ x ≤ b := fun x hx => mem_Icc.1 (mem_filter.1 hx).1
  have hn16 : ∀ x ∈ X, n x ≤ 16 := fun x hx => nomer_mal hN hF h8 (by have := hXg x hx; omega) (hn x hx)
  -- столбец x+n из E: тогда разность на месте x-2 занята
  have hrazn : ∀ x ∈ X, x + n x ∈ E → c - (x - 2) ∈ V := by
    intro x hx hE
    have h0 := (hn x hx).neotr
    have h1 := hn16 x hx
    rcases hN _ hE _ (hF (n x + 2) (by omega) (by omega)) with hu | hu
    · refine absurd hu ?_
      have e : x + n x + (c + (n x + 2)) = x + 2 * n x + 2 + c := by ring
      rw [e]; exact (hn x hx).svob
    · have e : c - (x - 2) = c + (n x + 2) - (x + n x) := by ring
      rwa [e]
  have hx0 : ∀ x ∈ X, x + c ∈ U := fun x hx => by
    simpa using (hn x hx).zan 0 le_rfl (hn x hx).neotr
  -- четыре случая
  have hA : ((X.filter fun x => x + n x ∉ E).filter fun x => n x % 2 = 0).card ≤ (mestaA E U a b c).card := by
    refine card_le_card_of_injOn (fun x => x + n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have h := hn x hx
      have := hXg x hx; have := h.neotr; have := h.prav
      simp only [mestaA, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_, hE⟩
      have := h.zan (n x / 2) (by omega) (by omega)
      have e : x + n x + c = x + 2 * (n x / 2) + c := by omega
      rwa [e]
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
      exact nomer_odin (hn x hx.1.1) (hn x' hx'.1.1) he (by omega)
  have hB : ((X.filter fun x => x + n x ∉ E).filter fun x => ¬ n x % 2 = 0).card ≤ (mestaB E U a b c).card := by
    refine card_le_card_of_injOn (fun x => x + n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have h := hn x hx
      have := hXg x hx; have := h.neotr; have := h.prav
      simp only [mestaB, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨by omega, hE, ?_, by omega, ?_⟩
      · have := h.zan ((n x + 1) / 2) (by omega) (by omega)
        have e : x + n x + 1 + c = x + 2 * ((n x + 1) / 2) + c := by omega
        rwa [e]
      · have := h.zan ((n x - 1) / 2) (by omega) (by omega)
        have e : x + n x - 1 + c = x + 2 * ((n x - 1) / 2) + c := by omega
        rwa [e]
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
      exact nomer_odin (hn x hx.1.1) (hn x' hx'.1.1) he (by omega)
  have hC : ((X.filter fun x => ¬ x + n x ∉ E).filter fun x => a ≤ x - 2 ∧ x - 2 + c ∈ U).card
      ≤ (mestaC U V a b c).card := by
    refine card_le_card_of_injOn (fun x => x - 2) (fun x hx => ?_) (fun x _ x' _ he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq, not_not] at hx
      obtain ⟨⟨hx, hE⟩, h2, h3⟩ := hx
      have := hXg x hx
      simp only [mestaC, coe_filter, mem_Icc, Set.mem_ofPred_eq]
      exact ⟨by omega, h3, hrazn x hx hE⟩
    · simp only at he; omega
  have hD : ((X.filter fun x => ¬ x + n x ∉ E).filter fun x => ¬ (a ≤ x - 2 ∧ x - 2 + c ∈ U)).card
      ≤ (mestaD U V a b c).card := by
    refine card_le_card_of_injOn (fun x => x - 1) (fun x hx => ?_) (fun x _ x' _ he => ?_)
    · simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hx, hE⟩, h2⟩ := hx
      have := hXg x hx
      have e : x - 1 - 1 = x - 2 := by ring
      simp only [mestaD, coe_filter, mem_Icc, Set.mem_ofPred_eq, e, sub_add_cancel]
      exact ⟨by omega, hx0 x hx, hrazn x hx (not_not.1 hE), h2⟩
    · simp only at he; omega
  have s0 := card_filter_add_card_filter_not (s := X) (fun x => x + n x ∉ E)
  have s1 := card_filter_add_card_filter_not (s := X.filter fun x => x + n x ∉ E) (fun x => n x % 2 = 0)
  have s2 := card_filter_add_card_filter_not (s := X.filter fun x => ¬ x + n x ∉ E)
    (fun x => a ≤ x - 2 ∧ x - 2 + c ∈ U)
  omega

/-! ## Отражения -/

private theorem potStr_otr (E U V : Finset ℤ) (a b y : ℤ) :
    potStr (otr E) V U (-b) (-a) y = potStr E U V a b y := by
  unfold potStr
  rw [otr_Icc, otr_sum]
  exact sum_congr rfl fun x _ => otr_otkl E U V y x

private theorem potStr_otr_y (E U V : Finset ℤ) (a b y : ℤ) :
    potStr E (otr V) (otr U) a b (-y) = potStr E U V a b y := by
  unfold potStr
  refine sum_congr rfl fun x _ => ?_
  unfold otkl
  rw [otr_ind, otr_ind]
  have e1 : -(x + -y) = y - x := by ring
  have e2 : -(-y - x) = x + y := by ring
  rw [e1, e2]; ring

private theorem nakryto_otr_y {E F U V : Finset ℤ} (h : Nakryto E F U V) :
    Nakryto E (otr F) (otr V) (otr U) := by
  intro x hx y hy
  rw [otr_mem] at hy
  rw [otr_mem, otr_mem]
  have e1 : -(x + y) = -y - x := by ring
  have e2 : -(y - x) = x + -y := by ring
  rw [e1, e2]
  exact (h x hx _ hy).symm

private theorem lish_otr (S : Finset ℤ) (l r : ℤ) :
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

/-- Обе части для нижней строки, без краёв `E`. -/
private theorem kraj_niz {E F U V : Finset ℤ} {a b c : ℤ} (hN : Nakryto E F U V)
    (hF : ∀ i, 0 ≤ i → i ≤ 18 → c + i ∈ F) (h8 : potStr E U V a b c ≤ 8) :
    ((lishPravo U (a + c) (b + c)).card : ℤ) ≤ potStr E U V a b c + potStr E U V a b (c + 1) + 1 ∧
    ((lishPravo V (c - b) (c - a)).card : ℤ) ≤ potStr E U V a b c + potStr E U V a b (c + 1) + 1 := by
  refine ⟨lishnie_summy_niz hN hF h8, ?_⟩
  have h := lishnie_summy_niz (a := -b) (b := -a) (otr_nakryto hN) hF (by rwa [potStr_otr])
  rw [potStr_otr, potStr_otr] at h
  have e1 : c - b = -b + c := by ring
  have e2 : c - a = -a + c := by ring
  rwa [e1, e2]

/-- **Леммы 1 и 2**, нижняя строка. -/
theorem lemma_kraj_niz : LemmaKrajNiz := fun _ _ _ _ _ _ _ hN _ hF h8 => kraj_niz hN hF h8

/-- **Леммы 1 и 2**, верхняя строка. -/
theorem lemma_kraj_verh : LemmaKrajVerh := by
  intro E F U V a b t hN _ hF h8
  have h := kraj_niz (a := a) (b := b) (c := -t) (nakryto_otr_y hN)
    (fun i h0 h1 => by
      rw [otr_mem]
      have e : -(-t + i) = t - i := by ring
      rw [e]; exact hF i h0 h1)
    (by rwa [potStr_otr_y])
  have e0 : -t + 1 = -(t - 1) := by ring
  rw [e0, potStr_otr_y, potStr_otr_y] at h
  have e1 : a + -t = -(t - a) := by ring
  have e2 : b + -t = -(t - b) := by ring
  have e3 : -t - b = -(b + t) := by ring
  have e4 : -t - a = -(a + t) := by ring
  rw [e1, e2, e3, e4, lish_otr, lish_otr] at h
  exact ⟨h.2, h.1⟩

end Granica.Porog

#print axioms Granica.Porog.lemma_kraj_niz
#print axioms Granica.Porog.lemma_kraj_verh
