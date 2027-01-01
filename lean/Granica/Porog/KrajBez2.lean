import Granica.Porog.UgolSploshnoj3

/-!
# Край без прогрессий: общие леммы (`dokazatelstva/kraj-bez-progressij.md`, раздел 3)

* `Nar`: набор линий нарушителя вместе с тем, что о нём уже доказано (нет пустых классов, нет сплошных углов). Отражения и
  обмен осей переводят `Nar` в `Nar`, поэтому теоремы о нижнем крае верны для всех четырёх.
* `kuski_klass`: лемма о кусках для одного класса столбцов по модулю 2d. Платит только этот класс на строке `f` и соседний
  на строке `f+d`. Из-за этого потери не считаются дважды, и запаса хватает без таблиц.
* `razmery_klassov`, `lemma_K`: сколько разностей одного класса может стоять на строке.
* `hvK`, `hv_zan`: хвост это начало класса: ряд занятых разностей от левого края через 2d.
* `baza_est`: строка, за которой дыры стоят не гуще чем через одну, а ниже свободных не больше двух на дыру. Заменяет
  таблицу худших рисунков из текста.
-/

namespace Granica.Porog

open Finset

/-! ## Нарушитель -/

/-- Набор линий нарушителя с краями, вместе с доказанным о нём. -/
structure Nar (k : ℕ) (E F U V : Finset ℤ) (a b c t : ℤ) : Prop where
  nab : Nabor k E F U V a b c t
  nep : ∀ q : ℤ, 2 ≤ q → 3 * q ^ 2 + 19 ≤ k → pustyhKlassov E q = 0 ∧ pustyhKlassov F q = 0
  net : ¬ (Ryad V (c - a) 125 ∨ Ryad U (b + c) 125 ∨ Ryad U (a + t) 125 ∨ Ryad V (t - b) 125)

private lemma pustyh_otrazh {A : Finset ℤ} {m : ℤ} (hm : 1 ≤ m) (h : pustyhKlassov A m = 0) : pustyhKlassov (otr A) m = 0 := by
  unfold pustyhKlassov at h ⊢
  rw [card_eq_zero, filter_eq_empty_iff] at h ⊢
  intro r hr he
  have h1 := (otr_klass_nonempty A hr).2 (ne_empty_iff_nonempty.1 (h (otr_ost_mem r hm)))
  rw [he] at h1
  exact not_nonempty_empty h1

private lemma ryad_sdvig {W : Finset ℤ} {v₀ v₁ M : ℤ} (h : Ryad W v₀ M) (hv : v₁ = v₀) : Ryad W v₁ M := hv ▸ h

private lemma ryad_iz_otr {W : Finset ℤ} {v₀ v₁ M : ℤ} (h : Ryad (otr W) v₀ M) (hv : v₁ = -v₀) : Ryad W v₁ M := fun j hj => by
  have h1 := h (-j) (by rwa [abs_neg])
  rw [otr_mem] at h1
  rwa [hv, show -v₀ + j = -(v₀ + -j) by ring]

lemma Nar.otr_x {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (h : Nar k E F U V a b c t) : Nar k (otr E) F V U (-b) (-a) c t where
  nab := h.nab.otr_x
  nep := fun q h1 h2 => ⟨pustyh_otrazh (by omega) (h.nep q h1 h2).1, (h.nep q h1 h2).2⟩
  net := fun r => h.net (by
    rcases r with r | r | r | r
    · exact Or.inr (Or.inl (ryad_sdvig r (by ring)))
    · exact Or.inl (ryad_sdvig r (by ring))
    · exact Or.inr (Or.inr (Or.inr (ryad_sdvig r (by ring))))
    · exact Or.inr (Or.inr (Or.inl (ryad_sdvig r (by ring)))))

lemma Nar.obmen {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (h : Nar k E F U V a b c t) : Nar k F E U (otr V) c t a b where
  nab := h.nab.obmen
  nep := fun q h1 h2 => (h.nep q h1 h2).symm
  net := fun r => h.net (by
    rcases r with r | r | r | r
    · exact Or.inl (ryad_iz_otr r (by ring))
    · exact Or.inr (Or.inr (Or.inl (ryad_sdvig r (by ring))))
    · exact Or.inr (Or.inl (ryad_sdvig r (by ring)))
    · exact Or.inr (Or.inr (Or.inr (ryad_iz_otr r (by ring)))))

lemma Nar.otr_y {k : ℕ} {E F U V : Finset ℤ} {a b c t : ℤ} (h : Nar k E F U V a b c t) :
    Nar k E (otr F) (otr V) (otr U) a b (-t) (-c) := h.obmen.otr_x.obmen

/-- Нарушитель на доске даёт `Nar`. -/
theorem nar_doski {k : ℕ} {C : Finset (ℤ × ℤ)} (hk : 587 ≤ k) (hC : Narushitel k C) {a b c t : ℤ}
    (hA : Kraya (svobStolbtsy k C) a b) (hB : Kraya (svobStroki k C) c t) :
    Nar k (svobStolbtsy k C) (svobStroki k C) (zanSummy k C) (zanRaznosti C) a b c t where
  nab := ⟨svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2, hA, hB⟩
  nep := fun q h1 h2 => NetPustyh.net_pustyh_obshchee svedenie2 k C q hC (by omega) h2
  net := fun r => by
    have sS : ∀ u ∈ zanSummy k C, ∃ q ∈ C, u = q.1 + q.2 - 4 * k := fun u hu => by
      obtain ⟨q, hq, h⟩ := mem_image.1 hu; exact ⟨q, hq, h.symm⟩
    have sD : ∀ u ∈ zanRaznosti C, ∃ q ∈ C, u = q.2 - q.1 := fun u hu => by
      obtain ⟨q, hq, h⟩ := mem_image.1 hu; exact ⟨q, hq, h.symm⟩
    rcases r with r | r | r | r
    · refine net_sploshnogo_ugla k C hk hC 1 1 a c (Or.inl rfl) (Or.inl rfl) hA.levyj
        (fun x hx => by have := hA.mezhdu x hx; omega) hB.levyj (fun y hy => by have := hB.mezhdu y hy; omega) fun j hj => ?_
      obtain ⟨q, hq, h⟩ := sD _ (r j hj)
      exact mem_image.2 ⟨q, hq, by linarith⟩
    · refine net_sploshnogo_ugla k C hk hC (-1) 1 b c (Or.inr rfl) (Or.inl rfl) hA.pravyj
        (fun x hx => by have := hA.mezhdu x hx; omega) hB.levyj (fun y hy => by have := hB.mezhdu y hy; omega) fun j hj => ?_
      obtain ⟨q, hq, h⟩ := sS _ (r j hj)
      exact mem_image.2 ⟨q, hq, by linarith⟩
    · refine net_sploshnogo_ugla k C hk hC 1 (-1) a t (Or.inl rfl) (Or.inr rfl) hA.levyj
        (fun x hx => by have := hA.mezhdu x hx; omega) hB.pravyj (fun y hy => by have := hB.mezhdu y hy; omega) fun j hj => ?_
      obtain ⟨q, hq, h⟩ := sS _ (r (-j) (by rwa [abs_neg]))
      exact mem_image.2 ⟨q, hq, by linarith⟩
    · refine net_sploshnogo_ugla k C hk hC (-1) (-1) b t (Or.inr rfl) (Or.inr rfl) hA.pravyj
        (fun x hx => by have := hA.mezhdu x hx; omega) hB.pravyj (fun y hy => by have := hB.mezhdu y hy; omega) fun j hj => ?_
      obtain ⟨q, hq, h⟩ := sD _ (r (-j) (by rwa [abs_neg]))
      exact mem_image.2 ⟨q, hq, by linarith⟩

/-! ## Потери одного класса -/

/-- Потери строки `y` на столбцах, сравнимых с `r` по модулю `m`. -/
def potK (E U V : Finset ℤ) (a b y m r : ℤ) : ℤ := ∑ x ∈ (Icc a b).filter fun x => m ∣ x - r, otkl E U V y x

lemma otkl_ge {E F U V : Finset ℤ} (hN : Nakryto E F U V) {y : ℤ} (hy : y ∈ F) (x : ℤ) : 0 ≤ otkl E U V y x := by
  rw [← poterya_stroka hy]; exact poterya_neotr hN _

lemma potK_ge {E F U V : Finset ℤ} (hN : Nakryto E F U V) {y : ℤ} (hy : y ∈ F) (a b m r : ℤ) : 0 ≤ potK E U V a b y m r :=
  sum_nonneg fun x _ => otkl_ge hN hy x

lemma potK_le {E F U V : Finset ℤ} (hN : Nakryto E F U V) {y : ℤ} (hy : y ∈ F) (a b m r : ℤ) :
    potK E U V a b y m r ≤ potStr E U V a b y :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => otkl_ge hN hy x

/-- Две чётности вместе. -/
lemma potK_dve (E U V : Finset ℤ) (a b y r : ℤ) : potK E U V a b y 2 r + potK E U V a b y 2 (r + 1) = potStr E U V a b y := by
  unfold potK potStr
  rw [← sum_filter_add_sum_filter_not (Icc a b) fun x => (2 : ℤ) ∣ x - r]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext x; simp only [mem_filter]
  exact and_congr_right fun _ => by omega

/-- Занятые столбцы класса, на которых строка `y` накрыта, это потери этого класса. -/
lemma mesta_potK {E F U V X : Finset ℤ} (hN : Nakryto E F U V) {a b y m r : ℤ} (hy : y ∈ F)
    (hX : ∀ x ∈ X, a ≤ x ∧ x ≤ b ∧ m ∣ x - r) (h : ∀ x ∈ X, x ∉ E ∧ (x + y ∈ U ∨ y - x ∈ V)) :
    (X.card : ℤ) ≤ potK E U V a b y m r := by
  unfold potK
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (fun x hx => mem_filter.2 ⟨mem_Icc.2 ⟨(hX x hx).1, (hX x hx).2.1⟩, (hX x hx).2.2⟩) fun x _ _ => otkl_ge hN hy x)
  obtain ⟨h1, h2⟩ := h x hx
  unfold otkl ind
  rcases h2 with h2 | h2 <;> simp only [h1, h2, ite_true, ite_false] <;> split_ifs <;> simp

/-! ## Лемма о кусках для одного класса

Счёт единиц тот же, что в `KuskiDyry.lean`, но места разнесены по классам. -/

private def kA (E V S : Finset ℤ) (c : ℤ) : Finset ℤ := S.filter fun p => c - p ∈ V ∧ p ∉ E
private def kC (U V S : Finset ℤ) (c : ℤ) : Finset ℤ := S.filter fun p => p + c ∈ U ∧ c - p ∈ V
private def kB (E V S : Finset ℤ) (b c d : ℤ) : Finset ℤ :=
  S.filter fun p => p ∉ E ∧ c - (p - d) ∈ V ∧ p + d ≤ b ∧ c - (p + d) ∈ V
private def kD (U V S : Finset ℤ) (b c d : ℤ) : Finset ℤ :=
  S.filter fun p => c - (p - d) ∈ V ∧ p + d + c ∈ U ∧ ¬ (p + d ≤ b ∧ c - (p + d) ∈ V)

private theorem card_sum_S (S : Finset ℤ) (P : ℤ → Prop) [DecidablePred P] :
    ((S.filter P).card : ℤ) = ∑ p ∈ S, if P p then 1 else 0 := by
  rw [card_filter]; push_cast; rfl

private theorem vmest1 {E F U V : Finset ℤ} (hN : Nakryto E F U V) (S : Finset ℤ) {c : ℤ} (hc : c ∈ F) :
    ((kA E V S c).card : ℤ) + (kC U V S c).card ≤ ∑ p ∈ S, otkl E U V c p := by
  unfold kA kC
  rw [card_sum_S, card_sum_S, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have h := fun hp => hN p hp c hc
  unfold otkl ind
  by_cases h1 : p + c ∈ U <;> by_cases h2 : c - p ∈ V <;> by_cases h3 : p ∈ E <;> simp_all

/-- Единицы потерь двух видов в местах множества `S`: занятый столбец с разностью и место, где заняты и сумма, и разность.
Если они попали в одно место, там потеря 2. -/
theorem dve_edinitsy {E F U V : Finset ℤ} (hN : Nakryto E F U V) {S X Y : Finset ℤ} {c : ℤ} (hc : c ∈ F) (hX : X ⊆ S)
    (hY : Y ⊆ S) (h1 : ∀ x ∈ X, x ∉ E ∧ c - x ∈ V) (h2 : ∀ y ∈ Y, y + c ∈ U ∧ c - y ∈ V) :
    (X.card : ℤ) + Y.card ≤ ∑ p ∈ S, otkl E U V c p := by
  have h3 := vmest1 hN S hc
  have h4 : X.card ≤ (kA E V S c).card := card_le_card fun x hx => mem_filter.2 ⟨hX hx, (h1 x hx).2, (h1 x hx).1⟩
  have h5 : Y.card ≤ (kC U V S c).card := card_le_card fun y hy => mem_filter.2 ⟨hY hy, h2 y hy⟩
  omega

private theorem vmest2 {E F U V : Finset ℤ} (hN : Nakryto E F U V) (S : Finset ℤ) (b : ℤ) {c d : ℤ} (hc : c + d ∈ F) :
    ((kB E V S b c d).card : ℤ) + (kD U V S b c d).card ≤ ∑ p ∈ S, otkl E U V (c + d) p := by
  unfold kB kD
  rw [card_sum_S, card_sum_S, ← sum_add_distrib]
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

/-- Хорошие места класса `r` вкладываются в потери строки `c` на классе `r` и строки `c+d` на классе `r+d`. -/
private theorem horoshie_klass {E F U V : Finset ℤ} {a b c d r : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hc : c ∈ F)
    (hcd : c + d ∈ F) (X : Finset ℤ) (n : ℤ → ℤ) (hn : ∀ x ∈ X, Nomer V a c d x (n x)) (hb : ∀ x ∈ X, x ≤ b - d)
    (hr : ∀ x ∈ X, 2 * d ∣ x - r) (hF : ∀ x ∈ X, c + (n x + 2) * d ∈ F) :
    (X.card : ℤ) ≤ potK E U V a b c (2 * d) r + potK E U V a b (c + d) (2 * d) (r + d) := by
  classical
  unfold potK
  set S₁ := (Icc a b).filter fun x => 2 * d ∣ x - r with hS₁
  set S₂ := (Icc a b).filter fun x => 2 * d ∣ x - (r + d) with hS₂
  have hv := vmest1 hN S₁ hc
  have hv' := vmest2 hN S₂ b hcd
  have hg : ∀ x ∈ X, a ≤ x - d * n x - d ∧ x - d * n x ≤ x ∧ a ≤ x := fun x hx => by
    have h := hn x hx
    have h0 := h.neotr
    have h1 := h.lev
    have h2 : 0 ≤ d * n x := mul_nonneg (by omega) h0
    have e : x - 2 * d * (n x + 1) = x - 2 * (d * n x) - 2 * d := by ring
    rw [e] at h1
    omega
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
  have hA : ((X.filter fun x => x - d * n x ∉ E).filter fun x => n x % 2 = 0).card ≤ (kA E V S₁ c).card := by
    refine card_le_card_of_injOn (fun x => x - d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · obtain ⟨hx1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hx, hE⟩ := mem_filter.1 hx1
      have h := hn x hx
      have := hg x hx; have := hb x hx; have := h.neotr
      obtain ⟨m, hm⟩ : ∃ m, n x = 2 * m := ⟨n x / 2, by omega⟩
      have e : x - d * n x = x - 2 * d * m := by rw [hm]; ring
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), ?_⟩, ?_, hE⟩)
      · dsimp only
        rw [e, show x - 2 * d * m - r = x - r - 2 * d * m by ring]
        exact dvd_sub (hr x hx) (dvd_mul_right _ _)
      · dsimp only; rw [e]; exact h.zan m (by omega) (by omega)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hx')
      exact nomer_stolb (hn x (mem_filter.1 h1).1) (hn x' (mem_filter.1 h3).1) he (by omega)
  have hB : ((X.filter fun x => x - d * n x ∉ E).filter fun x => ¬ n x % 2 = 0).card ≤ (kB E V S₂ b c d).card := by
    refine card_le_card_of_injOn (fun x => x - d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · obtain ⟨hx1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hx, hE⟩ := mem_filter.1 hx1
      have h := hn x hx
      have := hg x hx; have := hb x hx; have := h.neotr
      obtain ⟨m, hm⟩ : ∃ m, n x = 2 * m + 1 := ⟨n x / 2, by omega⟩
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), ?_⟩, hE, ?_, by dsimp only; omega, ?_⟩)
      · dsimp only
        rw [show x - d * n x - (r + d) = x - r - 2 * d * (m + 1) by rw [hm]; ring]
        exact dvd_sub (hr x hx) (dvd_mul_right _ _)
      · dsimp only
        rw [show x - d * n x - d = x - 2 * d * (m + 1) by rw [hm]; ring]
        exact h.zan (m + 1) (by omega) (by omega)
      · dsimp only
        rw [show x - d * n x + d = x - 2 * d * m by rw [hm]; ring]
        exact h.zan m (by omega) (by omega)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hx')
      exact nomer_stolb (hn x (mem_filter.1 h1).1) (hn x' (mem_filter.1 h3).1) he (by omega)
  have hC : ((X.filter fun x => ¬ x - d * n x ∉ E).filter fun x => x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V).card
      ≤ (kC U V S₁ c).card := by
    refine card_le_card_of_injOn (fun x => x + 2 * d) (fun x hx => ?_) (fun x _ x' _ he => add_left_injective _ he)
    obtain ⟨hx1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨hx, hE⟩ := mem_filter.1 hx1
    have := hg x hx
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), ?_⟩, hsum x hx (not_not.1 hE), h3⟩)
    dsimp only
    rw [show x + 2 * d - r = x - r + 2 * d by ring]
    exact dvd_add (hr x hx) dvd_rfl
  have hD : ((X.filter fun x => ¬ x - d * n x ∉ E).filter
      fun x => ¬ (x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V)).card ≤ (kD U V S₂ b c d).card := by
    refine card_le_card_of_injOn (fun x => x + d) (fun x hx => ?_) (fun x _ x' _ he => add_left_injective _ he)
    obtain ⟨hx1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨hx, hE⟩ := mem_filter.1 hx1
    have := hg x hx; have := hb x hx
    have e : x + d + d = x + 2 * d := by ring
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), ?_⟩, ?_, ?_, ?_⟩)
    · dsimp only
      rw [show x + d - (r + d) = x - r by ring]
      exact hr x hx
    · dsimp only; rw [add_sub_cancel_right]; exact hx0 x hx
    · dsimp only; rw [e]; exact hsum x hx (not_not.1 hE)
    · dsimp only; rw [e]; exact h2
  have s0 := card_filter_add_card_filter_not (s := X) (fun x => x - d * n x ∉ E)
  have s1 := card_filter_add_card_filter_not (s := X.filter fun x => x - d * n x ∉ E) (fun x => n x % 2 = 0)
  have s2 := card_filter_add_card_filter_not (s := X.filter fun x => ¬ x - d * n x ∉ E)
    (fun x => x + 2 * d ≤ b ∧ c - (x + 2 * d) ∈ V)
  omega

/-- Внутренние места одного класса столбцов по модулю 2d. -/
def vnK (V : Finset ℤ) (a b f d r : ℤ) : Finset ℤ := (vnutr V a b f d).filter fun x => 2 * d ∣ x - r

/-- **Лемма о кусках для одного класса.** Внутренних мест класса `r` по модулю 2d не больше ρℓ + 1, где ℓ это потери
строки `f` на классе `r` и строки `f+d` на классе `r+d`. -/
theorem kuski_klass {E F U V : Finset ℤ} {a b f d p q ℓ r : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hf : f ∈ F)
    (hfd : f + d ∈ F) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hℓ : potK E U V a b f (2 * d) r + potK E U V a b (f + d) (2 * d) (r + d) ≤ ℓ) (hρ : CenaDo F f d p q ℓ) :
    q * (vnK V a b f d r).card ≤ p * ℓ + q := by
  classical
  set X := vnK V a b f d r with hX
  have hXv : ∀ x ∈ X, x ∈ vnutr V a b f d ∧ 2 * d ∣ x - r := fun x hx => mem_filter.1 hx
  have hXn : ∀ x ∈ X, ∃ n, Nomer V a f d x n := fun x hx => by
    have hx := (hXv x hx).1
    simp only [vnutr, mestaRaz, mem_filter, mem_Icc] at hx
    obtain ⟨⟨_, h1⟩, w, hw, h2, h3⟩ := hx
    exact nomer_est hd h1 hw.1 hw.2 h2 h3
  choose! n hn using hXn
  have hXg : ∀ x ∈ X, a ≤ x ∧ x ≤ b := fun x hx => by
    have hx := (hXv x hx).1
    simp only [vnutr, mestaRaz, mem_filter, mem_Icc] at hx
    exact hx.1.1
  have hd2 : (0 : ℤ) < 2 * d := by omega
  -- у правого края не больше одного места
  set X' := X.filter fun x => x ≤ b - d with hX'
  have hkraj : (X.card : ℤ) ≤ X'.card + 1 := by
    have s := card_filter_add_card_filter_not (s := X) (fun x => x ≤ b - d)
    rw [← hX'] at s
    have h2 : (X.filter fun x => ¬ x ≤ b - d).card ≤ 1 := card_le_one.2 fun x hx y hy => by
      obtain ⟨x1, x2⟩ := mem_filter.1 hx
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      have := hXg x x1
      have := hXg y y1
      have h3 := dvd_sub (hXv x x1).2 (hXv y y1).2
      rw [sub_sub_sub_cancel_right] at h3
      have := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; omega)
      omega
    omega
  set G := X'.filter fun x => f + (n x + 2) * d ∈ F with hG
  have hGl : (G.card : ℤ) ≤ ℓ := by
    have := horoshie_klass hN hd hf hfd G n (fun x hx => hn x (mem_filter.1 (mem_filter.1 hx).1).1)
      (fun x hx => (mem_filter.1 (mem_filter.1 hx).1).2) (r := r)
      (fun x hx => (hXv x (mem_filter.1 (mem_filter.1 hx).1).1).2) (fun x hx => (mem_filter.1 hx).2)
    exact this.trans hℓ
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
      refine mem_filter.2 ⟨?_, ?_⟩
      · simp only [vnutr, mestaRaz, mem_filter, mem_Icc]
        refine ⟨⟨by omega, by simpa using h2.zan 0 le_rfl h2.neotr⟩, x - 2 * d * i - 2 * d * (n x - i + 1), by omega, ?_, h2.svob⟩
        rw [sub_sub_cancel]; exact Int.mul_emod_right _ _
      · rw [show x - 2 * d * i - r = x - r - 2 * d * i by ring]
        exact dvd_sub (hXv x hx1).2 (dvd_mul_right _ _)
    exact ⟨mem_filter.2 ⟨hm, by omega⟩, nomer_odin (hn _ hm) h2⟩
  have kusok : ∀ z ∈ X'.image s, q * ((X'.filter fun x => s x = z).card : ℤ) ≤ p * ((G.filter fun x => s x = z).card : ℤ) := by
    intro z hz
    obtain ⟨x₀, hx₀, hz₀⟩ := mem_image.1 hz
    obtain ⟨x, hx, hmax⟩ := exists_max_image (X'.filter fun x => s x = z) n ⟨x₀, mem_filter.2 ⟨hx₀, hz₀⟩⟩
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    have n0 := (hn x (mem_filter.1 hx1).1).neotr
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
  have h1 := mul_le_mul_of_nonneg_left hGl hp
  have h2 := mul_le_mul_of_nonneg_left hkraj hq
  linarith

lemma CenaDo.mono {F : Finset ℤ} {f d p q ℓ ℓ' : ℤ} (h : CenaDo F f d p q ℓ) (hl : ℓ' ≤ ℓ) : CenaDo F f d p q ℓ' :=
  fun N h1 h2 => h N h1 (h2.trans hl)

/-! ## Размеры классов -/

/-- Сумма классов через один: сколько раз встречается каждое число. -/
private lemma summa_cherez_schet (S : Finset ℤ) (l m : ℤ) :
    ∑ i ∈ Ico 0 m, (klass S m ((l + 2 * i) % m)).card
      = ∑ s ∈ S, ((Ico 0 m).filter fun i => s % m = (l + 2 * i) % m).card := by
  simp only [klass, card_filter]
  exact sum_comm

/-- При чётном модуле число встречается не больше двух раз, и только если чётность та. -/
private lemma vstrechi_chet (s l h : ℤ) :
    ((Ico 0 (2 * h)).filter fun i => s % (2 * h) = (l + 2 * i) % (2 * h)).card
      ≤ if s % 2 = l % 2 then 2 else 0 := by
  have hd : ∀ i, s % (2 * h) = (l + 2 * i) % (2 * h) → ∃ q, s - l = 2 * i + 2 * (h * q) := by
    intro i hi
    obtain ⟨q, hq⟩ := Int.ModEq.dvd (show l + 2 * i ≡ s [ZMOD 2 * h] from hi.symm)
    exact ⟨q, by linarith [mul_assoc 2 h q]⟩
  split_ifs with hp
  · refine (card_le_card (t := {((s - l) / 2) % h, ((s - l) / 2) % h + h}) ?_).trans card_le_two
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.1 hi
    obtain ⟨q, hq⟩ := hd i he
    have h0 := mem_Ico.1 hi
    have h1 : (s - l) / 2 = i + h * q := by omega
    rw [h1, Int.add_mul_emod_self_left]
    simp only [mem_insert, mem_singleton]
    by_cases h2 : i < h
    · left; rw [Int.emod_eq_of_lt h0.1 h2]
    · right
      rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; ring
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro i _ he
    obtain ⟨q, hq⟩ := hd i he
    omega

/-- При нечётном модуле число встречается не больше раза. -/
private lemma vstrechi_nechet (s l h : ℤ) :
    ((Ico 0 (2 * h + 1)).filter fun i => s % (2 * h + 1) = (l + 2 * i) % (2 * h + 1)).card ≤ 1 := by
  refine card_le_one.2 fun i hi j hj => ?_
  obtain ⟨hi, he⟩ := mem_filter.1 hi
  obtain ⟨hj, hf⟩ := mem_filter.1 hj
  obtain ⟨q, hq⟩ := Int.ModEq.dvd (he.symm.trans hf : (l + 2 * i) ≡ (l + 2 * j) [ZMOD _])
  have h0 : (2 * h + 1) * q = 2 * (h * q) + q := by ring
  obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p := ⟨q / 2, by omega⟩
  have h1 : (2 * h + 1) ∣ i - j := ⟨-p, by linarith⟩
  have hi := mem_Ico.1 hi
  have hj := mem_Ico.1 hj
  have h2 := (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h1))
  rwa [Int.emod_eq_of_lt hi.1 hi.2, Int.emod_eq_of_lt hj.1 hj.2] at h2

/-- Если в каждой чётности не больше `c` чисел, то сумма классов через один не больше `2c`. -/
private lemma summa_cherez (S : Finset ℤ) (c : ℕ) (hS : ∀ r : ℤ, (S.filter (· % 2 = r)).card ≤ c)
    (l : ℤ) {m : ℤ} (hm : 1 ≤ m) :
    ∑ i ∈ Ico 0 m, ((klass S m ((l + 2 * i) % m)).card : ℤ) ≤ 2 * c := by
  have key : ∑ i ∈ Ico 0 m, (klass S m ((l + 2 * i) % m)).card ≤ 2 * c := by
    rw [summa_cherez_schet]
    rcases Int.even_or_odd' m with ⟨h, rfl | rfl⟩
    · refine (sum_le_sum fun s _ => vstrechi_chet s l h).trans ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      have := hS (l % 2)
      omega
    · refine (sum_le_sum fun s _ => vstrechi_nechet s l h).trans ?_
      have h0 := hS 0
      have h1 := hS 1
      have h2 : S ⊆ S.filter (· % 2 = 0) ∪ S.filter (· % 2 = 1) := by
        intro x hx
        rcases Int.emod_two_eq_zero_or_one x with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      rw [sum_const, smul_eq_mul]
      omega
  exact_mod_cast key

/-- Все четыре вида классов по модулю q, если пустых классов столбцов и строк нет. Всё умножено на q. -/
structure RazmKl (k q : ℤ) (E F U V : Finset ℤ) (w : ℤ) : Prop where
  verhE : ∀ r, q * ((klass E q (r % q)).card : ℤ) ≤ 2 * k + 2 + 2 * q
  nizE : ∀ r, 2 * k + 2 - 2 * (q * q) ≤ q * ((klass E q (r % q)).card : ℤ)
  nizF : ∀ r, 2 * k + 2 - 2 * (q * q) ≤ q * ((klass F q (r % q)).card : ℤ)
  verhU : ∀ r, q * ((klass U q (r % q)).card : ℤ) ≤ w
  verhV : ∀ r, q * ((klass V q (r % q)).card : ℤ) ≤ w

private lemma ostatok_mem (x : ℤ) {m : ℤ} (hm : 1 ≤ m) : x % m ∈ Ico 0 m :=
  mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-- Один класс через остальные: сумма всех `n` классов равна S, остальные не больше `M` (или не меньше `m`). -/
private lemma odin_iz {I : Finset ℤ} {f : ℤ → ℤ} {r m : ℤ} (hr : r ∈ I) (h : ∀ x ∈ I, m ≤ f x) :
    f r + ((I.card : ℤ) - 1) * m ≤ ∑ x ∈ I, f x := by
  rw [← add_sum_erase _ _ hr]
  have h1 := sum_le_sum fun x (hx : x ∈ I.erase r) => h x (mem_of_mem_erase hx)
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hr, Nat.cast_sub (card_pos.2 ⟨r, hr⟩)] at h1
  push_cast at h1
  linarith

theorem razmery_klassov {k : ℕ} {E F U V : Finset ℤ} {q : ℤ} (L : Linii k E F U V) (hq : 2 ≤ q)
    (hp : pustyhKlassov E q = 0 ∧ pustyhKlassov F q = 0) :
    RazmKl k q E F U V (if q % 2 = 0 then 2 * k - 4 + q * q + 2 * q else 2 * k - 4 + 2 * (q * q) + 3 * q) := by
  have hq1 : 1 ≤ q := by omega
  have nep : ∀ {A : Finset ℤ}, pustyhKlassov A q = 0 → ∀ r ∈ Ico 0 q, (klass A q r).Nonempty := fun {A} h r hr => by
    unfold pustyhKlassov at h
    rw [card_eq_zero, filter_eq_empty_iff] at h
    exact ne_empty_iff_nonempty.1 (h hr)
  have hz : ∀ r ∈ Ico 0 q, ∀ s ∈ Ico 0 q, 0 ≤ zapasKlassov E F U V q r s := fun r hr s hs =>
    zapas_nepustyh L.nakryto (nep hp.1 r hr) (nep hp.2 s hs)
  have rE : (2 * k : ℤ) ≤ E.card := by exact_mod_cast L.razA
  have rF : (2 * k : ℤ) ≤ F.card := by exact_mod_cast L.razB
  have rU : (U.card : ℤ) ≤ 2 * k + 1 := by exact_mod_cast L.razS
  have rV : (V.card : ℤ) ≤ 2 * k + 1 := by exact_mod_cast L.razD
  have cI : ((Ico 0 q).card : ℤ) = q := by rw [Int.card_Ico]; omega
  have vE : ∀ r ∈ Ico 0 q, q * ((klass E q r).card : ℤ) ≤ 2 * k + 2 + 2 * q := fun r hr => by
    have h1 := summa_zapasov_stroka E F U V r hq1
    have h2 := sum_nonneg fun s hs => hz r hr s hs
    linarith
  have vF : ∀ r ∈ Ico 0 q, q * ((klass F q r).card : ℤ) ≤ 2 * k + 2 + 2 * q := fun r hr => by
    have h1 := summa_zapasov_stolbets E F U V r hq1
    have h2 := sum_nonneg fun s hs => hz s hs r hr
    linarith
  -- снизу: остальные классы не больше своих границ
  have niz : ∀ A : Finset ℤ, (2 * k : ℤ) ≤ A.card → (∀ r ∈ Ico 0 q, q * ((klass A q r).card : ℤ) ≤ 2 * k + 2 + 2 * q) →
      ∀ r ∈ Ico 0 q, 2 * k + 2 - 2 * (q * q) ≤ q * ((klass A q r).card : ℤ) := fun A hA hv r hr => by
    have h1 := odin_iz (f := fun x => -(q * ((klass A q x).card : ℤ))) (m := -(2 * k + 2 + 2 * q)) hr
      fun x hx => neg_le_neg (hv x hx)
    rw [sum_neg_distrib, ← mul_sum, summa_klassov A hq1, cI] at h1
    have h2 := mul_le_mul_of_nonneg_left hA (show 0 ≤ q by omega)
    have h3 : (q - 1) * -(2 * (k : ℤ) + 2 + 2 * q) = -(q * (2 * k)) + 2 * k + 2 - 2 * (q * q) := by ring
    linarith
  -- диагонали снизу
  have nU : ∀ s ∈ Ico 0 q, 2 * k - 4 - 2 * q ≤ q * ((klass U q s).card : ℤ) := fun s hs => by
    have hs' := mem_Ico.1 hs
    have h1 := sum_nonneg fun i (_ : i ∈ Ico 0 q) => hz _ (ostatok_mem (0 - i) hq1) _ (ostatok_mem (s + i) hq1)
    unfold zapasKlassov at h1
    have e1 : ∀ i, ((0 - i) % q + (s + i) % q) % q = s := fun i => by
      rw [← Int.add_emod, show 0 - i + (s + i) = s by ring, Int.emod_eq_of_lt hs'.1 hs'.2]
    have e2 : ∀ i, ((s + i) % q - (0 - i) % q) % q = (s + 2 * i) % q := fun i => by
      rw [← Int.sub_emod, show s + i - (0 - i) = s + 2 * i by ring]
    simp only [e1, e2, sum_sub_distrib, sum_add_distrib] at h1
    rw [ostatki_otrazh (fun x => ((klass E q x).card : ℤ)) 0 hq1, ostatki_sdvig (fun x => ((klass F q x).card : ℤ)) s hq1,
      summa_klassov E hq1, summa_klassov F hq1, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, cI] at h1
    have h2 := summa_cherez V (k + 2) L.chetD s hq1
    push_cast at h2
    linarith
  have nV : ∀ s ∈ Ico 0 q, 2 * k - 4 - 2 * q ≤ q * ((klass V q s).card : ℤ) := fun s hs => by
    have hs' := mem_Ico.1 hs
    have h1 := sum_nonneg fun i (hi : i ∈ Ico 0 q) => hz i hi _ (ostatok_mem (s + i) hq1)
    unfold zapasKlassov at h1
    have e1 : ∀ i, (i + (s + i) % q) % q = (s + 2 * i) % q := fun i => by
      rw [Int.add_emod_emod, show i + (s + i) = s + 2 * i by ring]
    have e2 : ∀ i, ((s + i) % q - i) % q = s := fun i => by
      rw [Int.emod_sub_emod, show s + i - i = s by ring, Int.emod_eq_of_lt hs'.1 hs'.2]
    simp only [e1, e2, sum_sub_distrib, sum_add_distrib] at h1
    rw [ostatki_sdvig (fun x => ((klass F q x).card : ℤ)) s hq1,
      summa_klassov E hq1, summa_klassov F hq1, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, cI] at h1
    have h2 := summa_cherez U (k + 2) L.chetS s hq1
    push_cast at h2
    linarith
  -- диагонали сверху
  have vD : ∀ W : Finset ℤ, (W.card : ℤ) ≤ 2 * k + 1 → (∀ r : ℤ, (W.filter (· % 2 = r)).card ≤ k + 2) →
      (∀ s ∈ Ico 0 q, 2 * (k : ℤ) - 4 - 2 * q ≤ q * ((klass W q s).card : ℤ)) → ∀ s ∈ Ico 0 q, q * ((klass W q s).card : ℤ) ≤
        if q % 2 = 0 then 2 * k - 4 + q * q + 2 * q else 2 * k - 4 + 2 * (q * q) + 3 * q := fun W hW hc hn s hs => by
    have hs' := mem_Ico.1 hs
    split_ifs with h
    · -- класс среди q/2 классов своей чётности
      obtain ⟨h', rfl⟩ : ∃ h', q = 2 * h' := ⟨q / 2, by omega⟩
      set I := (Ico 0 (2 * h')).filter fun x => x % 2 = s % 2 with hI
      have hsI : s ∈ I := mem_filter.2 ⟨hs, rfl⟩
      have c1 : (I.card : ℤ) = h' := by
        have : I = (Ico 0 h').image fun i => 2 * i + s % 2 := by
          ext x; simp only [hI, mem_filter, mem_Ico, mem_image]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨x / 2, by omega, by omega⟩
          · rintro ⟨i, h1, rfl⟩; omega
        rw [this, card_image_of_injective _ fun i j h => by omega, Int.card_Ico]; omega
      have h1 := odin_iz (f := fun x => 2 * h' * ((klass W (2 * h') x).card : ℤ)) hsI
        fun x hx => hn x (mem_filter.1 hx).1
      have h2 : ∑ x ∈ I, ((klass W (2 * h') x).card : ℤ) = ((W.filter (· % 2 = s % 2)).card : ℤ) := by
        rw [card_eq_sum_card_fiberwise (s := W.filter (· % 2 = s % 2)) (f := (· % (2 * h'))) (t := I)]
        · push_cast
          refine sum_congr rfl fun x hx => ?_
          have h3 := (mem_filter.1 hx).2
          congr 2; ext y; simp only [klass, mem_filter]
          constructor
          · rintro ⟨y1, y2⟩
            refine ⟨⟨y1, ?_⟩, y2⟩
            rw [← h3, ← y2, Int.emod_emod_of_dvd _ (dvd_mul_right 2 h')]
          · rintro ⟨⟨y1, _⟩, y2⟩; exact ⟨y1, y2⟩
        · intro y hy
          have h3 := (mem_filter.1 (mem_coe.1 hy)).2
          refine mem_coe.2 (mem_filter.2 ⟨ostatok_mem y hq1, ?_⟩)
          dsimp only
          rw [Int.emod_emod_of_dvd _ (dvd_mul_right 2 h'), h3]
      rw [← mul_sum, h2, c1] at h1
      have h3 : ((W.filter (· % 2 = s % 2)).card : ℤ) ≤ k + 2 := by exact_mod_cast hc (s % 2)
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * h' by omega)
      have h5 : (h' - 1) * (2 * (k : ℤ) - 4 - 2 * (2 * h')) = 2 * h' * (k + 2) - 8 * h' - 4 * (h' * h') - 2 * k + 4 + 4 * h' := by ring
      have h6 : 2 * h' * (2 * h') = 4 * (h' * h') := by ring
      rw [h6]
      linarith
    · have h1 := odin_iz (f := fun x => q * ((klass W q x).card : ℤ)) hs fun x hx => hn x hx
      rw [← mul_sum, summa_klassov W hq1, cI] at h1
      have h4 := mul_le_mul_of_nonneg_left hW (show 0 ≤ q by omega)
      have h5 : (q - 1) * (2 * (k : ℤ) - 4 - 2 * q) = q * (2 * k + 1) - 3 * q - 2 * (q * q) - 2 * k + 4 := by ring
      linarith
  have os := fun r => ostatok_mem r hq1
  exact ⟨fun r => vE _ (os r), fun r => niz E rE vE _ (os r), fun r => niz F rF vF _ (os r), fun r => vD U rU L.chetS nU _ (os r),
    fun r => vD V rV L.chetD nV _ (os r)⟩

/-! ## Лемма К: сколько разностей одного класса стоит на строке -/

/-- Места строки `f` с занятой разностью в классе `r` по модулю `m`. -/
def mestaK (V : Finset ℤ) (a b f m r : ℤ) : Finset ℤ := (mestaRaz V a b f).filter fun x => m ∣ x - r

/-- Место класса это свободный столбец класса или потеря. -/
theorem lemma_K_stolbtsy {E F U V : Finset ℤ} {a b f q r : ℤ} (hN : Nakryto E F U V) (hf : f ∈ F) :
    ((mestaK V a b f q r).card : ℤ) ≤ (klass E q (r % q)).card + potK E U V a b f q r := by
  have h3 := card_filter_add_card_filter_not (s := mestaK V a b f q r) (fun x => x ∈ E)
  have h4 : ((mestaK V a b f q r).filter fun x => x ∈ E).card ≤ (klass E q (r % q)).card := card_le_card fun x hx => by
    obtain ⟨h5, h6⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨h6, Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (mem_filter.1 h5).2)⟩
  have h5 : (((mestaK V a b f q r).filter fun x => x ∉ E).card : ℤ) ≤ potK E U V a b f q r :=
    mesta_potK hN hf (fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_filter.1 hx).1
      have := mem_Icc.1 (mem_filter.1 h1).1
      exact ⟨this.1, this.2, h2⟩) fun x hx => ⟨(mem_filter.1 hx).2, Or.inr (mem_filter.1 (mem_filter.1 (mem_filter.1 hx).1).1).2⟩
  omega

/-- Мест класса на доске не больше 4k/q + 1. -/
theorem lemma_K_doska (V : Finset ℤ) {a b f q r k : ℤ} (hq : 1 ≤ q) (hab : a ≤ b) (h : b - a ≤ 4 * k) :
    q * ((mestaK V a b f q r).card : ℤ) ≤ 4 * k + q := by
  rcases (mestaK V a b f q r).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp; omega
  obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image _ id h0
  have mem : ∀ x ∈ mestaK V a b f q r, a ≤ x ∧ x ≤ b ∧ q ∣ x - r := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    have := mem_Icc.1 (mem_filter.1 h1).1
    exact ⟨this.1, this.2, h2⟩
  have h1 : mestaK V a b f q r ⊆ (Icc 0 ((b - a) / q)).image fun i => x₀ + q * i := fun x hx => by
    have h2 := mem x hx
    have h3 := mem x₀ hx₀
    have h4 : x₀ ≤ x := hmin x hx
    have h5 := dvd_sub h2.2.2 h3.2.2
    rw [sub_sub_sub_cancel_right] at h5
    obtain ⟨i, hi⟩ := h5
    refine mem_image.2 ⟨i, mem_Icc.2 ⟨nonneg_of_mul_nonneg_right (show 0 ≤ q * i by omega) (by omega), ?_⟩, by omega⟩
    rw [Int.le_ediv_iff_mul_le (by omega), mul_comm]; omega
  have h2 := (card_le_card h1).trans card_image_le
  have h3 : 0 ≤ (b - a) / q := Int.ediv_nonneg (by omega) (by omega)
  rw [Int.card_Icc] at h2
  have h4 : ((mestaK V a b f q r).card : ℤ) ≤ (b - a) / q + 1 := by omega
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ q by omega)
  have h6 := Int.mul_ediv_add_emod (b - a) q
  have h7 := Int.emod_nonneg (b - a) (show q ≠ 0 by omega)
  linarith

/-- **Лемма К, половина класса.** Ниже свободной строки `f` ровно i свободных строк, пустых классов по модулю q нет. Тогда
мест класса `r` с занятой разностью на строке `f` не больше (2k + C)/2q + 1,5i + (потери строки `f` на этом классе), где
C = 13q²+14q-28 при чётном q и 18q²+19q-28 при нечётном. -/
theorem lemma_K_polovina {k : ℕ} {E F U V : Finset ℤ} {a b c t f q : ℤ} (N : Nabor k E F U V a b c t) (hf : f ∈ F)
    (hq : 2 ≤ q) (hp : pustyhKlassov E q = 0 ∧ pustyhKlassov F q = 0) (r : ℤ) :
    2 * q * ((mestaK V a b f q r).card : ℤ) ≤ 2 * k + (if q % 2 = 0 then 13 * (q * q) + 14 * q else 18 * (q * q) + 19 * q) - 28
      + 3 * q * (F.filter (· < f)).card + 2 * q * potK E U V a b f q r := by
  have L := N.lin
  have hR := razmery_klassov L hq hp
  have q4 : 4 ≤ q * q := by nlinarith
  -- наименьший свободный столбец класса
  have ne : (klass E q (r % q)).Nonempty := by
    have h := hp.1
    unfold pustyhKlassov at h
    rw [card_eq_zero, filter_eq_empty_iff] at h
    exact ne_empty_iff_nonempty.1 (h (ostatok_mem r (by omega)))
  have kE' := kraya_est ne
  set a' := (klass E q (r % q)).min' ne with ha'
  -- строки ниже f убраны
  obtain ⟨hN', hF'⟩ := bez_nizhnih L.nakryto N.kF hf
  set F' := F.filter (f ≤ ·) with hF'd
  have hfc : f ∈ klass F' q (f % q) := mem_filter.2 ⟨hF'.levyj, rfl⟩
  have kF' := kraya_est ⟨f, hfc⟩
  have e0 : (klass F' q (f % q)).min' ⟨f, hfc⟩ = f :=
    le_antisymm (min'_le _ _ hfc) ((hF'.mezhdu _ (mem_filter.1 (min'_mem _ _)).1).1)
  rw [e0] at kF'
  have rF : (klass F q (f % q)).card ≤ (klass F' q (f % q)).card + (F.filter (· < f)).card := by
    refine (card_le_card (t := klass F' q (f % q) ∪ F.filter (· < f)) fun y hy => ?_).trans (card_union_le _ _)
    obtain ⟨y1, y2⟩ := mem_filter.1 hy
    rcases lt_or_ge y f with r | r
    · exact mem_union_right _ (mem_filter.2 ⟨y1, r⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨y1, r⟩, y2⟩)
  -- места левее a' это потери, остальные разности не больше f-a'
  have h3 := card_filter_add_card_filter_not (s := mestaK V a b f q r) (fun x => a' ≤ x)
  have ob : ∀ x ∈ mestaK V a b f q r, (a ≤ x ∧ x ≤ b) ∧ f - x ∈ V ∧ q ∣ x - r := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact ⟨mem_Icc.1 (mem_filter.1 h1).1, (mem_filter.1 h1).2, h2⟩
  have kl : ∀ x, q ∣ x - r → x % q = r % q := fun x h => Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)
  have h4 : ((mestaK V a b f q r).filter fun x => a' ≤ x).card ≤
      ((klass V q ((f % q - r % q) % q)).filter (· ≤ f - a')).card := by
    refine card_le_card_of_injOn (fun x => f - x) (fun x hx => ?_) fun x _ y _ h => sub_right_injective h
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨_, h5, h6⟩ := ob x h1
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨h5, ?_⟩, by dsimp only; omega⟩)
    dsimp only
    rw [← kl x h6, ← Int.sub_emod]
  have h5 : (((mestaK V a b f q r).filter fun x => ¬ a' ≤ x).card : ℤ) ≤ potK E U V a b f q r :=
    mesta_potK L.nakryto hf (fun x hx => by
      obtain ⟨h1, h2, h6⟩ := ob x (mem_filter.1 hx).1; exact ⟨h1.1, h1.2, h6⟩) fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      obtain ⟨_, h6, h7⟩ := ob x h1
      exact ⟨fun h => h2 (min'_le _ _ (mem_filter.2 ⟨h, kl x h7⟩)), Or.inr h6⟩
  obtain ⟨p1, p2⟩ := lemma_polovina_sil _ _ _ _ _ _ _ _ (nakryto_klassy hN' q (r % q) (f % q)) kE' kF'
  unfold zapas at p1 p2
  have b1 := hR.nizE r
  have b2 := hR.nizF f
  have b3 := hR.verhU (r % q + f % q)
  have b4 := hR.verhV (f % q - r % q)
  have itog : 2 * ((mestaK V a b f q r).card : ℤ) ≤ 2 * potK E U V a b f q r + 3 * (F.filter (· < f)).card +
        (3 * (klass V q ((f % q - r % q) % q)).card + 2 * (klass U q ((r % q + f % q) % q)).card + 4
          - (klass E q (r % q)).card - 3 * (klass F q (f % q)).card) ∨
      2 * ((mestaK V a b f q r).card : ℤ) ≤ 2 * potK E U V a b f q r + (F.filter (· < f)).card +
        (2 * (klass V q ((f % q - r % q) % q)).card + (klass U q ((r % q + f % q) % q)).card + 3
          - (klass E q (r % q)).card - (klass F q (f % q)).card) := by
    rcases le_or_gt ((klass E q (r % q)).max' ne - a') ((klass F' q (f % q)).max' ⟨f, hfc⟩ - f) with h | h
    · have := (p1 h).1; right; omega
    · have := (p2 h).1; left; omega
  have i0 : (0 : ℤ) ≤ q * (F.filter (· < f)).card := by positivity
  rcases itog with h | h
  · have := mul_le_mul_of_nonneg_left h (show 0 ≤ q by omega)
    split_ifs at b3 b4 ⊢ <;> nlinarith
  · have := mul_le_mul_of_nonneg_left h (show 0 ≤ q by omega)
    split_ifs at b3 b4 ⊢ <;> nlinarith

/-! ## Хвосты -/

/-- Хвост класса `r` по модулю 2d: места с разностью, не лежащие во внутренних кусках. -/
def hvK (V : Finset ℤ) (a b f d r : ℤ) : Finset ℤ :=
  ((mestaRaz V a b f) \ vnutr V a b f d).filter fun x => 2 * d ∣ x - r

/-- Места класса это хвост и внутренние места. -/
lemma mesta_hv_vn (V : Finset ℤ) (a b f d r : ℤ) :
    (mestaK V a b f (2 * d) r).card = (hvK V a b f d r).card + (vnK V a b f d r).card := by
  unfold mestaK hvK vnK
  rw [← card_union_of_disjoint (disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 (mem_filter.1 h1).1).2 (mem_filter.1 h2).1),
    ← filter_union, sdiff_union_of_subset (show vnutr V a b f d ⊆ mestaRaz V a b f from filter_subset _ _)]

/-- **Хвост начинается от края.** Если в хвосте класса a+σ больше j мест, 0 ≤ σ < 2d, то место a+σ+2dj лежит на доске и
разность на нём занята. -/
theorem hv_zan {V : Finset ℤ} {a b f d σ j : ℤ} (hd : 1 ≤ d) (h0 : 0 ≤ σ) (h1 : σ < 2 * d) (hj : 0 ≤ j)
    (hn : j < (hvK V a b f d (a + σ)).card) : a + σ + 2 * d * j ≤ b ∧ f - (a + σ + 2 * d * j) ∈ V := by
  have hd2 : (0 : ℤ) < 2 * d := by omega
  have ne : (hvK V a b f d (a + σ)).Nonempty := card_pos.1 (by omega)
  obtain ⟨x, hx, hmax⟩ := exists_max_image _ id ne
  have ob : ∀ y ∈ hvK V a b f d (a + σ), ∃ i, 0 ≤ i ∧ y = a + σ + 2 * d * i := fun y hy => by
    obtain ⟨h2, i, hi⟩ := mem_filter.1 hy
    have h3 := mem_Icc.1 (mem_filter.1 (mem_sdiff.1 h2).1).1
    refine ⟨i, ?_, by omega⟩
    by_contra hc
    have : 2 * d * i ≤ 2 * d * (-1) := mul_le_mul_of_nonneg_left (by omega) hd2.le
    omega
  obtain ⟨J, hJ0, hJ⟩ := ob x hx
  have hc : (hvK V a b f d (a + σ)).card ≤ (Icc 0 J).card := by
    refine (card_le_card (t := (Icc 0 J).image fun i => a + σ + 2 * d * i) fun y hy => ?_).trans card_image_le
    obtain ⟨i, hi0, hi⟩ := ob y hy
    refine mem_image.2 ⟨i, mem_Icc.2 ⟨hi0, ?_⟩, hi.symm⟩
    have h2 : y ≤ x := hmax y hy
    have h3 : 2 * d * i ≤ 2 * d * J := by omega
    exact le_of_mul_le_mul_left h3 hd2
  rw [Int.card_Icc] at hc
  have hjJ : 2 * d * j ≤ 2 * d * J := mul_le_mul_of_nonneg_left (by omega) hd2.le
  have hj0 : 0 ≤ 2 * d * j := mul_nonneg hd2.le hj
  obtain ⟨h2, _⟩ := mem_filter.1 hx
  obtain ⟨h4, h5⟩ := mem_sdiff.1 h2
  have h6 := mem_Icc.1 (mem_filter.1 h4).1
  refine ⟨by omega, ?_⟩
  by_contra h7
  refine h5 (mem_filter.2 ⟨h4, _, mem_Icc.2 ⟨by omega, by omega⟩, ?_, h7⟩)
  rw [hJ, show a + σ + 2 * d * J - (a + σ + 2 * d * j) = 2 * d * (J - j) by ring]
  exact Int.mul_emod_right _ _

/-- **Где хвост кончился.** Место сразу за хвостом, если оно на доске, разностью не накрыто. -/
theorem hv_konec {V : Finset ℤ} {a b f d σ : ℤ} (hd : 1 ≤ d) (h0 : 0 ≤ σ) (h1 : σ < 2 * d)
    (hb : a + σ + 2 * d * (hvK V a b f d (a + σ)).card ≤ b) : f - (a + σ + 2 * d * (hvK V a b f d (a + σ)).card) ∉ V := by
  intro hV
  have hd2 : (0 : ℤ) < 2 * d := by omega
  set n := (hvK V a b f d (a + σ)).card with hn
  have zan : ∀ j : ℤ, 0 ≤ j → j ≤ n → f - (a + σ + 2 * d * j) ∈ V := fun j j0 j1 => by
    rcases j1.lt_or_eq with h | h
    · exact (hv_zan hd h0 h1 j0 h).2
    · rw [h]; exact hV
  have : (Icc (0 : ℤ) n).card ≤ n := by
    conv_rhs => rw [hn]
    refine card_le_card_of_injOn (fun j => a + σ + 2 * d * j) (fun j hj => ?_) fun i _ j _ h =>
      mul_left_cancel₀ hd2.ne' (add_left_cancel h)
    obtain ⟨j0, j1⟩ := mem_Icc.1 (mem_coe.1 hj)
    have e0 : 0 ≤ 2 * d * j := mul_nonneg hd2.le j0
    have e1 : 2 * d * j ≤ 2 * d * n := mul_le_mul_of_nonneg_left j1 hd2.le
    have hm : a + σ + 2 * d * j ∈ mestaRaz V a b f := mem_filter.2 ⟨mem_Icc.2 (by omega), zan j j0 j1⟩
    refine mem_coe.2 (mem_filter.2 ⟨mem_sdiff.2 ⟨hm, fun hv => ?_⟩, ⟨j, by dsimp only; ring⟩⟩)
    obtain ⟨_, w, hw, h3, h4⟩ := mem_filter.1 hv
    have hw := mem_Icc.1 hw
    obtain ⟨i, hi⟩ := Int.dvd_of_emod_eq_zero h3
    dsimp only at hw hi
    have i0 : 0 ≤ i := nonneg_of_mul_nonneg_right (show 0 ≤ 2 * d * i by omega) hd2
    have e : w = a + σ + 2 * d * (j - i) := by rw [mul_sub]; omega
    refine h4 (e ▸ zan _ ?_ (by omega))
    by_contra hc
    have : 2 * d * (j - i) ≤ 2 * d * (-1) := mul_le_mul_of_nonneg_left (by omega) hd2.le
    omega
  rw [Int.card_Icc] at this
  omega

/-! ## Строка, с которой удобно начать -/

/-- **Лемма о прыжке.** Среди мест s, ..., M дыр не больше h и s + 3h + 2 ≤ M. Тогда есть место j₀, за которым дыры стоят не
гуще чем через одну: среди j₀, ..., j₀+x их не больше (x-1)/2 при всех x ≥ 1; в частности, j₀, j₀+1, j₀+2 свободны. До j₀
свободных не больше двух на каждую дыру. (Пока за местом дыры гуще, прыгаем через этот кусок.) -/
theorem baza_est {A : Finset ℤ} {a M : ℤ} (h : ℕ) : ∀ s : ℤ, ((Icc s M).filter fun j => a + j ∉ A).card ≤ h → s + 3 * h + 2 ≤ M →
    ∃ j₀, s ≤ j₀ ∧ j₀ + 2 ≤ M ∧
      (∀ x, 1 ≤ x → j₀ + x ≤ M → 2 * (((Icc j₀ (j₀ + x)).filter fun j => a + j ∉ A).card : ℤ) ≤ x - 1) ∧
      ((Ico s j₀).filter fun j => a + j ∈ A).card ≤ 2 * ((Ico s j₀).filter fun j => a + j ∉ A).card := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro s h1 h2
  by_cases hc : ∀ x, 1 ≤ x → s + x ≤ M → 2 * (((Icc s (s + x)).filter fun j => a + j ∉ A).card : ℤ) ≤ x - 1
  · exact ⟨s, le_rfl, by omega, hc, by simp⟩
  push Not at hc
  obtain ⟨x, x1, x2, x3⟩ := hc
  set m := ((Icc s (s + x)).filter fun j => a + j ∉ A).card with hm
  have d1 : ∀ n, s + x + 1 ≤ n → ∀ P : ℤ → Prop, ∀ [DecidablePred P], ((Ico s n).filter P).card =
      ((Icc s (s + x)).filter P).card + ((Ico (s + x + 1) n).filter P).card := fun n hn P _ => by
    rw [← card_union_of_disjoint (disjoint_left.2 fun j p q => by
      have := mem_Icc.1 (mem_filter.1 p).1; have := mem_Ico.1 (mem_filter.1 q).1; omega), ← filter_union]
    congr 2; ext j; simp only [mem_union, mem_Ico, mem_Icc]; omega
  have d2 : m + ((Icc (s + x + 1) M).filter fun j => a + j ∉ A).card ≤ ((Icc s M).filter fun j => a + j ∉ A).card := by
    rw [hm, ← card_union_of_disjoint (disjoint_left.2 fun j p q => by
      have := mem_Icc.1 (mem_filter.1 p).1; have := mem_Icc.1 (mem_filter.1 q).1; omega), ← filter_union]
    exact card_le_card (filter_subset_filter _ (union_subset (Icc_subset_Icc le_rfl x2) (Icc_subset_Icc (by omega) le_rfl)))
  obtain ⟨j₀, a1, a2, a3, a4⟩ := ih (h - m) (by omega) (s + x + 1) (by omega) (by omega)
  refine ⟨j₀, by omega, a2, a3, ?_⟩
  rw [d1 j₀ a1 fun j => a + j ∈ A, d1 j₀ a1 fun j => a + j ∉ A, ← hm]
  have d3 := card_filter_add_card_filter_not (s := Icc s (s + x)) fun j => a + j ∈ A
  rw [Int.card_Icc, ← hm] at d3
  omega

/-- За такой строкой цена куска не меньше половины его длины: годится ρ = 2. -/
theorem cena_dva {F : Finset ℤ} {c M j₀ ℓ : ℤ}
    (hx : ∀ x, 1 ≤ x → j₀ + x ≤ M → 2 * (((Icc j₀ (j₀ + x)).filter fun j => c + j ∉ F).card : ℤ) ≤ x - 1)
    (hM : j₀ + ℓ + ((Icc j₀ M).filter fun j => c + j ∉ F).card + 2 ≤ M) : CenaDo F (c + j₀) 1 2 1 ℓ := by
  intro N hN hc
  -- свободных среди f+2, ..., f+K не меньше K-1 без дыр
  have okno : ∀ K, 2 ≤ K → K ≤ N + 1 → K - 1 - ((Icc j₀ (j₀ + K)).filter fun j => c + j ∉ F).card ≤ cena F (c + j₀) 1 N := fun K k0 k1 => by
    have s := card_filter_add_card_filter_not (s := Icc (2 : ℤ) K) (fun j => c + j₀ + j * 1 ∈ F)
    rw [Int.card_Icc] at s
    have e1 : ((Icc (2 : ℤ) K).filter fun j => ¬ c + j₀ + j * 1 ∈ F).card ≤ ((Icc j₀ (j₀ + K)).filter fun j => c + j ∉ F).card :=
      card_le_card_of_injOn (fun j => j₀ + j) (fun j hj => by
        obtain ⟨j1, j2⟩ := mem_filter.1 (mem_coe.1 hj)
        have j1 := mem_Icc.1 j1
        exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), by rwa [show c + (j₀ + j) = c + j₀ + j * 1 by ring]⟩))
        fun _ _ _ _ h => add_right_injective j₀ h
    have e2 : ((Icc (2 : ℤ) K).filter fun j => c + j₀ + j * 1 ∈ F).card ≤ ((Icc 2 (N + 1)).filter fun j => c + j₀ + j * 1 ∈ F).card :=
      card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl k1))
    unfold cena
    omega
  rcases le_or_gt (j₀ + (N + 1)) M with h | h
  · have h1 := okno (N + 1) (by omega) le_rfl
    have h2 := hx (N + 1) (by omega) h
    omega
  · have h0 : (0 : ℤ) ≤ cena F (c + j₀) 1 N := Int.natCast_nonneg _
    have h1 := okno (M - j₀) (by omega) (by omega)
    rw [show j₀ + (M - j₀) = M by ring] at h1
    omega

end Granica.Porog

#print axioms Granica.Porog.nar_doski
#print axioms Granica.Porog.kuski_klass
#print axioms Granica.Porog.razmery_klassov
#print axioms Granica.Porog.lemma_K_polovina
#print axioms Granica.Porog.hv_zan
#print axioms Granica.Porog.baza_est
#print axioms Granica.Porog.cena_dva
