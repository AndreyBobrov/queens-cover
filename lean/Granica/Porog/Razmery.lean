import Granica.Porog.Osnova6
import Granica.Porog.Klassy16

/-!
# Порог 400 001, лемма 1 (шаг 4) и лемма 4: размеры классов и общий бюджет

`lemma_razmery`: из неотрицательности всех запасов следуют точные размеры классов.
`lemma_byudzhet`: все большие отклонения четырёх семейств классов вместе не больше `2m+p+2`.
Условие `Linii` нужно только ради размеров множеств и чётности.
-/

namespace Granica.Porog

open Finset

/-! ## Остатки -/

private lemma raz_mem (x : ℤ) {m : ℤ} (hm : 1 ≤ m) : x % m ∈ Ico 0 m :=
  mem_Ico.2 ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩

private lemma raz_svoy {x m : ℤ} (h : x ∈ Ico 0 m) : x % m = x :=
  Int.emod_eq_of_lt (mem_Ico.1 h).1 (mem_Ico.1 h).2

private lemma raz_edinits (c : ℤ) {m : ℤ} (hm : 1 ≤ m) : ∑ _t ∈ Ico 0 m, c = m * c := by
  rw [sum_const, Int.card_Ico, nsmul_eq_mul, sub_zero, Int.toNat_of_nonneg (by omega)]

private lemma zapas_ost {A B S D : Finset ℤ} {m : ℤ} (h : ZapasNeotr A B S D m) {r t : ℤ}
    (hr : r ∈ Ico 0 m) (ht : t ∈ Ico 0 m) : 0 ≤ zapasKlassov A B S D m r t :=
  h r t (mem_Ico.1 hr).1 (mem_Ico.1 hr).2 (mem_Ico.1 ht).1 (mem_Ico.1 ht).2

/-! ## Каждый второй класс (повтор закрытых лемм из `Klassy16`) -/

private lemma raz_chet (s l h : ℤ) :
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

private lemma raz_nechet (s l h : ℤ) :
    ((Ico 0 (2 * h + 1)).filter fun i => s % (2 * h + 1) = (l + 2 * i) % (2 * h + 1)).card ≤ 1 := by
  refine card_le_one.2 fun i hi j hj => ?_
  obtain ⟨hi, he⟩ := mem_filter.1 hi
  obtain ⟨hj, hf⟩ := mem_filter.1 hj
  obtain ⟨q, hq⟩ := Int.ModEq.dvd (he.symm.trans hf : (l + 2 * i) ≡ (l + 2 * j) [ZMOD _])
  have h0 : (2 * h + 1) * q = 2 * (h * q) + q := by ring
  obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p := ⟨q / 2, by omega⟩
  have h1 : (2 * h + 1) ∣ i - j := ⟨-p, by linarith⟩
  rw [← raz_svoy hi, ← raz_svoy hj,
    Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h1)]

/-- Если в каждой чётности не больше `c` чисел, то сумма классов через один не больше `2c`. -/
lemma summa_klassov_cherez (S : Finset ℤ) (c : ℕ)
    (hS : ∀ r : ℤ, (S.filter (· % 2 = r)).card ≤ c) (l : ℤ) {m : ℤ} (hm : 1 ≤ m) :
    ∑ i ∈ Ico 0 m, ((klass S m ((l + 2 * i) % m)).card : ℤ) ≤ 2 * c := by
  have key : ∑ i ∈ Ico 0 m, (klass S m ((l + 2 * i) % m)).card ≤ 2 * c := by
    have h0 : ∑ i ∈ Ico 0 m, (klass S m ((l + 2 * i) % m)).card
        = ∑ s ∈ S, ((Ico 0 m).filter fun i => s % m = (l + 2 * i) % m).card := by
      simp only [klass, card_filter]
      exact sum_comm
    rw [h0]
    rcases Int.even_or_odd' m with ⟨h, rfl | rfl⟩
    · refine (sum_le_sum fun s _ => raz_chet s l h).trans ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      have := hS (l % 2)
      omega
    · refine (sum_le_sum fun s _ => raz_nechet s l h).trans ?_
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

/-! ## Сумма запасов вдоль диагонали классов -/

/-- Сумма запасов по парам `(r, t)` с `t - r = l`. -/
lemma summa_zapasov_raznost (A B S D : Finset ℤ) {l m : ℤ} (hm : 1 ≤ m) (hl : l ∈ Ico 0 m) :
    ∑ i ∈ Ico 0 m, zapasKlassov A B S D m i ((l + i) % m)
      = ∑ i ∈ Ico 0 m, ((klass S m ((l + 2 * i) % m)).card : ℤ) + m * (klass D m l).card + 2 * m
        - A.card - B.card := by
  have h : ∀ i, zapasKlassov A B S D m i ((l + i) % m)
      = ((klass S m ((l + 2 * i) % m)).card : ℤ) + (klass D m l).card + 2 - (klass A m i).card
        - (klass B m ((l + i) % m)).card := by
    intro i
    unfold zapasKlassov
    have h3 : (i + (l + i) % m) % m = (l + 2 * i) % m := by
      rw [Int.add_emod_emod]; congr 1; ring
    have h4 : ((l + i) % m - i) % m = l := by simp [raz_svoy hl]
    rw [h3, h4]
  simp only [h, sum_sub_distrib, sum_add_distrib]
  rw [ostatki_sdvig (fun x => ((klass B m x).card : ℤ)) l hm, summa_klassov A hm,
    summa_klassov B hm, raz_edinits _ hm, raz_edinits _ hm]
  ring

/-- Сумма запасов по парам `(r, t)` с `r + t = l`. -/
lemma summa_zapasov_summa (A B S D : Finset ℤ) {l m : ℤ} (hm : 1 ≤ m) (hl : l ∈ Ico 0 m) :
    ∑ i ∈ Ico 0 m, zapasKlassov A B S D m ((l - i) % m) i
      = ∑ i ∈ Ico 0 m, ((klass D m ((-l + 2 * i) % m)).card : ℤ) + m * (klass S m l).card + 2 * m
        - A.card - B.card := by
  have h : ∀ i, zapasKlassov A B S D m ((l - i) % m) i
      = ((klass D m ((-l + 2 * i) % m)).card : ℤ) + (klass S m l).card + 2
        - (klass A m ((l - i) % m)).card - (klass B m i).card := by
    intro i
    unfold zapasKlassov
    have h3 : (i - (l - i) % m) % m = (-l + 2 * i) % m := by
      rw [Int.sub_emod_emod]; congr 1; ring
    have h4 : ((l - i) % m + i) % m = l := by simp [raz_svoy hl]
    rw [h3, h4]
    ring
  simp only [h, sum_sub_distrib, sum_add_distrib]
  rw [ostatki_otrazh (fun x => ((klass A m x).card : ℤ)) l hm, summa_klassov A hm,
    summa_klassov B hm, raz_edinits _ hm, raz_edinits _ hm]
  ring

/-- Лемма 1, шаг 4. -/
theorem lemma_razmery : LemmaRazmery := by
  intro k A B S D m hL hm hz r hr hr'
  have hr : r ∈ Ico 0 m := mem_Ico.2 ⟨hr, hr'⟩
  have hA : (2 * k : ℤ) ≤ A.card := by exact_mod_cast hL.razA
  have hB : (2 * k : ℤ) ≤ B.card := by exact_mod_cast hL.razB
  have hS : (S.card : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hL.razS
  have hD : (D.card : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hL.razD
  have h1 := sum_nonneg fun t (ht : t ∈ Ico 0 m) => zapas_ost hz hr ht
  have h2 := sum_nonneg fun t (ht : t ∈ Ico 0 m) => zapas_ost hz ht hr
  have h3 := sum_nonneg fun t (ht : t ∈ Ico 0 m) => zapas_ost hz (raz_mem (r - t) hm) ht
  have h4 := sum_nonneg fun t (ht : t ∈ Ico 0 m) => zapas_ost hz ht (raz_mem (r + t) hm)
  rw [summa_zapasov_stroka A B S D r hm] at h1
  rw [summa_zapasov_stolbets A B S D r hm] at h2
  rw [summa_zapasov_summa A B S D hm hr] at h3
  rw [summa_zapasov_raznost A B S D hm hr] at h4
  have h5 := summa_klassov_cherez D (k + 2) hL.chetD (-r) hm
  have h6 := summa_klassov_cherez S (k + 2) hL.chetS r hm
  push_cast at h5 h6
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## Общий бюджет -/

/-- Четыре числа: положительные излишки над `4m+10` вместе не больше `X+Y+s+d+2m`. -/
private lemma chetyre {m X Y s d : ℤ} (hX : -(2 * m + 2) ≤ X) (hY : -(2 * m + 2) ≤ Y)
    (hs : -(2 * m + 4) ≤ s) (hd : -(2 * m + 4) ≤ d) (hm : 1 ≤ m) (h : 0 ≤ X + Y + s + d + 2 * m) :
    max 0 (X - (4 * m + 10)) + max 0 (Y - (4 * m + 10)) + max 0 (s - (4 * m + 10))
      + max 0 (d - (4 * m + 10)) ≤ X + Y + s + d + 2 * m := by
  omega

/-- Сумма по всем парам остатков четырёх функций от `r`, `t`, `r+t`, `t-r`. -/
private lemma summa_chetyreh (f g u v : ℤ → ℤ) {m : ℤ} (hm : 1 ≤ m) :
    ∑ r ∈ Ico 0 m, ∑ t ∈ Ico 0 m, (f r + g t + u ((r + t) % m) + v ((t - r) % m))
      = m * ∑ r ∈ Ico 0 m, (f r + g r + u r + v r) := by
  have h : ∀ r, ∑ t ∈ Ico 0 m, (f r + g t + u ((r + t) % m) + v ((t - r) % m))
      = m * f r + (∑ t ∈ Ico 0 m, g t + ∑ t ∈ Ico 0 m, u t + ∑ t ∈ Ico 0 m, v t) := by
    intro r
    have h1 : ∑ t ∈ Ico 0 m, v ((t - r) % m) = ∑ t ∈ Ico 0 m, v t := by
      rw [← ostatki_sdvig v (-r) hm]
      exact sum_congr rfl fun t _ => by rw [show t - r = -r + t by ring]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, raz_edinits _ hm, ostatki_sdvig u r hm,
      h1]
    ring
  simp only [h]
  rw [sum_add_distrib, raz_edinits _ hm, ← mul_sum]
  simp only [sum_add_distrib]
  ring

/-- Лемма 4 (общий бюджет). -/
theorem lemma_byudzhet : LemmaByudzhet := by
  intro k A B S D m y hL hm hz
  have hR := lemma_razmery k A B S D m hL hm hz
  have hA : (2 * k : ℤ) ≤ A.card := by exact_mod_cast hL.razA
  have hB : (2 * k : ℤ) ≤ B.card := by exact_mod_cast hL.razB
  have hS : (S.card : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hL.razS
  have hD : (D.card : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hL.razD
  have hp : ((B.filter (y ≤ ·)).card : ℤ) + (B.filter (· < y)).card = B.card := by
    have := card_filter_add_card_filter_not (s := B) (y ≤ ·)
    simp only [not_le] at this
    exact_mod_cast this
  have hBB : ∀ t, ((klass (B.filter (y ≤ ·)) m t).card : ℤ) ≤ (klass B m t).card := fun t => by
    exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
  -- одна пара классов
  have h1 : ∀ r ∈ Ico 0 m, ∀ t ∈ Ico 0 m, _ ≤ m * zapasKlassov A (B.filter (y ≤ ·)) S D m r t :=
    fun r hr t ht => by
      have hs := raz_mem (r + t) hm
      have hd := raz_mem (t - r) hm
      have a1 := (hR r (mem_Ico.1 hr).1 (mem_Ico.1 hr).2).1
      have a2 := (hR t (mem_Ico.1 ht).1 (mem_Ico.1 ht).2).2.1
      have a3 := (hR _ (mem_Ico.1 hs).1 (mem_Ico.1 hs).2).2.2.1
      have a4 := (hR _ (mem_Ico.1 hd).1 (mem_Ico.1 hd).2).2.2.2
      have a5 := mul_le_mul_of_nonneg_left (hBB t) (by omega : 0 ≤ m)
      have a6 := mul_nonneg (by omega : 0 ≤ m) (zapas_ost hz hr ht)
      unfold zapasKlassov at a6 ⊢
      refine (chetyre (m := m) (X := 2 * k - m * (klass A m r).card)
        (Y := 2 * k - m * (klass (B.filter (y ≤ ·)) m t).card)
        (s := m * (klass S m ((r + t) % m)).card - 2 * k)
        (d := m * (klass D m ((t - r) % m)).card - 2 * k)
        (by linarith) (by linarith) (by linarith) (by linarith) hm (by linarith)).trans ?_
      linarith
  -- сумма по всем парам
  have h2 := sum_le_sum fun r hr => sum_le_sum (h1 r hr)
  rw [summa_chetyreh (fun r => max 0 (2 * k - m * (klass A m r).card - (4 * m + 10)))
    (fun r => max 0 (2 * k - m * (klass (B.filter (y ≤ ·)) m r).card - (4 * m + 10)))
    (fun r => max 0 (m * (klass S m r).card - 2 * k - (4 * m + 10)))
    (fun r => max 0 (m * (klass D m r).card - 2 * k - (4 * m + 10))) hm] at h2
  simp only [← mul_sum] at h2
  rw [summa_zapasov A _ S D m hm] at h2
  refine (le_of_mul_le_mul_left h2 (by omega)).trans ?_
  have h3 : m * (zapas A (B.filter (y ≤ ·)) S D - 2) ≤ m * ((B.filter (· < y)).card + 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by omega)
    unfold zapas
    linarith
  linarith

end Granica.Porog

#print axioms Granica.Porog.lemma_razmery
#print axioms Granica.Porog.lemma_byudzhet
