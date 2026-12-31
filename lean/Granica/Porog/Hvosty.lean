import Granica.Porog.Osnova12
import Granica.Porog.PolovinaSil
import Granica.Porog.Klassy16

/-!
# Край не решётка: пункты 1, 3 и 4 (`dokazatelstva/reshetka.md`)

`lemma_raznosti_niza`: на нижней строке не меньше k-4 мест накрыто разностями.
`lemma_hvosty`: в хвостовых кусках вне класса `a` не больше 12 мест.
`lemma_mesta_klassa`: сколько мест может быть в классе `a` по модулю `d`.
-/

namespace Granica.Porog

open Finset

/-! ## Потери одной строки -/

private theorem otkl_neotr {E F U V : Finset ℤ} (hN : Nakryto E F U V) {y : ℤ} (hy : y ∈ F) (x : ℤ) :
    0 ≤ otkl E U V y x := by
  have h := hN x
  unfold otkl ind
  by_cases hx : x ∈ E
  · rcases h hx y hy with h | h <;> simp only [h, hx, ite_true] <;> split_ifs <;> omega
  · simp only [hx, ite_false]; split_ifs <;> omega

/-- Каждое место с разностью и без свободного столбца это потеря строки. -/
private theorem poteri_mest {E F U V M : Finset ℤ} (hN : Nakryto E F U V) {a b c : ℤ} (hc : c ∈ F)
    (hM : M ⊆ Icc a b) (h : ∀ x ∈ M, c - x ∈ V ∧ x ∉ E) : (M.card : ℤ) ≤ potStr E U V a b c := by
  unfold potStr
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine (sum_le_sum fun x hx => ?_).trans
    (sum_le_sum_of_subset_of_nonneg hM fun x _ _ => otkl_neotr hN hc x)
  obtain ⟨h1, h2⟩ := h x hx
  unfold otkl ind
  simp only [h1, h2, ite_true, ite_false]
  split_ifs <;> simp

/-! ## Пункт 1 -/

theorem lemma_raznosti_niza : LemmaRaznostiNiza := by
  intro k E F U V a b c t hN hE hF h1 h2 h3 h4
  -- столбцы накрыты на строке `c` суммами не больше c+b или разностями
  have h5 : E.card ≤ (U.filter (· ≤ c + b)).card + (mestaRaz V a b c).card := by
    rw [← card_image_of_injective (U.filter (· ≤ c + b)) (sub_left_injective (b := c))]
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    have h6 := hE.mezhdu x hx
    rcases hN x hx c hF.levyj with h | h
    · exact mem_union_left _ (mem_image.2 ⟨x + c, mem_filter.2 ⟨h, by omega⟩, by ring⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 h6, h⟩)
  obtain ⟨h7, h8⟩ := lemma_polovina_sil E F U V a b c t hN hE hF
  unfold zapas at h7 h8
  rcases le_or_gt (b - a) (t - c) with h | h
  · have := (h7 h).2
    omega
  · have := (h8 h).2
    omega

/-! ## Пункт 3 -/

theorem lemma_hvosty : LemmaHvosty := by
  intro E F U V a b c d hN hc hd hp hX
  set T := (mestaRaz V a b c \ vnutr V a b c d).filter fun x => (x - a) % d ≠ 0 with hT
  -- место хвоста: все места шагами 2d влево тоже накрыты разностями
  have hmem : ∀ x, x ∈ T ↔ (a ≤ x ∧ x ≤ b) ∧ c - x ∈ V ∧ (x - a) % d ≠ 0 ∧
      ∀ w, a ≤ w → w ≤ x → (x - w) % (2 * d) = 0 → c - w ∈ V := by
    intro x
    rw [hT, mem_filter, mem_sdiff]
    unfold vnutr mestaRaz
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, h2, h4, fun w h5 h6 h7 => ?_⟩
      by_contra h8
      exact h3 ⟨⟨h1, h2⟩, w, ⟨h5, h6⟩, h7, h8⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨h1, h2⟩, ?_⟩, h3⟩
      rintro ⟨_, w, ⟨h5, h6⟩, h7, h8⟩
      exact h8 (h4 w h5 h6 h7)
  -- близких мест не больше 8 + 4
  have hbl : (T.filter (· < a + 26 * d)).card ≤ 12 := by
    have h1 := card_filter_add_card_filter_not (s := T.filter (· < a + 26 * d)) (fun x => x ∈ E)
    have h2 : ((T.filter (· < a + 26 * d)).filter fun x => x ∈ E).card ≤ 4 := by
      refine (card_le_card fun x hx => ?_).trans hX
      obtain ⟨h3, h4⟩ := mem_filter.1 hx
      obtain ⟨h5, h6⟩ := mem_filter.1 h3
      obtain ⟨h7, h8, h9, _⟩ := (hmem x).1 h5
      exact mem_filter.2 ⟨h4, h7.1, h6, h9, h8⟩
    have h3 : (((T.filter (· < a + 26 * d)).filter fun x => x ∉ E).card : ℤ) ≤ potStr E U V a b c := by
      refine poteri_mest hN hc (fun x hx => ?_) fun x hx => ?_
      · exact mem_Icc.2 ((hmem x).1 (mem_filter.1 (mem_filter.1 hx).1).1).1
      · exact ⟨((hmem x).1 (mem_filter.1 (mem_filter.1 hx).1).1).2.1, (mem_filter.1 hx).2⟩
    omega
  -- дальних мест нет: иначе близких было бы 13
  have hdal : T.filter (· < a + 26 * d) = T := by
    refine filter_true_of_mem fun x hx => ?_
    by_contra hx'
    obtain ⟨h1, h2, h3, h4⟩ := (hmem x).1 hx
    have hd2 : (0 : ℤ) < 2 * d := by omega
    set r := (x - a) % (2 * d) with hr
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr1 : r < 2 * d := Int.emod_lt_of_pos _ hd2
    have hxr : 2 * d * ((x - a) / (2 * d)) + r = x - a := Int.mul_ediv_add_emod _ _
    have h5 : ((range 13).image fun j : ℕ => a + r + 2 * d * j).card = 13 := by
      rw [card_image_of_injective _ fun i j h => ?_, card_range]
      have h' : a + r + 2 * d * (i : ℤ) = a + r + 2 * d * j := h
      exact_mod_cast mul_left_cancel₀ hd2.ne' (add_left_cancel h')
    have h6 : ((range 13).image fun j : ℕ => a + r + 2 * d * j) ⊆ T.filter (· < a + 26 * d) := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
      have hj1 : (j : ℤ) ≤ 12 := by have := mem_range.1 hj; omega
      have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
      have h7 : 0 ≤ 2 * d * (j : ℤ) := mul_nonneg hd2.le hj0
      have h8 : 2 * d * (j : ℤ) ≤ 2 * d * 12 := mul_le_mul_of_nonneg_left hj1 hd2.le
      have h9 : x - (a + r + 2 * d * j) = 2 * d * ((x - a) / (2 * d) - j) := by linarith
      have h10 : ∀ w, a ≤ w → w ≤ a + r + 2 * d * j → (a + r + 2 * d * j - w) % (2 * d) = 0 →
          c - w ∈ V := by
        intro w h11 h12 h13
        refine h4 w h11 (by omega) (Int.emod_eq_zero_of_dvd ?_)
        have h14 := dvd_add (Dvd.intro _ h9.symm) (Int.dvd_of_emod_eq_zero h13)
        rwa [show x - (a + r + 2 * d * j) + (a + r + 2 * d * j - w) = x - w by ring] at h14
      refine mem_filter.2 ⟨(hmem _).2 ⟨⟨by omega, by omega⟩, h10 _ (by omega) le_rfl (by simp), ?_, h10⟩,
        by omega⟩
      intro h11
      refine h3 (Int.emod_eq_zero_of_dvd ?_)
      have h13 : d ∣ x - (a + r + 2 * d * j) := ⟨2 * ((x - a) / (2 * d) - j), by rw [h9]; ring⟩
      have h12 := dvd_add h13 (Int.dvd_of_emod_eq_zero h11)
      rwa [show x - (a + r + 2 * d * j) + (a + r + 2 * d * j - a) = x - a by ring] at h12
    have h7 := card_le_card h6
    omega
  rw [hdal] at hbl
  exact_mod_cast hbl

/-! ## Пункт 4 -/

/-- Одинаковые остатки. -/
private theorem ost_h {x a d : ℤ} (h : (x - a) % d = 0) : x % d = a % d :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.2 h

/-- На отрезке длины не больше `4k` в одном классе не больше 4k/d + 1 мест. -/
private theorem mesta_na_doske (V : Finset ℤ) {a b c d : ℤ} {k : ℕ} (hd : 1 ≤ d) (hab : a ≤ b)
    (h : b - a ≤ 4 * k) : d * ((mestaKlassa V a b c d).card : ℤ) ≤ 4 * k + d := by
  have h1 : mestaKlassa V a b c d ⊆ (Icc 0 ((b - a) / d)).image fun q => a + d * q := by
    intro x hx
    obtain ⟨h2, h3⟩ := mem_filter.1 hx
    have h4 := mem_Icc.1 (mem_filter.1 h2).1
    have h5 := Int.mul_ediv_add_emod (x - a) d
    refine mem_image.2 ⟨(x - a) / d, mem_Icc.2 ⟨Int.ediv_nonneg (by omega) (by omega),
      Int.ediv_le_ediv (by omega) (by omega)⟩, by linarith⟩
  have h2 := (card_le_card h1).trans card_image_le
  have h3 : 0 ≤ (b - a) / d := Int.ediv_nonneg (by omega) (by omega)
  rw [Int.card_Icc] at h2
  have h4 : ((mestaKlassa V a b c d).card : ℤ) ≤ (b - a) / d + 1 := by omega
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ d by omega)
  have h6 := Int.mul_ediv_add_emod (b - a) d
  have h7 := Int.emod_nonneg (b - a) (show d ≠ 0 by omega)
  linarith

theorem lemma_mesta_klassa : LemmaMestaKlassa := by
  intro k E F U V a b c t d hL _ hE hF hd
  have hA := hL.doskaA _ hE.levyj
  have hB := hL.doskaA _ hE.pravyj
  have hab := (hE.mezhdu _ hE.pravyj).1
  have r1 := hL.razA
  have r2 := hL.razB
  have r3 := hL.razS
  have r4 := hL.razD
  refine ⟨mesta_na_doske V hd hab (by omega), fun hz => ⟨fun hp => ?_, fun hd2 => ?_⟩⟩
  · -- класс столбцов невелик, остальные места это потери
    have h1 := summa_zapasov_stroka E F U V (a % d) hd
    have h2 : 0 ≤ ∑ s ∈ Ico 0 d, zapasKlassov E F U V d (a % d) s := sum_nonneg fun s hs =>
      hz _ s (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)) (mem_Ico.1 hs).1
        (mem_Ico.1 hs).2
    have h3 := card_filter_add_card_filter_not (s := mestaKlassa V a b c d) (fun x => x ∈ E)
    have h4 : ((mestaKlassa V a b c d).filter fun x => x ∈ E).card ≤ (klass E d (a % d)).card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨h5, h6⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨h6, ost_h (mem_filter.1 h5).2⟩
    have h5 : (((mestaKlassa V a b c d).filter fun x => x ∉ E).card : ℤ) ≤ potStr E U V a b c := by
      refine poteri_mest hL.nakryto hF.levyj (fun x hx => ?_) fun x hx => ?_
      · exact (mem_filter.1 (mem_filter.1 (mem_filter.1 hx).1).1).1
      · exact ⟨(mem_filter.1 (mem_filter.1 (mem_filter.1 hx).1).1).2, (mem_filter.1 hx).2⟩
    have h6 : ((mestaKlassa V a b c d).card : ℤ) ≤ (klass E d (a % d)).card + 8 := by omega
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ d by omega)
    rw [h1] at h2
    have r1' : (2 * k : ℤ) ≤ F.card := by exact_mod_cast r2
    have r3' : (U.card : ℤ) ≤ 2 * k + 1 := by exact_mod_cast r3
    have r4' : (V.card : ℤ) ≤ 2 * k + 1 := by exact_mod_cast r4
    linarith
  · subst hd2
    -- оба класса столбцов и строк не меньше k-3
    have hI : Ico (0 : ℤ) 2 = {0, 1} := by decide
    have hE2 := summa_klassov E hd
    have hF2 := summa_klassov F hd
    have hEi : ∀ i, 0 ≤ i → i < 2 → ((klass E 2 i).card : ℤ) ≤ k + 3 := by
      intro i h0 h1
      have h2 := summa_zapasov_stroka E F U V i hd
      have h3 : 0 ≤ ∑ s ∈ Ico (0 : ℤ) 2, zapasKlassov E F U V 2 i s :=
        sum_nonneg fun s hs => hz i s h0 h1 (mem_Ico.1 hs).1 (mem_Ico.1 hs).2
      omega
    have hFi : ∀ i, 0 ≤ i → i < 2 → ((klass F 2 i).card : ℤ) ≤ k + 3 := by
      intro i h0 h1
      have h2 := summa_zapasov_stolbets E F U V i hd
      have h3 : 0 ≤ ∑ s ∈ Ico (0 : ℤ) 2, zapasKlassov E F U V 2 s i :=
        sum_nonneg fun s hs => hz s i (mem_Ico.1 hs).1 (mem_Ico.1 hs).2 h0 h1
      omega
    rw [hI, sum_pair (by norm_num)] at hE2 hF2
    have hEa : (k : ℤ) - 3 ≤ (klass E 2 (a % 2)).card := by
      have h0 := hEi 0 le_rfl (by norm_num)
      have h1 := hEi 1 (by norm_num) (by norm_num)
      rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [h] <;> omega
    have hFc : (k : ℤ) - 3 ≤ (klass F 2 (c % 2)).card := by
      have h0 := hFi 0 le_rfl (by norm_num)
      have h1 := hFi 1 (by norm_num) (by norm_num)
      rcases Int.emod_two_eq_zero_or_one c with h | h <;> rw [h] <;> omega
    have hU : (klass U 2 ((a % 2 + c % 2) % 2)).card ≤ k + 2 := hL.chetS _
    have hV : (klass V 2 ((c % 2 - a % 2) % 2)).card ≤ k + 2 := hL.chetD _
    -- места класса это разности не больше c-a нужного класса
    have hQ : (mestaKlassa V a b c 2).card
        ≤ ((klass V 2 ((c % 2 - a % 2) % 2)).filter (· ≤ c - a)).card := by
      refine card_le_card_of_injOn (fun x => c - x) (fun x hx => ?_) fun x _ y _ h => by
        have h' : c - x = c - y := h
        omega
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      have h5 := (mem_Icc.1 h3).1
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨h4, ?_⟩, ?_⟩)
      · show (c - x) % 2 = _
        omega
      · show c - x ≤ c - a
        omega
    have ha : a ∈ klass E 2 (a % 2) := mem_filter.2 ⟨hE.levyj, rfl⟩
    have hc : c ∈ klass F 2 (c % 2) := mem_filter.2 ⟨hF.levyj, rfl⟩
    obtain ⟨h1, h2⟩ := lemma_polovina_sil _ _ _ _ a _ c _ (nakryto_klassy hL.nakryto 2 (a % 2) (c % 2))
      ⟨ha, max'_mem _ ⟨a, ha⟩, fun x hx => ⟨(hE.mezhdu x (mem_filter.1 hx).1).1, le_max' _ x hx⟩⟩
      ⟨hc, max'_mem _ ⟨c, hc⟩, fun x hx => ⟨(hF.mezhdu x (mem_filter.1 hx).1).1, le_max' _ x hx⟩⟩
    unfold zapas at h1 h2
    rcases le_or_gt ((klass E 2 (a % 2)).max' ⟨a, ha⟩ - a) ((klass F 2 (c % 2)).max' ⟨c, hc⟩ - c)
      with h | h
    · have := (h1 h).1
      omega
    · have := (h2 h).1
      omega

end Granica.Porog

#print axioms Granica.Porog.lemma_raznosti_niza
#print axioms Granica.Porog.lemma_hvosty
#print axioms Granica.Porog.lemma_mesta_klassa
