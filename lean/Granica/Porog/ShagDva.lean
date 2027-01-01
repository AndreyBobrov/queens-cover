import Granica.Porog.UgolReshetka
import Granica.Porog.KuskiDyry
import Granica.Porog.NetPustyh
import Granica.Porog.Kvadrat
import Granica.Porog.Sborka11

/-!
# Шаг d ≥ 2 невозможен (`dokazatelstva/ugol-poteri.md`, раздел 6, теорема 2)

Если у угла нарушителя свободные линии стоят решёткой с шагом d (теорема 1), а занятые разности jd идут подряд хотя бы
до |j| = 64, то d = 1. Здесь k ≥ 587, угол любой из четырёх.

Читать с конца: `ugol_sploshnoj` (теоремы 1 и 2 вместе), `shag_raven_odnomu` (теорема 2), `shag_dva_linii` (набор линий,
здесь всё доказательство). Ход: берём первую тройку свободных строк f, f+d, f+2d. На строке f разностей почти k
(`mest_ne_menshe`). Но внутренних кусков мало (`kuski_h`), хвостов вне класса `a` не больше 8 (`hvosty_vne_klassa`), а в
классе `a` мест не больше 2k/d (`klass_cherez_poteri`), при d = 2 около k/2 (`klass_polovina`), при d ≥ 6 не больше 4k/d.
Отдельная оценка для d = 3, как в тексте, не понадобилась.
-/

namespace Granica.Porog

open Finset

/-! ## Хвосты вне класса `a` -/

/-- Каждое место с разностью и без свободного столбца это потеря строки. -/
private theorem poteri_za_mesta {E F U V M : Finset ℤ} (hN : Nakryto E F U V) {a b c : ℤ} (hc : c ∈ F)
    (hM : M ⊆ Icc a b) (h : ∀ x ∈ M, c - x ∈ V ∧ x ∉ E) : (M.card : ℤ) ≤ potStr E U V a b c := by
  unfold potStr
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine (sum_le_sum fun x hx => ?_).trans
    (sum_le_sum_of_subset_of_nonneg hM fun x _ _ => by rw [← poterya_stroka hc]; exact poterya_neotr hN _)
  obtain ⟨h1, h2⟩ := h x hx
  unfold otkl ind
  simp only [h1, h2, ite_true, ite_false]
  split_ifs <;> simp

/-- **Хвосты.** Строка f = c + r, 0 ≤ r < l, r кратно d. До отступа l свободные столбцы и строки стоят в решётке с шагом d.
Тогда в хвостовых кусках строки `f` вне класса `a` не больше 8 мест. -/
theorem hvosty_vne_klassa {E F U V : Finset ℤ} {a b c t d l r : ℤ} (hN : Nakryto E F U V) (hE : Kraya E a b)
    (hF : Kraya F c t) (hab : a < b) (hz : zapas E F U V ≤ 4) (hd : 1 ≤ d) (hl : 18 * d ≤ l) (hlH : l ≤ t - c)
    (hr0 : 0 ≤ r) (hrl : r < l) (hrd : d ∣ r) (kE : ∀ x ∈ E, x < a + l → d ∣ x - a) (kF : ∀ y ∈ F, y < c + l → d ∣ y - c) :
    (((mestaRaz V a b (c + r) \ vnutr V a b (c + r) d).filter fun x => (x - a) % d ≠ 0).card : ℤ) ≤ 8 := by
  set T := (mestaRaz V a b (c + r) \ vnutr V a b (c + r) d).filter fun x => (x - a) % d ≠ 0 with hT
  -- место хвоста: все места шагами 2d влево тоже накрыты разностями
  have hmem : ∀ x, x ∈ T ↔ (a ≤ x ∧ x ≤ b) ∧ c + r - x ∈ V ∧ ¬ d ∣ x - a ∧
      ∀ w, a ≤ w → w ≤ x → (x - w) % (2 * d) = 0 → c + r - w ∈ V := by
    intro x
    rw [hT, mem_filter, mem_sdiff, Ne, ← Int.dvd_iff_emod_eq_zero]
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
  -- близкие места это потери столбца `a` (слева от a+r) и строки `c` (справа)
  have hbl : ((T.filter (· < a + r + l)).card : ℤ) ≤ 8 := by
    set B := T.filter (· < a + r + l) with hB
    have hBm : ∀ x ∈ B, (a ≤ x ∧ x ≤ b) ∧ c + r - x ∈ V ∧ ¬ d ∣ x - a ∧ x < a + r + l := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      obtain ⟨h3, h4, h5, _⟩ := (hmem x).1 h1
      exact ⟨h3, h4, h5, h2⟩
    have h0 := card_filter_add_card_filter_not (s := B) (· < a + r)
    have hDa : DyryStolbtsa F U V a c t ((B.filter (· < a + r)).image fun x => c + a + r - x) := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨h1, h2, h3, _⟩ := hBm x hx1
      refine ⟨by omega, by omega, fun hy => h3 ?_, Or.inr (by rwa [show c + a + r - x - a = c + r - x by ring])⟩
      have h4 := dvd_sub hrd (kF _ hy (by omega))
      rwa [show r - (c + a + r - x - c) = x - a by ring] at h4
    have hDb : DyryStolbtsa F U V b c t ∅ := fun y hy => absurd hy (notMem_empty y)
    have h1 := poteri_s_dyrami hN hE hF hab (by omega) hDa hDb
    have h2 : ((B.filter fun x => ¬ x < a + r).card : ℤ) ≤ potStr E U V a b c := by
      rw [← card_image_of_injective _ (sub_left_injective (b := r))]
      refine poteri_za_mesta hN hF.levyj (fun z hz => ?_) fun z hz => ?_ <;> obtain ⟨x, hx, rfl⟩ := mem_image.1 hz <;>
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx <;> obtain ⟨h1, h2, h3, h4⟩ := hBm x hx1
      · exact mem_Icc.2 (by omega)
      · refine ⟨by rwa [show c - (x - r) = c + r - x by ring], fun hy => h3 ?_⟩
        have h5 := dvd_add hrd (kE _ hy (by omega))
        rwa [show r + (x - r - a) = x - a by ring] at h5
    have h3 : 0 ≤ potStr E U V a b t := potStr_neotr hN a b hF.pravyj
    have h4 : 0 ≤ mimo U V a b c t := by unfold mimo; positivity
    rw [card_image_of_injective _ fun x y h => sub_right_injective h, card_empty] at h1
    push_cast at h1
    omega
  -- дальних мест нет: иначе близких было бы 9
  have hdal : T.filter (· < a + r + l) = T := by
    refine filter_true_of_mem fun x hx => ?_
    by_contra hx'
    obtain ⟨h1, h2, h3, h4⟩ := (hmem x).1 hx
    have hd2 : (0 : ℤ) < 2 * d := by omega
    set s := (x - a) % (2 * d) with hs
    have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
    have hs1 : s < 2 * d := Int.emod_lt_of_pos _ hd2
    have hxs : 2 * d * ((x - a) / (2 * d)) + s = x - a := Int.mul_ediv_add_emod _ _
    have h5 : ((Icc (0 : ℤ) 8).image fun j => a + s + 2 * d * j).card = 9 := by
      rw [card_image_of_injective _ fun i j h => ?_]
      · rfl
      · have h' : a + s + 2 * d * i = a + s + 2 * d * j := h
        exact mul_left_cancel₀ hd2.ne' (add_left_cancel h')
    have h6 : ((Icc (0 : ℤ) 8).image fun j => a + s + 2 * d * j) ⊆ T.filter (· < a + r + l) := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
      obtain ⟨hj0, hj1⟩ := mem_Icc.1 hj
      have h7 : 0 ≤ 2 * d * j := mul_nonneg hd2.le hj0
      have h8 : 2 * d * j ≤ 2 * d * 8 := mul_le_mul_of_nonneg_left hj1 hd2.le
      have h9 : x - (a + s + 2 * d * j) = 2 * d * ((x - a) / (2 * d) - j) := by linarith
      have h10 : ∀ w, a ≤ w → w ≤ a + s + 2 * d * j → (a + s + 2 * d * j - w) % (2 * d) = 0 →
          c + r - w ∈ V := by
        intro w h11 h12 h13
        refine h4 w h11 (by omega) (Int.emod_eq_zero_of_dvd ?_)
        have h14 := dvd_add (Dvd.intro _ h9.symm) (Int.dvd_of_emod_eq_zero h13)
        rwa [show x - (a + s + 2 * d * j) + (a + s + 2 * d * j - w) = x - w by ring] at h14
      refine mem_filter.2 ⟨(hmem _).2 ⟨⟨by omega, by omega⟩, h10 _ (by omega) le_rfl (by simp), fun h11 => h3 ?_, h10⟩,
        by omega⟩
      have h13 : d ∣ x - (a + s + 2 * d * j) := ⟨2 * ((x - a) / (2 * d) - j), by rw [h9]; ring⟩
      have h12 := dvd_add h13 h11
      rwa [show x - (a + s + 2 * d * j) + (a + s + 2 * d * j - a) = x - a by ring] at h12
    have h7 := card_le_card h6
    omega
  rwa [hdal] at hbl

/-! ## Места класса `a` -/

/-- На отрезке длины не больше `4k` в одном классе не больше 4k/d + 1 мест. -/
private theorem klass_na_doske (V : Finset ℤ) {a b c d : ℤ} {k : ℕ} (hd : 1 ≤ d) (hab : a ≤ b)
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

/-- Мест класса `a` на свободной строке `f` не больше, чем столбцов этого класса и потерь. Классы не пустые. -/
private theorem klass_cherez_poteri {k : ℕ} {E F U V : Finset ℤ} {a b f d : ℤ} (L : Linii k E F U V) (hf : f ∈ F)
    (hd : 1 ≤ d) (hz : ZapasNeotr E F U V d) :
    d * ((mestaKlassa V a b f d).card : ℤ) ≤ 2 * k + 2 + 2 * d + d * potStr E U V a b f := by
  have h1 := summa_zapasov_stroka E F U V (a % d) hd
  have h2 : 0 ≤ ∑ s ∈ Ico 0 d, zapasKlassov E F U V d (a % d) s := sum_nonneg fun s hs =>
    hz _ s (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)) (mem_Ico.1 hs).1 (mem_Ico.1 hs).2
  have h3 := card_filter_add_card_filter_not (s := mestaKlassa V a b f d) (fun x => x ∈ E)
  have h4 : ((mestaKlassa V a b f d).filter fun x => x ∈ E).card ≤ (klass E d (a % d)).card := by
    refine card_le_card fun x hx => ?_
    obtain ⟨h5, h6⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨h6, Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (mem_filter.1 h5).2⟩
  have h5 : (((mestaKlassa V a b f d).filter fun x => x ∉ E).card : ℤ) ≤ potStr E U V a b f := by
    refine poteri_za_mesta L.nakryto hf (fun x hx => ?_) fun x hx => ?_
    · exact (mem_filter.1 (mem_filter.1 (mem_filter.1 hx).1).1).1
    · exact ⟨(mem_filter.1 (mem_filter.1 (mem_filter.1 hx).1).1).2, (mem_filter.1 hx).2⟩
  have h6 : ((mestaKlassa V a b f d).card : ℤ) ≤ (klass E d (a % d)).card + potStr E U V a b f := by omega
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ d by omega)
  rw [h1] at h2
  have r1 : (2 * k : ℤ) ≤ F.card := by exact_mod_cast L.razB
  have r3 : (U.card : ℤ) ≤ 2 * k + 1 := by exact_mod_cast L.razS
  have r4 : (V.card : ℤ) ≤ 2 * k + 1 := by exact_mod_cast L.razD
  linarith

/-- При d = 2 мест класса `a` на строке `f`, ниже которой i свободных строк, не больше (k+26)/2 + 1,5i. -/
private theorem klass_polovina {k : ℕ} {E F U V : Finset ℤ} {a b c t f : ℤ} (L : Linii k E F U V) (hE : Kraya E a b)
    (hF : Kraya F c t) (hf : f ∈ F) (hz : ZapasNeotr E F U V 2) :
    2 * ((mestaKlassa V a b f 2).card : ℤ) ≤ k + 26 + 3 * (F.filter (· < f)).card := by
  have r1 := L.razA
  have r2 := L.razB
  have r3 := L.razS
  have r4 := L.razD
  have hI : Ico (0 : ℤ) 2 = {0, 1} := by decide
  have hE2 := summa_klassov E (show (1 : ℤ) ≤ 2 by norm_num)
  have hF2 := summa_klassov F (show (1 : ℤ) ≤ 2 by norm_num)
  have hEi : ∀ i, 0 ≤ i → i < 2 → ((klass E 2 i).card : ℤ) ≤ k + 3 := by
    intro i h0 h1
    have h2 := summa_zapasov_stroka E F U V i (show (1 : ℤ) ≤ 2 by norm_num)
    have h3 : 0 ≤ ∑ s ∈ Ico (0 : ℤ) 2, zapasKlassov E F U V 2 i s :=
      sum_nonneg fun s hs => hz i s h0 h1 (mem_Ico.1 hs).1 (mem_Ico.1 hs).2
    omega
  have hFi : ∀ i, 0 ≤ i → i < 2 → ((klass F 2 i).card : ℤ) ≤ k + 3 := by
    intro i h0 h1
    have h2 := summa_zapasov_stolbets E F U V i (show (1 : ℤ) ≤ 2 by norm_num)
    have h3 : 0 ≤ ∑ s ∈ Ico (0 : ℤ) 2, zapasKlassov E F U V 2 s i :=
      sum_nonneg fun s hs => hz s i (mem_Ico.1 hs).1 (mem_Ico.1 hs).2 h0 h1
    omega
  rw [hI, sum_pair (by norm_num)] at hE2 hF2
  have hEa : (k : ℤ) - 3 ≤ (klass E 2 (a % 2)).card := by
    have h0 := hEi 0 le_rfl (by norm_num)
    have h1 := hEi 1 (by norm_num) (by norm_num)
    rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [h] <;> omega
  -- строки ниже `f` убраны
  obtain ⟨hN', hF'⟩ := bez_nizhnih L.nakryto hF hf
  set F' := F.filter (f ≤ ·) with hF'd
  have hFc : (k : ℤ) - 3 - (F.filter (· < f)).card ≤ (klass F' 2 (f % 2)).card := by
    have h0 := hFi 0 le_rfl (by norm_num)
    have h1 := hFi 1 (by norm_num) (by norm_num)
    have h2 : (klass F 2 (f % 2)).card ≤ (klass F' 2 (f % 2)).card + (F.filter (· < f)).card := by
      refine (card_le_card (t := klass F' 2 (f % 2) ∪ F.filter (· < f)) fun y hy => ?_).trans (card_union_le _ _)
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      rcases lt_or_ge y f with r | r
      · exact mem_union_right _ (mem_filter.2 ⟨y1, r⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨y1, r⟩, y2⟩)
    rcases Int.emod_two_eq_zero_or_one f with h | h <;> rw [h] at h2 ⊢ <;> omega
  have hU : (klass U 2 ((a % 2 + f % 2) % 2)).card ≤ k + 2 := L.chetS _
  have hV : (klass V 2 ((f % 2 - a % 2) % 2)).card ≤ k + 2 := L.chetD _
  -- места класса это разности не больше f-a нужного класса
  have hQ : (mestaKlassa V a b f 2).card ≤ ((klass V 2 ((f % 2 - a % 2) % 2)).filter (· ≤ f - a)).card := by
    refine card_le_card_of_injOn (fun x => f - x) (fun x hx => ?_) fun x _ y _ h => sub_right_injective h
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    have h5 := (mem_Icc.1 h3).1
    exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨h4, by dsimp only; omega⟩, by dsimp only; omega⟩)
  have ha : a ∈ klass E 2 (a % 2) := mem_filter.2 ⟨hE.levyj, rfl⟩
  have hc : f ∈ klass F' 2 (f % 2) := mem_filter.2 ⟨hF'.levyj, rfl⟩
  obtain ⟨h1, h2⟩ := lemma_polovina_sil _ _ _ _ a _ f _ (nakryto_klassy hN' 2 (a % 2) (f % 2))
    ⟨ha, max'_mem _ ⟨a, ha⟩, fun x hx => ⟨(hE.mezhdu x (mem_filter.1 hx).1).1, le_max' _ x hx⟩⟩
    ⟨hc, max'_mem _ ⟨f, hc⟩, fun x hx => ⟨(hF'.mezhdu x (mem_filter.1 hx).1).1, le_max' _ x hx⟩⟩
  unfold zapas at h1 h2
  rcases le_or_gt ((klass E 2 (a % 2)).max' ⟨a, ha⟩ - a) ((klass F' 2 (f % 2)).max' ⟨f, hc⟩ - f) with h | h
  · have := (h1 h).1
    omega
  · have := (h2 h).1
    omega

/-! ## Теорема 2 для набора линий -/

/-- Числа в конце доказательства. `i`, `h₀` свободные строки и дыры ниже первой тройки, `h₁` дыры выше, `P` потери
строки `f`, `n` места с разностью, из них `v` внутренних, `w` в хвостах, `K` в классе `a`. -/
private theorem chisla_shaga {k d i h₀ h₁ n v w K P : ℤ} (hk : 587 ≤ k) (hd : 2 ≤ d) (hdk : 16 * d < k) (i0 : 0 ≤ i)
    (ih : i ≤ 2 * h₀) (h10 : 0 ≤ h₁) (hh : h₀ + h₁ ≤ 4) (hn : 2 * k - 9 - 3 * i ≤ 2 * n) (hs : n ≤ v + w + K)
    (hv : v ≤ (1 + h₁) * (18 + 4 * i - 2 * h₁) + d) (hw : w ≤ 8) (hP : P ≤ 8 + 2 * i)
    (K2 : d = 2 → 2 * K ≤ k + 26 + 3 * i) (K5 : d ≤ 5 → d * K ≤ 2 * k + 2 + 2 * d + d * P) (Kb : d * K ≤ 4 * k + d) :
    False := by
  have h90 : (1 + h₁) * (18 + 4 * i - 2 * h₁) ≤ 90 := by
    have h4 : h₁ ≤ 4 := by omega
    interval_cases h₁ <;> omega
  rcases le_or_gt d 5 with h5 | h5
  · have K5 := K5 h5
    interval_cases d <;> omega
  · have h1 : d * (2 * k - 2 * d - 229) ≤ d * (2 * K) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : d * (2 * K) ≤ 8 * k + 2 * d := by linarith
    rcases le_or_gt d 36 with h6 | h6
    · nlinarith [mul_nonneg (show 0 ≤ d - 6 by omega) (show 0 ≤ 36 - d by omega),
        mul_nonneg (show 0 ≤ d - 4 by omega) (sub_nonneg.2 hk)]
    · nlinarith [mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ k - 16 * d by omega)]

/-- **Теорема 2 для набора линий**, дыр среди строк не больше четырёх. -/
theorem shag_dva_linii {k : ℕ} {E F U V : Finset ℤ} {a b c t d l : ℤ} (hk : 587 ≤ k) (L : Linii k E F U V)
    (hE : Kraya E a b) (hF : Kraya F c t) (hp : d ≤ 5 → pustyhKlassov E d = 0 ∧ pustyhKlassov F d = 0) (hd : 2 ≤ d)
    (hl : 64 * d < l) (hlW : l ≤ b - a) (hlH : l ≤ t - c) (kE : ∀ x ∈ E, x < a + l → d ∣ x - a)
    (kF : ∀ y ∈ F, y < c + l → d ∣ y - c) (hV : ∀ j : ℤ, |j| ≤ 64 → c - a + j * d ∈ V)
    (hdy : ((Icc (0 : ℤ) 64).filter fun j => c + j * d ∉ F).card ≤ 4) : False := by
  have hN := L.nakryto
  have hz := (zapas_linii L (by omega)).2
  have hab : a < b := by omega
  have b1 := L.doskaA _ hE.levyj
  have b2 := L.doskaA _ hE.pravyj
  have hd0 : 0 < d := by omega
  -- первая тройка f, f+d, f+2d
  obtain ⟨j₀, j0, j1, f0, f1, f2, htr⟩ := pervaya_trojka (F := F) (c := c) (d := d) (M := 64) 4 0 hdy (by norm_num)
  set I := (Ico 0 j₀).filter fun j => c + j * d ∈ F with hI
  set H₀ := (Ico 0 j₀).filter fun j => c + j * d ∉ F with hH₀
  set H₁ := (Icc j₀ 64).filter fun j => c + j * d ∉ F with hH₁
  have cI : I.card + H₀.card = j₀.toNat := by
    have := card_filter_add_card_filter_not (s := Ico 0 j₀) (fun j => c + j * d ∈ F)
    rw [Int.card_Ico, sub_zero] at this
    exact this
  have cH : H₀.card + H₁.card ≤ 4 := by
    refine le_trans ?_ hdy
    rw [← card_union_of_disjoint (disjoint_left.2 fun j h1 h2 => by
      have := mem_Ico.1 (mem_filter.1 h1).1; have := mem_Icc.1 (mem_filter.1 h2).1; omega)]
    refine card_le_card (union_subset (fun j hj => ?_) fun j hj => ?_) <;> obtain ⟨h1, h2⟩ := mem_filter.1 hj
    · have := mem_Ico.1 h1; exact mem_filter.2 ⟨mem_Icc.2 (by omega), h2⟩
    · have := mem_Icc.1 h1; exact mem_filter.2 ⟨mem_Icc.2 (by omega), h2⟩
  obtain ⟨f, hf⟩ : ∃ f, f = c + j₀ * d := ⟨_, rfl⟩
  have e1 : c + (j₀ + 1) * d = f + d := by rw [hf]; ring
  have e2 : c + (j₀ + 2) * d = f + 2 * d := by rw [hf]; ring
  rw [← hf] at f0
  rw [e1] at f1
  rw [e2] at f2
  have mon : ∀ i j : ℤ, i ≤ j → i * d ≤ j * d := fun i j h => mul_le_mul_of_nonneg_right h hd0.le
  have r0 := mon 0 j₀ j0
  have r1 := mon j₀ 62 (by omega)
  -- ниже f только строки решётки
  have niz : ∀ y ∈ F, y < f + d → ∃ j, 0 ≤ j ∧ j ≤ j₀ ∧ y = c + j * d := fun y hy h => by
    obtain ⟨j, hj⟩ := kF y hy (by omega)
    have h0 := (hF.mezhdu y hy).1
    refine ⟨j, ?_, ?_, by linarith⟩
    · exact nonneg_of_mul_nonneg_right (show 0 ≤ d * j by omega) hd0
    · by_contra hc
      have := mon (j₀ + 1) j (by omega)
      linarith
  have i1 : (F.filter (· < f)).card ≤ I.card := by
    refine (card_le_card (t := I.image fun j => c + j * d) fun y hy => ?_).trans card_image_le
    obtain ⟨y1, y2⟩ := mem_filter.1 hy
    obtain ⟨j, h0, h1, rfl⟩ := niz y y1 (by omega)
    refine mem_image.2 ⟨j, mem_filter.2 ⟨mem_Ico.2 ⟨h0, lt_of_le_of_ne h1 fun h => ?_⟩, y1⟩, rfl⟩
    rw [h] at y2; omega
  have i2 : (F.filter (· < f + d)).card ≤ I.card + 1 := by
    refine (card_le_card (t := insert f (F.filter (· < f))) fun y hy => ?_).trans ((card_insert_le _ _).trans (by omega))
    obtain ⟨y1, y2⟩ := mem_filter.1 hy
    obtain ⟨j, h0, h1, rfl⟩ := niz y y1 y2
    rcases h1.lt_or_eq with h | h
    · refine mem_insert_of_mem (mem_filter.2 ⟨y1, ?_⟩)
      have := mon (j + 1) j₀ (by omega)
      linarith
    · rw [mem_insert, hf, h]; exact Or.inl rfl
  -- дыры выше f стоят потерь столбца a
  have cD : (H₁.image fun j => c + j * d).card = H₁.card := card_image_of_injective _ fun i j h =>
    mul_right_cancel₀ hd0.ne' (add_left_cancel h)
  have dyra : ∀ j ∈ H₁, j₀ + 2 < j ∧ j ≤ 64 ∧ c + j * d ∉ F := fun j hj => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    have h1 := mem_Icc.1 h1
    have n0 : j ≠ j₀ := fun h => h2 (by rw [h, ← hf]; exact f0)
    have n1 : j ≠ j₀ + 1 := fun h => h2 (by rw [h, e1]; exact f1)
    have n2 : j ≠ j₀ + 2 := fun h => h2 (by rw [h, e2]; exact f2)
    exact ⟨by omega, h1.2, h2⟩
  have hDa : ∀ y₀, y₀ ≤ f + d → DyryStolbtsa F U V a y₀ t (H₁.image fun j => c + j * d) := fun y₀ hy₀ y hy => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    obtain ⟨h1, h2, h3⟩ := dyra j hj
    have m1 := mon (j₀ + 2) j h1.le
    have m2 := mon j 64 h2
    refine ⟨by linarith, by omega, h3, Or.inr ?_⟩
    have := hV j (abs_le.2 (by omega))
    rwa [show c + j * d - a = c - a + j * d by ring]
  have hDb : ∀ y₀, DyryStolbtsa F U V b y₀ t ∅ := fun y₀ y hy => absurd hy (notMem_empty y)
  have hm : ∀ y₀, 0 ≤ mimo U V a b y₀ t := fun y₀ => by unfold mimo; positivity
  have p1 := poteri_stroki hN hE hF hab f0 (by omega) (hDa f (by omega)) (hDb f)
  have p2 := poteri_stroki hN hE hF hab f1 (by omega) (hDa (f + d) le_rfl) (hDb (f + d))
  rw [cD, card_empty] at p1 p2
  have m1 := hm f
  have m2 := hm (f + d)
  push_cast at p1 p2
  -- внутренние куски
  have hh : ((Icc (3 : ℤ) (64 - j₀)).filter fun j => f + j * d ∉ F).card ≤ H₁.card := by
    refine card_le_card_of_injOn (· + j₀) (fun j hj => ?_) fun x _ y _ h => add_left_injective j₀ h
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hj)
    have h1 := mem_Icc.1 h1
    refine mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), ?_⟩)
    rwa [show c + (j + j₀) * d = f + j * d by rw [hf]; ring]
  have q1 := kuski_h (a := a) (b := b) (μ := 0) (ℓ := 18 + 4 * I.card - 2 * H₁.card) hN (by omega) f0 f1 f2 hh le_rfl
    (by omega) (by omega)
  -- хвосты, класс a, всего мест
  have q2 := hvosty_vne_klassa (r := j₀ * d) hN hE hF hab hz (by omega) (by omega) hlH (by omega) (by omega)
    (dvd_mul_left d j₀) kE kF
  rw [← hf] at q2
  have q3 := (mest_ne_menshe hN hE hF f0 L.razA L.razB L.razS L.razD).1
  have q4 := mesta_na_chasti V a b f d
  have q5 := klass_na_doske V (c := f) (by omega : 1 ≤ d) hab.le (k := k) (by omega)
  have hnep : d ≤ 5 → ZapasNeotr E F U V d := fun h5 => zapas_iz_pustyh L (by omega) (by omega)
    (by rw [(hp h5).1]; push_cast; omega) (by rw [(hp h5).2]; push_cast; omega)
  exact chisla_shaga (k := k) (d := d) (i := I.card) (h₀ := H₀.card) (h₁ := H₁.card)
    (n := (mestaRaz V a b f).card) (v := (vnutr V a b f d).card)
    (w := ((mestaRaz V a b f \ vnutr V a b f d).filter fun x => (x - a) % d ≠ 0).card) (K := (mestaKlassa V a b f d).card)
    (P := potStr E U V a b f) (by exact_mod_cast hk) hd (by omega) (by omega) (by exact_mod_cast htr) (by omega) (by exact_mod_cast cH) (by omega) (by exact_mod_cast q4) (by linarith) q2
    (by omega) (fun h2 => by
      subst h2
      have := klass_polovina (a := a) (b := b) L hE hF f0 (hnep (by norm_num))
      omega) (fun h5 => klass_cherez_poteri L f0 (by omega) (hnep h5)) q5

/-! ## Отражения и обмен осей -/

/-- Отражение столбцов: набор линий нарушителя переходит в такой же. -/
private lemma linii_otr {k : ℕ} {E F U V : Finset ℤ} (h : Linii k E F U V) : Linii k (otr E) F V U where
  nakryto := otr_nakryto h.nakryto
  doskaA := fun x hx => by have := h.doskaA _ (otr_mem.1 hx); omega
  doskaB := h.doskaB
  razA := by rw [otr_card]; exact h.razA
  razB := h.razB
  razS := h.razD
  razD := h.razS
  chetS := h.chetD
  chetD := h.chetS

/-- Обмен осей. -/
private lemma linii_obmen {k : ℕ} {E F U V : Finset ℤ} (h : Linii k E F U V) : Linii k F E U (otr V) := linii_perestanovka h

/-- Пустых классов после отражения тоже нет. -/
private lemma pustyh_otr {A : Finset ℤ} {m : ℤ} (hm : 1 ≤ m) (h : pustyhKlassov A m = 0) : pustyhKlassov (otr A) m = 0 := by
  unfold pustyhKlassov at h ⊢
  rw [card_eq_zero, filter_eq_empty_iff] at h ⊢
  intro r hr he
  have h1 := (otr_klass_nonempty A hr).2 (ne_empty_iff_nonempty.1 (h (otr_ost_mem r hm)))
  rw [he] at h1
  exact not_nonempty_empty h1

/-- Общий вид для одного угла: `S`, `T`, `Q` отступы линий набора от его левого нижнего угла (a, c). -/
private theorem shag_odin {k : ℕ} {E F U V S T P Q : Finset ℤ} {a c d l L Λ : ℤ} (hk : 587 ≤ k) (hL : Linii k E F U V)
    (hp : 2 ≤ d → d ≤ 5 → pustyhKlassov E d = 0 ∧ pustyhKlassov F d = 0) (mS : ∀ x, x ∈ S ↔ a + x ∈ E)
    (mT : ∀ y, y ∈ T ↔ c + y ∈ F) (mQ : ∀ v ∈ Q, c - a + v ∈ V) (S0 : 0 ∈ S) (T0 : 0 ∈ T) (hS : ∀ x ∈ S, 0 ≤ x)
    (hT : ∀ y ∈ T, 0 ≤ y) (R : Reshetka S T P Q l d L Λ) (hΛ : Λ ≤ 8) (hJ : 64 ≤ yadro S T P l d L)
    (hW : ∃ x ∈ S, l ≤ x) (hH : ∃ y ∈ T, l ≤ y) : d = 1 := by
  by_contra hd1
  have hd0 := R.shag
  have hd : 2 ≤ d := by omega
  have kraj : ∀ {A X : Finset ℤ} {e : ℤ}, (∀ x, x ∈ X ↔ e + x ∈ A) → 0 ∈ X → (∀ x ∈ X, 0 ≤ x) → (∃ x ∈ X, l ≤ x) →
      ∃ b, Kraya A e b ∧ l ≤ b - e := fun {A X e} mX X0 hX ⟨x, hx, hl⟩ => by
    have h0 : e ∈ A := by simpa using (mX 0).1 X0
    refine ⟨A.max' ⟨_, h0⟩, ⟨h0, max'_mem _ _, fun z hz => ⟨?_, le_max' _ _ hz⟩⟩, ?_⟩
    · have := hX (z - e) ((mX _).2 (by rwa [add_sub_cancel])); omega
    · have := le_max' A _ ((mX x).1 hx); omega
  obtain ⟨b, hE, hlW⟩ := kraj mS S0 hS hW
  obtain ⟨t, hF, hlH⟩ := kraj mT T0 hT hH
  have dS : 0 ≤ dyry S d L := Int.natCast_nonneg _
  have dT : 0 ≤ dyry T d L := Int.natCast_nonneg _
  have s1 : 0 ≤ summ P 0 l := Int.natCast_nonneg _
  have s2 : 0 ≤ summ P l l := Int.natCast_nonneg _
  have hl : 64 * d < l := by
    have : yadro S T P l d L < L := by unfold yadro; omega
    rw [R.delit]; exact mul_lt_mul_of_pos_right (by omega) hd0
  have kr : ∀ {A X : Finset ℤ} {e : ℤ}, (∀ x, x ∈ X ↔ e + x ∈ A) → (∀ x ∈ X, 0 ≤ x) → (∀ x ∈ X, 0 ≤ x → x < l → d ∣ x) →
      ∀ x ∈ A, x < e + l → d ∣ x - e := fun {A X e} mX hX kX x hx h => by
    have h1 : x - e ∈ X := (mX _).2 (by rwa [add_sub_cancel])
    exact kX _ h1 (hX _ h1) (by omega)
  have kE := kr mS hS R.kratnoS
  have kF := kr mT hT R.kratnoT
  have hV : ∀ j : ℤ, |j| ≤ 64 → c - a + j * d ∈ V := fun j hj => mQ _ (R.raznosti j (by omega))
  -- дыр на первых 65 местах не больше 8, значит, у одной из осей не больше 4
  have dy : ∀ {A X : Finset ℤ} {e : ℤ}, (∀ x, x ∈ X ↔ e + x ∈ A) →
      (((Icc (0 : ℤ) 64).filter fun j => e + j * d ∉ A).card : ℤ) ≤ dyry X d (yadro S T P l d L + 1) := fun {A X e} mX =>
    Int.ofNat_le.2 (card_le_card fun j hj => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      have := mem_Icc.1 h1
      exact mem_filter.2 ⟨mem_Ico.2 (by omega), by rwa [mX]⟩)
  have h1 := dy mS
  have h2 := dy mT
  have h3 := R.schet
  have h4 : 0 ≤ summ P 0 (yadro S T P l d L * d + 1) := Int.natCast_nonneg _
  by_cases h5 : ((Icc (0 : ℤ) 64).filter fun j => c + j * d ∉ F).card ≤ 4
  · exact shag_dva_linii hk hL hE hF (hp hd) hd hl hlW hlH kE kF hV h5
  · refine shag_dva_linii hk (linii_obmen hL) hF hE (fun h => (hp hd h).symm) hd hl hlH hlW kF kE (fun j hj => ?_) (by omega)
    have := hV (-j) (by rwa [abs_neg])
    rw [otr_mem]
    rwa [show -(a - c + j * d) = c - a + -j * d by ring]

/-! ## Теорема 2 для доски -/

/-- **Теорема 2: шаг d ≥ 2 невозможен.** У нарушителя при k ≥ 587 в любом из четырёх углов решётка из теоремы 1, у
которой J ≥ 64, имеет шаг d = 1. Обозначения как в `ugol_reshetka`; l не больше расстояний до противоположных крайних линий.
English: for n = 4k+1 ≥ 2349, if 2k+1 queens dominate the board without the parity condition, the lattice of empty lines
at a corner given by `ugol_reshetka` cannot have difference d ≥ 2. -/
theorem shag_raven_odnomu (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (σ τ a c : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (ha : a ∈ svobStolbtsy k C) (ha' : ∀ x ∈ svobStolbtsy k C, 0 ≤ σ * (x - a))
    (hc : c ∈ svobStroki k C) (hc' : ∀ y ∈ svobStroki k C, 0 ≤ τ * (y - c)) {l d L : ℤ}
    (hW : ∃ x ∈ svobStolbtsy k C, l ≤ σ * (x - a)) (hH : ∃ y ∈ svobStroki k C, l ≤ τ * (y - c))
    (R : Reshetka (otstupy σ a (svobStolbtsy k C)) (otstupy τ c (svobStroki k C)) (poperyok k C σ τ a c)
      (izUgla k C σ τ a c) l d L 8)
    (hJ : 64 ≤ yadro (otstupy σ a (svobStolbtsy k C)) (otstupy τ c (svobStroki k C)) (poperyok k C σ τ a c) l d L) :
    d = 1 := by
  have hL := svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2
  have hp : 2 ≤ d → d ≤ 5 → pustyhKlassov (svobStolbtsy k C) d = 0 ∧ pustyhKlassov (svobStroki k C) d = 0 :=
    lemma_net_pustyh svedenie2 k C d hk hC
  set E := svobStolbtsy k C
  set F := svobStroki k C
  set U := zanSummy k C with hU
  set V := zanRaznosti C with hV
  have nol : ∀ {ρ e : ℤ} {A : Finset ℤ}, e ∈ A → (0 : ℤ) ∈ otstupy ρ e A := fun {ρ e A} h => mem_image.2 ⟨e, h, by simp⟩
  have neo : ∀ {ρ e : ℤ} {A : Finset ℤ}, (∀ x ∈ A, 0 ≤ ρ * (x - e)) → ∀ x ∈ otstupy ρ e A, 0 ≤ x := fun h x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx; exact h y hy
  have dal : ∀ {ρ e : ℤ} {A : Finset ℤ}, (∃ x ∈ A, l ≤ ρ * (x - e)) → ∃ x ∈ otstupy ρ e A, l ≤ x := fun ⟨x, hx, h⟩ =>
    ⟨_, mem_image_of_mem _ hx, h⟩
  have pl : ∀ (e : ℤ) (A : Finset ℤ) (x : ℤ), x ∈ otstupy 1 e A ↔ e + x ∈ A := fun e A x => by
    simp only [otstupy, mem_image, one_mul]
    exact ⟨fun ⟨y, hy, h⟩ => by rwa [← h, add_sub_cancel], fun h => ⟨_, h, by ring⟩⟩
  have mi : ∀ (e : ℤ) (A : Finset ℤ) (x : ℤ), x ∈ otstupy (-1) e A ↔ -e + x ∈ otr A := fun e A x => by
    simp only [otstupy, mem_image, otr_mem]
    exact ⟨fun ⟨y, hy, h⟩ => by rwa [← h, show -(-e + -1 * (y - e)) = y by ring], fun h => ⟨_, h, by ring⟩⟩
  have hp1 : 2 ≤ d → d ≤ 5 → pustyhKlassov (otr E) d = 0 := fun h1 h2 => pustyh_otr (by omega) (hp h1 h2).1
  have hp2 : 2 ≤ d → d ≤ 5 → pustyhKlassov (otr F) d = 0 := fun h1 h2 => pustyh_otr (by omega) (hp h1 h2).2
  -- отражение строк это обмен осей, отражение столбцов и снова обмен осей
  have hLy : Linii k E (otr F) (otr V) (otr U) := linii_obmen (linii_otr (linii_obmen hL))
  have iz : ∀ v ∈ izUgla k C σ τ a c, ∃ q ∈ C, v = τ * (q.2 - 2 * k - c) - σ * (q.1 - 2 * k - a) := fun v hv => by
    obtain ⟨q, hq, h⟩ := mem_image.1 hv; exact ⟨q, hq, h.symm⟩
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · refine shag_odin hk hL hp (pl a E) (pl c F) (fun v hv => ?_) (nol ha) (nol hc) (neo ha') (neo hc') R le_rfl hJ (dal hW) (dal hH)
    obtain ⟨q, hq, rfl⟩ := iz v hv
    exact mem_image.2 ⟨q, hq, by ring⟩
  · refine shag_odin hk hLy (fun h1 h2 => ⟨(hp h1 h2).1, hp2 h1 h2⟩) (pl a E) (mi c F) (fun v hv => ?_) (nol ha) (nol hc)
      (neo ha') (neo hc') R le_rfl hJ (dal hW) (dal hH)
    obtain ⟨q, hq, rfl⟩ := iz v hv
    exact otr_mem.2 (mem_image.2 ⟨q, hq, by ring⟩)
  · refine shag_odin hk (linii_otr hL) (fun h1 h2 => ⟨hp1 h1 h2, (hp h1 h2).2⟩) (mi a E) (pl c F) (fun v hv => ?_) (nol ha)
      (nol hc) (neo ha') (neo hc') R le_rfl hJ (dal hW) (dal hH)
    obtain ⟨q, hq, rfl⟩ := iz v hv
    exact mem_image.2 ⟨q, hq, by ring⟩
  · refine shag_odin hk (linii_otr hLy) (fun h1 h2 => ⟨hp1 h1 h2, hp2 h1 h2⟩) (mi a E) (mi c F) (fun v hv => ?_) (nol ha)
      (nol hc) (neo ha') (neo hc') R le_rfl hJ (dal hW) (dal hH)
    obtain ⟨q, hq, rfl⟩ := iz v hv
    exact otr_mem.2 (mem_image.2 ⟨q, hq, by ring⟩)

/-- **Теоремы 1 и 2 вместе: угол сплошной.** Нарушитель, k ≥ 587, любой из четырёх углов, m не больше расстояний до
противоположных крайних свободных линий. Если на отступах 0..m больше N свободных столбцов и больше N свободных строк, p
занятых диагоналей поперёк угла на [0, 2m), N ≥ 24 + 9p и N ≥ 73 + 2p, то у угла есть кусок [0, l), l ≤ m, где линии идут
подряд (d = 1) с пунктами 1-4 теоремы 1; выходящие из угла диагонали с отступами |j| ≤ N-9-2p заняты все. -/
theorem ugol_sploshnoj (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (σ τ a c m : ℤ) (N : ℕ)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (ha : a ∈ svobStolbtsy k C) (ha' : ∀ x ∈ svobStolbtsy k C, 0 ≤ σ * (x - a))
    (hc : c ∈ svobStroki k C) (hc' : ∀ y ∈ svobStroki k C, 0 ≤ τ * (y - c))
    (hW : ∃ x ∈ svobStolbtsy k C, m ≤ σ * (x - a)) (hH : ∃ y ∈ svobStroki k C, m ≤ τ * (y - c))
    (cS : N + 1 ≤ ((svobStolbtsy k C).filter fun x => σ * (x - a) ≤ m).card)
    (cT : N + 1 ≤ ((svobStroki k C).filter fun y => τ * (y - c) ≤ m).card)
    (hp : 24 + 9 * summ (poperyok k C σ τ a c) 0 (2 * m) ≤ N) (hp' : 73 + 2 * summ (poperyok k C σ τ a c) 0 (2 * m) ≤ N) :
    ∃ l, 0 < l ∧ l ≤ m ∧ N ≤ (chast (otstupy σ a (svobStolbtsy k C)) l).card ∧
      N ≤ (chast (otstupy τ c (svobStroki k C)) l).card ∧
      Reshetka (otstupy σ a (svobStolbtsy k C)) (otstupy τ c (svobStroki k C)) (poperyok k C σ τ a c)
        (izUgla k C σ τ a c) l 1 l 8 ∧
      ∀ j, |j| ≤ N - 9 - 2 * summ (poperyok k C σ τ a c) 0 (2 * m) → j ∈ izUgla k C σ τ a c := by
  obtain ⟨l, d, L, l0, lm, n1, n2, R, hJ⟩ := ugol_reshetka k C hC.1 hC.2.1 σ τ a c m N hσ hτ ha ha' hc hc' hW hH cS cT hp
  have h1 : summ (poperyok k C σ τ a c) l l ≤ summ (poperyok k C σ τ a c) 0 (2 * m) :=
    Int.ofNat_le.2 (card_le_card fun u hu => by have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, by omega⟩)
  obtain ⟨x, hx, hxm⟩ := hW
  obtain ⟨y, hy, hym⟩ := hH
  obtain rfl := shag_raven_odnomu k C hk hC σ τ a c hσ hτ ha ha' hc hc' ⟨x, hx, by omega⟩ ⟨y, hy, by omega⟩ R (by omega)
  obtain rfl : l = L := by have := R.delit; omega
  exact ⟨l, l0, lm, n1, n2, R, fun j hj => by simpa using R.raznosti j (by omega)⟩

end Granica.Porog
