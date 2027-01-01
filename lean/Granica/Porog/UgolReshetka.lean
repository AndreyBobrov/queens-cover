import Granica.Porog.Sborka
import Granica.Porog.Svedenie2
import Granica.Porog.Otrazhenie9
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Угол это решётка (`dokazatelstva/ugol-poteri.md`, теорема 1)

Если через угол проходит мало занятых диагоналей, свободные линии у этого угла стоят с одним шагом d, почти без дыр.
Годится для любого накрытия 2k+1 ферзями при n = 4k+1, условие чётности здесь не участвует.

Читать с конца: `ugol_reshetka_lev_niz` (доска, левый нижний угол, без вспомогательных обозначений), `ugol_reshetka` (любой
из четырёх углов), `ugol_linii` (набор линий), `Ugol.reshetka` (сама теорема 1: только множества целых чисел, без доски).

Ход доказательства как в тексте:
* `skolko_raznostej`, `skolko_ostatkov`: занятых разностей у угла мало, их остатков по модулю l ещё меньше;
* `malo_raznostej`: поэтому у столбцов много почти периодов, а значит, |B-B| < 3|B|/2;
* `raznosti_podgruppa`, `shag_reshetki`: тогда B-B подгруппа, то есть решётка с шагом d (Фрейман, 3/2);
* `Ugol.S_kratno`, `Ugol.vse_ostatki`, `est_para`, `Ugol.punkt4`: столбцы в той же решётке, дыры, занятые разности, счёт потерь;
* `poteri_ugla_le`: λ не больше удвоенного запаса (уравнение (1) текста); `vybor_l`: выбор l.

От текста отличается выбор l: берём больший из (N+1)-х элементов двух множеств, разбор случаев не нужен. Формулировка до
доказательства проверена перебором малых множеств.
-/

namespace Granica.Porog

open Finset
open scoped Pointwise

section Gruppa

variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]

omit [AddCommGroup Γ] in
/-- Две части множества `R` пересекаются не меньше чем по |X| + |Y| - |R| элементам. -/
private lemma obschie {R X Y : Finset Γ} (hX : X ⊆ R) (hY : Y ⊆ R) : X.card + Y.card ≤ R.card + (X ∩ Y).card := by
  have h1 := card_union_add_card_inter X Y
  have h2 := card_le_card (union_subset hX hY)
  omega

/-- Мало разностей, меньше 3/2 от |B|: тогда разности замкнуты относительно вычитания (Фрейман). -/
theorem raznosti_podgruppa (B : Finset Γ) (h : 2 * (B - B).card < 3 * B.card) :
    ∀ g ∈ B - B, ∀ g' ∈ B - B, g - g' ∈ B - B := by
  -- для каждой разности g больше половины `B` остаётся в `B` после сдвига на g
  have key : ∀ g ∈ B - B, B.card < 2 * (B.filter fun b => b - g ∈ B).card := by
    intro g hg
    obtain ⟨y, hy, y', hy', rfl⟩ := mem_sub.1 hg
    have s1 : B.image (y - ·) ⊆ B - B := fun z hz => by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hz; exact sub_mem_sub hy hb
    have s2 : B.image (y' - ·) ⊆ B - B := fun z hz => by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hz; exact sub_mem_sub hy' hb
    have h1 := obschie s1 s2
    rw [card_image_of_injective _ sub_right_injective, card_image_of_injective _ sub_right_injective] at h1
    have h2 : (B.image (y - ·) ∩ B.image (y' - ·)).card ≤ (B.filter fun b => b - (y - y') ∈ B).card := by
      refine card_le_card_of_injOn (y - ·) (fun z hz => ?_) fun u _ v _ e => sub_right_injective e
      obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hz1
      obtain ⟨b', hb', e⟩ := mem_image.1 hz2
      refine mem_filter.2 ⟨by simpa using hb, ?_⟩
      have : y - (y - b) - (y - y') = b' := by
        have : b' = y' - (y - b) := by rw [← e]; abel
        rw [this]; abel
      rw [this]; exact hb'
    omega
  intro g hg g' hg'
  have h1 := obschie (filter_subset (fun b => b - g ∈ B) B) (filter_subset (fun b => b - g' ∈ B) B)
  have h2 := key g hg
  have h3 := key g' hg'
  obtain ⟨z, hz⟩ : ((B.filter fun b => b - g ∈ B) ∩ (B.filter fun b => b - g' ∈ B)).Nonempty := card_pos.1 (by omega)
  obtain ⟨z1, z2⟩ := mem_inter.1 hz
  have : g - g' = (z - g') - (z - g) := by abel
  rw [this]
  exact sub_mem_sub (mem_filter.1 z2).2 (mem_filter.1 z1).2

/-- Почти периоды. Если для каждого y из `B` все разности y-x, x из `A`, кроме не больше чем q, лежат в `R`, то у `A`
много почти периодов из `B - B`, а их не может быть много. -/
theorem malo_raznostej {A B R : Finset Γ} {q : ℤ} (hB : B.Nonempty)
    (hq : ∀ y ∈ B, ((A.filter fun x => y - x ∉ R).card : ℤ) ≤ q) :
    (A.card : ℤ) + (((B - B).card : ℤ) - 1) * (2 * (A.card - q) - R.card) ≤ (A.card : ℤ) * A.card := by
  set c : Γ → ℤ := fun g => ((A.filter fun x => x - g ∈ A).card : ℤ) with hc
  have h0 : (0 : Γ) ∈ B - B := by
    obtain ⟨b, hb⟩ := hB; rw [← sub_self b]; exact sub_mem_sub hb hb
  have c0 : c 0 = A.card := by
    simp only [hc, sub_zero]; rw [filter_true_of_mem fun x hx => hx]
  have c1 : ∀ g ∈ B - B, 2 * ((A.card : ℤ) - q) - R.card ≤ c g := by
    intro g hg
    obtain ⟨y, hy, y', hy', rfl⟩ := mem_sub.1 hg
    have raz : ∀ y ∈ B, ((A.filter fun x => y - x ∈ R).image (y - ·)) ⊆ R ∧
        (A.card : ℤ) - q ≤ ((A.filter fun x => y - x ∈ R).image (y - ·)).card := fun y hy => by
      refine ⟨fun z hz => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz; exact (mem_filter.1 hx).2
      · rw [card_image_of_injective _ sub_right_injective]
        have := card_filter_add_card_filter_not (s := A) fun x => y - x ∈ R
        have := hq y hy
        omega
    have h1 := obschie (raz y hy).1 (raz y' hy').1
    have h2 : (((A.filter fun x => y - x ∈ R).image (y - ·)) ∩ ((A.filter fun x => y' - x ∈ R).image (y' - ·))).card
        ≤ (A.filter fun x => x - (y - y') ∈ A).card := by
      refine card_le_card_of_injOn (y - ·) (fun z hz => ?_) fun u _ v _ e => sub_right_injective e
      obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hz1
      obtain ⟨b', hb', e⟩ := mem_image.1 hz2
      refine mem_filter.2 ⟨by simpa using (mem_filter.1 hb).1, ?_⟩
      have : y - (y - b) - (y - y') = b' := by
        have : b' = y' - (y - b) := by rw [← e]; abel
        rw [this]; abel
      rw [this]; exact (mem_filter.1 hb').1
    have h3 := (raz y hy).2
    have h4 := (raz y' hy').2
    simp only [hc]
    omega
  have c2 : ∑ g ∈ B - B, c g ≤ (A.card : ℤ) * A.card := by
    have e : ∑ g ∈ B - B, c g = ∑ x ∈ A, (((B - B).filter fun g => x - g ∈ A).card : ℤ) := by
      simp only [hc, card_filter, Nat.cast_sum]
      exact sum_comm
    rw [e, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ => ?_
    exact_mod_cast card_le_card_of_injOn (x - ·) (fun g hg => (mem_filter.1 hg).2) fun u _ v _ e => sub_right_injective e
  rw [← add_sum_erase _ _ h0, c0] at c2
  have c3 := sum_le_sum fun g (hg : g ∈ (B - B).erase 0) => c1 g (mem_of_mem_erase hg)
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem h0, Nat.cast_sub (card_pos.2 ⟨_, h0⟩)] at c3
  push_cast at c3
  linarith

end Gruppa

/-! ## От остатков к шагу решётки -/

/-- Если разности `B - A` почти все лежат в `Q`, а остатков по модулю `l` у чисел из `Q` мало, то `B` лежит в решётке
с шагом `d`, делящим `l`, и мест в ней на [0,l) меньше 3/2 от |A|. -/
theorem shag_reshetki {A B Q : Finset ℤ} {n : ℕ} {q M ν : ℤ} (hn : 0 < n) (hA : ∀ x ∈ A, 0 ≤ x ∧ x < n)
    (h0 : (0 : ℤ) ∈ B) (hBA : A.card ≤ B.card) (hB : ∀ x ∈ B, 0 ≤ x ∧ x < n)
    (hq : ∀ y ∈ B, ((A.filter fun x => y - x ∉ Q).card : ℤ) ≤ q)
    (hM : ((Q.image fun v : ℤ => (v : ZMod n)).card : ℤ) ≤ M) (hν : A.card - ν ≤ 2 * (A.card - q) - M) (h1 : 1 ≤ ν)
    (hN : 3 * ν ≤ A.card) :
    ∃ d L : ℤ, 0 < d ∧ (n : ℤ) = L * d ∧ (∀ y ∈ B, d ∣ y) ∧ 2 * L < 3 * A.card := by
  have : NeZero n := ⟨hn.ne'⟩
  set φ : ℤ → ZMod n := fun v => (v : ZMod n) with hφ
  have inj : ∀ x y : ℤ, 0 ≤ x → x < n → 0 ≤ y → y < n → φ x = φ y → x = y := fun x y a1 a2 b1 b2 e => by
    have := (ZMod.intCast_eq_intCast_iff' x y n).1 e
    rwa [Int.emod_eq_of_lt a1 a2, Int.emod_eq_of_lt b1 b2] at this
  have cA : (A.image φ).card = A.card := card_image_of_injOn fun x hx y hy e =>
    inj x y (hA x hx).1 (hA x hx).2 (hA y hy).1 (hA y hy).2 e
  have cB : (B.image φ).card = B.card := card_image_of_injOn fun x hx y hy e =>
    inj x y (hB x hx).1 (hB x hx).2 (hB y hy).1 (hB y hy).2 e
  have h2 := malo_raznostej (A := A.image φ) (B := B.image φ) (R := Q.image φ) (q := q) ⟨_, mem_image_of_mem φ h0⟩ <| by
    intro y₀ hy₀
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hy₀
    refine le_trans ?_ (hq y hy)
    have : ((A.image φ).filter fun x => φ y - x ∉ Q.image φ) ⊆ (A.filter fun x => y - x ∉ Q).image φ := fun z hz => by
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz1
      refine mem_image_of_mem φ (mem_filter.2 ⟨hx, fun h => hz2 (mem_image.2 ⟨_, h, ?_⟩)⟩)
      simp [hφ]
    exact_mod_cast (card_le_card this).trans card_image_le
  set G := B.image φ - B.image φ with hG
  rw [cA] at h2
  have h3 : 2 * (G.card : ℤ) < 3 * A.card := by
    by_contra hc
    have a1 : ((G.card : ℤ) - 1) * (A.card - ν) ≤ ((G.card : ℤ) - 1) * (2 * (A.card - q) - (Q.image φ).card) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have a2 : (3 * (A.card : ℤ) - 2) * (A.card - ν) ≤ 2 * ((G.card : ℤ) - 1) * (A.card - ν) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have a3 : 0 ≤ (A.card : ℤ) * (A.card - 3 * ν) := mul_nonneg (by omega) (by omega)
    nlinarith
  have h4 := raznosti_podgruppa (B.image φ) (by rw [← hG, cB]; omega)
  rw [← hG] at h4
  have g0 : (0 : ZMod n) ∈ G := by
    have := sub_mem_sub (mem_image_of_mem φ h0) (mem_image_of_mem φ h0)
    rwa [sub_self] at this
  let H : AddSubgroup ℤ :=
    { carrier := {z | φ z ∈ G}
      zero_mem' := by simpa [hφ] using g0
      add_mem' := fun {x y} hx hy => by
        have e : φ (x + y) = φ x - (0 - φ y) := by simp [hφ]
        change φ (x + y) ∈ G
        rw [e]; exact h4 _ hx _ (h4 _ g0 _ hy)
      neg_mem' := fun {x} hx => by
        have e : φ (-x) = 0 - φ x := by simp [hφ]
        change φ (-x) ∈ G
        rw [e]; exact h4 _ g0 _ hx }
  have hnH : (n : ℤ) ∈ H := by
    change φ n ∈ G
    have : φ n = 0 := by simp [hφ]
    rw [this]; exact g0
  obtain ⟨d₀, hd₀⟩ := (AddSubgroup.isAddCyclic H).exists_generator
  have gen : ∀ z ∈ H, (d₀ : ℤ) ∣ z := fun z hz => by
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1 (hd₀ ⟨z, hz⟩)
    have : i * (d₀ : ℤ) = z := by simpa using congrArg Subtype.val hi
    exact ⟨i, by rw [← this, mul_comm]⟩
  have hd0 : (d₀ : ℤ) ≠ 0 := fun h => by
    have := gen _ hnH; rw [h, zero_dvd_iff] at this; omega
  have hdpos : 0 < |(d₀ : ℤ)| := abs_pos.2 hd0
  obtain ⟨L, hL⟩ := (abs_dvd _ _).2 (gen _ hnH)
  have hL' : (n : ℤ) = L * |(d₀ : ℤ)| := by rw [hL, mul_comm]
  have hLpos : 0 < L := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hdpos.le
    omega
  refine ⟨|(d₀ : ℤ)|, L, hdpos, hL', fun y hy => (abs_dvd _ _).2 (gen y ?_), ?_⟩
  · have := sub_mem_sub (mem_image_of_mem φ hy) (mem_image_of_mem φ h0)
    have e : φ y - φ 0 = φ y := by simp [hφ]
    rwa [e] at this
  · have hdH : |(d₀ : ℤ)| ∈ H := by
      rcases abs_choice (d₀ : ℤ) with h | h <;> rw [h]
      · exact d₀.2
      · exact H.neg_mem d₀.2
    have : (Ico 0 L).card ≤ G.card := by
      refine card_le_card_of_injOn (fun i => φ (i * |(d₀ : ℤ)|)) (fun i _ => ?_) fun i hi j hj e => ?_
      · have := H.zsmul_mem hdH i
        rwa [smul_eq_mul] at this
      · have hi := mem_Ico.1 (mem_coe.1 hi)
        have hj := mem_Ico.1 (mem_coe.1 hj)
        have := inj _ _ (mul_nonneg hi.1 hdpos.le) (by rw [hL']; exact mul_lt_mul_of_pos_right hi.2 hdpos)
          (mul_nonneg hj.1 hdpos.le) (by rw [hL']; exact mul_lt_mul_of_pos_right hj.2 hdpos) e
        exact mul_right_cancel₀ hdpos.ne' this
    rw [Int.card_Ico] at this
    omega

/-! ## Угол в отступах -/

/-- A ∩ [0, l). -/
def chast (A : Finset ℤ) (l : ℤ) : Finset ℤ := A.filter fun x => 0 ≤ x ∧ x < l

/-- Сколько занятых сумм на [z, z+r). -/
def summ (P : Finset ℤ) (z r : ℤ) : ℤ := ((P.filter fun u => z ≤ u ∧ u < z + r).card : ℤ)

/-- Дыры решётки с шагом `d`: сколько среди 0, d, 2d, ..., (n-1)d чисел не из `A`. -/
def dyry (A : Finset ℤ) (d n : ℤ) : ℤ := (((Ico 0 n).filter fun j => j * d ∉ A).card : ℤ)

/-- Потеря крайней строки на столбце с отступом `x`. -/
def potS (S P Q : Finset ℤ) (x : ℤ) : ℤ := ind P x + ind Q (-x) - ind S x

/-- Потеря крайнего столбца на строке с отступом `y`. -/
def potT (T P Q : Finset ℤ) (y : ℤ) : ℤ := ind P y + ind Q y - ind T y

/-- λ: потери крайней строки на [0, l] и крайнего столбца на [0, l), угол дважды, и ещё 1, если разность 0 не занята. -/
def poteriUgla (S T P Q : Finset ℤ) (l : ℤ) : ℤ :=
  ∑ x ∈ Icc 0 l, potS S P Q x + ∑ y ∈ Ico 0 l, potT T P Q y + (1 - ind Q 0)

/-- Угол: `S`, `T` отступы свободных столбцов и строк, `P`, `Q` отступы занятых сумм и разностей. Клетки свободных
столбцов из [0, l] и свободных строк из [0, l) накрыты. -/
structure Ugol (S T P Q : Finset ℤ) (l : ℤ) : Prop where
  pol : 0 < l
  nolS : 0 ∈ S
  nolT : 0 ∈ T
  konS : l ∈ S
  nakr : ∀ x ∈ S, 0 ≤ x → x ≤ l → ∀ y ∈ T, 0 ≤ y → y < l → x + y ∈ P ∨ y - x ∈ Q

private lemma ind_da {A : Finset ℤ} {x : ℤ} (h : x ∈ A) : ind A x = 1 := ite_eq_left h
private lemma ind_net {A : Finset ℤ} {x : ℤ} (h : x ∉ A) : ind A x = 0 := ite_eq_right h
private lemma ind_ge (A : Finset ℤ) (x : ℤ) : 0 ≤ ind A x := by unfold ind; split_ifs <;> norm_num
private lemma ind_le (A : Finset ℤ) (x : ℤ) : ind A x ≤ 1 := by unfold ind; split_ifs <;> norm_num
private lemma summ_ge (P : Finset ℤ) (z r : ℤ) : 0 ≤ summ P z r := Int.natCast_nonneg _

private lemma mem_chast {A : Finset ℤ} {l x : ℤ} : x ∈ chast A l ↔ x ∈ A ∧ 0 ≤ x ∧ x < l := mem_filter

/-- Сумма единиц по отрезку это число элементов на нём. -/
private lemma sum_ind (A : Finset ℤ) (u v : ℤ) :
    ∑ x ∈ Ico u v, ind A x = ((A.filter fun x => u ≤ x ∧ x < v).card : ℤ) := by
  have e : A.filter (fun x => u ≤ x ∧ x < v) = (Ico u v).filter (· ∈ A) := by
    ext x; simp only [mem_filter, mem_Ico]; tauto
  rw [e, card_filter]; push_cast; rfl

/-- Отрезок целых чисел складывается из двух. -/
private lemma sum_Ico_consecutive' (f : ℤ → ℤ) {u v w : ℤ} (h1 : u ≤ v) (h2 : v ≤ w) :
    ∑ x ∈ Ico u v, f x + ∑ x ∈ Ico v w, f x = ∑ x ∈ Ico u w, f x := by
  rw [← sum_union (disjoint_left.2 fun x a b => by have := mem_Ico.1 a; have := mem_Ico.1 b; omega)]
  congr 1
  ext x; simp only [mem_union, mem_Ico]; omega

namespace Ugol

variable {S T P Q : Finset ℤ} {l : ℤ}

lemma potS_ge (h : Ugol S T P Q l) {x : ℤ} (h0 : 0 ≤ x) (hl : x ≤ l) : 0 ≤ potS S P Q x := by
  have a1 := ind_ge P x
  have a2 := ind_ge Q (-x)
  unfold potS
  by_cases hx : x ∈ S
  · rw [ind_da hx]
    rcases h.nakr x hx h0 hl 0 h.nolT le_rfl h.pol with r | r
    · rw [add_zero] at r; rw [ind_da r]; omega
    · rw [zero_sub] at r; rw [ind_da r]; omega
  · rw [ind_net hx]; omega

lemma potT_ge (h : Ugol S T P Q l) {y : ℤ} (h0 : 0 ≤ y) (hl : y < l) : 0 ≤ potT T P Q y := by
  have a1 := ind_ge P y
  have a2 := ind_ge Q y
  unfold potT
  by_cases hy : y ∈ T
  · rw [ind_da hy]
    rcases h.nakr 0 h.nolS le_rfl h.pol.le y hy h0 hl with r | r
    · rw [zero_add] at r; rw [ind_da r]; omega
    · rw [sub_zero] at r; rw [ind_da r]; omega
  · rw [ind_net hy]; omega

/-- Потери любой части строки и столбца не больше λ. -/
lemma chast_poter (h : Ugol S T P Q l) {X Y : Finset ℤ} (hX : X ⊆ Icc 0 l) (hY : Y ⊆ Ico 0 l) :
    ∑ x ∈ X, potS S P Q x + ∑ y ∈ Y, potT T P Q y ≤ poteriUgla S T P Q l := by
  have a1 := sum_le_sum_of_subset_of_nonneg hX fun x hx _ => h.potS_ge (mem_Icc.1 hx).1 (mem_Icc.1 hx).2
  have a2 := sum_le_sum_of_subset_of_nonneg hY fun y hy _ => h.potT_ge (mem_Ico.1 hy).1 (mem_Ico.1 hy).2
  have a3 := ind_le Q 0
  unfold poteriUgla
  linarith

lemma poteri_ge (h : Ugol S T P Q l) : 0 ≤ poteriUgla S T P Q l := by
  simpa using h.chast_poter (empty_subset _) (empty_subset _)

/-- **Сколько разностей.** На [-l, l) занятых разностей не больше |A| + |B| - 2p₁ + λ. -/
lemma skolko_raznostej (h : Ugol S T P Q l) : ((Q.filter fun v => -l ≤ v ∧ v < l).card : ℤ) ≤
    (chast S l).card + (chast T l).card - 2 * summ P 0 l + poteriUgla S T P Q l := by
  have hl := h.pol
  have e1 : ∑ x ∈ Icc 0 l, potS S P Q x = ∑ x ∈ Ico 0 l, ind P x + ∑ x ∈ Ico (-l) 0, ind Q x - ∑ x ∈ Ico 0 l, ind S x
      + ind Q 0 + ind P l - 1 := by
    have q1 : ∑ x ∈ Icc 0 l, ind Q (-x) = ∑ x ∈ Ico (-l) 0, ind Q x + ind Q 0 := by
      have : Icc 0 l = insert 0 ((Ico (-l) 0).image fun x => -x) := by
        ext x; simp only [mem_Icc, mem_insert, mem_image, mem_Ico]
        constructor
        · intro hx
          rcases eq_or_ne x 0 with r | r
          · exact Or.inl r
          · exact Or.inr ⟨-x, by omega, by omega⟩
        · rintro (r | ⟨y, r, rfl⟩) <;> omega
      rw [this, sum_insert (by simp), sum_image fun _ _ _ _ e => neg_injective e]
      simp only [neg_neg, neg_zero]; ring
    have q2 : ∀ A : Finset ℤ, ∑ x ∈ Icc 0 l, ind A x = ∑ x ∈ Ico 0 l, ind A x + ind A l := fun A => by
      have : Icc 0 l = insert l (Ico 0 l) := by
        ext x; simp only [mem_Icc, mem_insert, mem_Ico]; omega
      rw [this, sum_insert (by simp)]; ring
    unfold potS
    rw [sum_sub_distrib, sum_add_distrib, q1, q2, q2, ind_da h.konS]; ring
  have e2 : ∑ y ∈ Ico 0 l, potT T P Q y = ∑ x ∈ Ico 0 l, ind P x + ∑ x ∈ Ico 0 l, ind Q x - ∑ x ∈ Ico 0 l, ind T x := by
    unfold potT; rw [sum_sub_distrib, sum_add_distrib]
  have e3 : ∑ x ∈ Ico (-l) l, ind Q x = ∑ x ∈ Ico (-l) 0, ind Q x + ∑ x ∈ Ico 0 l, ind Q x :=
    (sum_Ico_consecutive' _ (by omega) hl.le).symm
  have e4 := ind_ge P l
  rw [← sum_ind, e3]
  unfold poteriUgla chast summ
  rw [e1, e2, zero_add, ← sum_ind, ← sum_ind, ← sum_ind]
  linarith

/-- **Сколько остатков.** Если y и y+l не суммы, то y и y-l обе занятые разности с одним остатком. -/
lemma skolko_ostatkov {n : ℕ} (h : Ugol S T P Q n) :
    (((Q.filter fun v => -(n : ℤ) ≤ v ∧ v < n).image fun v : ℤ => (v : ZMod n)).card : ℤ) ≤
      (chast S n).card + summ P n n - summ P 0 n + poteriUgla S T P Q n := by
  have hl := h.pol
  have h1 := h.skolko_raznostej
  set Q' := Q.filter fun v => -(n : ℤ) ≤ v ∧ v < n with hQ'
  set B₁ := (chast T n).filter fun y => y ∉ P ∧ y + n ∉ P with hB₁
  have b0 : ∀ y ∈ B₁, 0 ≤ y ∧ y < n ∧ y ∈ Q ∧ y - n ∈ Q := fun y hy => by
    obtain ⟨y1, y2, y3⟩ := mem_filter.1 hy
    obtain ⟨t1, t2, t3⟩ := mem_chast.1 y1
    refine ⟨t2, t3, ?_, ?_⟩
    · have := h.nakr 0 h.nolS le_rfl hl.le y t1 t2 t3
      rw [zero_add, sub_zero] at this; exact this.resolve_left y2
    · have := h.nakr n h.konS hl.le le_rfl y t1 t2 t3
      rw [add_comm] at this; exact this.resolve_left y3
  have b1 : ((chast T n).card : ℤ) ≤ B₁.card + summ P 0 n + summ P n n := by
    have hs : chast T n ⊆ (B₁ ∪ P.filter fun u => 0 ≤ u ∧ u < 0 + (n : ℤ)) ∪
        (P.filter fun u => (n : ℤ) ≤ u ∧ u < n + n).image fun u : ℤ => u - (n : ℤ) := fun y hy => by
      obtain ⟨t1, t2, t3⟩ := mem_chast.1 hy
      by_cases c1 : y ∈ P
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨c1, by omega⟩))
      by_cases c2 : y + n ∈ P
      · exact mem_union_right _ (mem_image.2 ⟨_, mem_filter.2 ⟨c2, by omega⟩, by omega⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hy, c1, c2⟩))
    have q1 := (card_le_card hs).trans (card_union_le _ _)
    have q2 := card_union_le B₁ (P.filter fun u => 0 ≤ u ∧ u < 0 + (n : ℤ))
    have q3 : ((P.filter fun u => (n : ℤ) ≤ u ∧ u < n + n).image fun u : ℤ => u - (n : ℤ)).card ≤ _ := card_image_le
    unfold summ
    omega
  have b2 : (Q'.image fun v : ℤ => (v : ZMod n)) ⊆ (Q' \ B₁.image fun y : ℤ => y - (n : ℤ)).image fun v : ℤ => (v : ZMod n) :=
    fun z hz => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
      by_cases c : v ∈ B₁.image fun y : ℤ => y - (n : ℤ)
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 c
        obtain ⟨y1, y2, y3, _⟩ := b0 y hy
        refine mem_image.2 ⟨y, mem_sdiff.2 ⟨mem_filter.2 ⟨y3, by omega⟩, fun r => ?_⟩, by simp⟩
        obtain ⟨w, hw, e⟩ := mem_image.1 r
        have := b0 w hw
        omega
      · exact mem_image.2 ⟨v, mem_sdiff.2 ⟨hv, c⟩, rfl⟩
  have b3 : (B₁.image fun y => y - (n : ℤ)) ⊆ Q' := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨y1, y2, _, y4⟩ := b0 y hy
    exact mem_filter.2 ⟨y4, by omega⟩
  have b4 := (card_le_card b2).trans card_image_le
  rw [card_sdiff_of_subset b3, card_image_of_injective _ sub_left_injective] at b4
  have b5 := card_le_card b3
  rw [card_image_of_injective _ sub_left_injective] at b5
  omega

/-- **`S` лежит в решётке**, если в ней лежит `T`, и линий в `T` достаточно. -/
lemma S_kratno (h : Ugol S T P Q l) {d q : ℤ} (hB : ∀ y ∈ T, 0 ≤ y → y < l → d ∣ y)
    (hq : ∀ z, 0 ≤ z → z ≤ l → summ P z l ≤ q) (hb : q + poteriUgla S T P Q l + 1 < (chast T l).card) :
    ∀ x ∈ S, 0 ≤ x → x < l → d ∣ x := by
  by_contra hc
  push Not at hc
  obtain ⟨x₁, c1, c2, c3, c4⟩ := hc
  obtain ⟨x, hx, hmin⟩ := exists_min_image ((chast S l).filter fun x => ¬ d ∣ x) id
    ⟨x₁, mem_filter.2 ⟨mem_chast.2 ⟨c1, c2, c3⟩, c4⟩⟩
  obtain ⟨hx1, hxd⟩ := mem_filter.1 hx
  obtain ⟨hxS, hx0, hxl⟩ := mem_chast.1 hx1
  have hxpos : 0 < x := lt_of_le_of_ne hx0 fun e => hxd (e ▸ dvd_zero d)
  set B := chast T l with hBdef
  set Bp := (B.filter fun y => 0 < y).filter fun y => x + y ∈ P
  set Bv := B.filter fun y => x < y ∧ x + y ∉ P
  set Bn := B.filter fun y => (0 < y ∧ y < x) ∧ x + y ∉ P
  have hs : B ⊆ insert 0 (Bp ∪ (Bv ∪ Bn)) := fun y hy => by
    obtain ⟨y1, y2, y3⟩ := mem_chast.1 hy
    rcases eq_or_lt_of_le y2 with r | r
    · exact mem_insert.2 (Or.inl r.symm)
    refine mem_insert_of_mem ?_
    by_cases c : x + y ∈ P
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨hy, r⟩, c⟩)
    · refine mem_union_right _ ?_
      rcases lt_trichotomy x y with e | e | e
      · exact mem_union_left _ (mem_filter.2 ⟨hy, e, c⟩)
      · exact absurd (e ▸ hB y y1 y2 y3) hxd
      · exact mem_union_right _ (mem_filter.2 ⟨hy, ⟨r, e⟩, c⟩)
  have k1 := (card_le_card hs).trans (card_insert_le _ _)
  have k2 := card_union_le Bp (Bv ∪ Bn)
  have k3 := card_union_le Bv Bn
  have kp : (Bp.card : ℤ) ≤ q := by
    refine le_trans ?_ (hq x hx0 hxl.le)
    unfold summ
    exact_mod_cast card_le_card_of_injOn (x + ·) (fun y hy => by
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      have := (mem_chast.1 (mem_filter.1 y1).1).2
      exact mem_filter.2 ⟨y2, by dsimp only; omega⟩) fun u _ v _ e => add_right_injective x e
  have raz : ∀ y ∈ B, x + y ∉ P → y - x ∈ Q := fun y hy hp => by
    obtain ⟨y1, y2, y3⟩ := mem_chast.1 hy
    exact (h.nakr x hxS hx0 hxl.le y y1 y2 y3).resolve_left hp
  have kk := h.chast_poter (X := Bn.image fun y => x - y) (Y := Bv.image fun y => y - x)
    (fun z hz => by obtain ⟨y, hy, rfl⟩ := mem_image.1 hz; have := (mem_filter.1 hy).2.1; rw [mem_Icc]; omega)
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      have := (mem_filter.1 hy).2.1
      have := mem_chast.1 (mem_filter.1 hy).1
      rw [mem_Ico]; omega)
  rw [sum_image fun _ _ _ _ e => sub_right_injective e, sum_image fun _ _ _ _ e => sub_left_injective e] at kk
  dsimp only at kk
  have kn : (Bn.card : ℤ) ≤ ∑ y ∈ Bn, potS S P Q (x - y) := by
    rw [card_eq_sum_ones]; push_cast
    refine sum_le_sum fun y hy => ?_
    obtain ⟨y1, y2, y3⟩ := mem_filter.1 hy
    have hy' := mem_chast.1 y1
    have n1 : x - y ∉ S := fun r => by
      have := hmin (x - y) (mem_filter.2 ⟨mem_chast.2 ⟨r, by omega, by omega⟩, fun e =>
        hxd (by have := dvd_add e (hB y hy'.1 hy'.2.1 hy'.2.2); rwa [sub_add_cancel] at this)⟩)
      simp only [id] at this; omega
    have n2 := ind_ge P (x - y)
    unfold potS
    rw [ind_net n1, neg_sub, ind_da (raz y y1 y3)]; omega
  have kv : (Bv.card : ℤ) ≤ ∑ y ∈ Bv, potT T P Q (y - x) := by
    rw [card_eq_sum_ones]; push_cast
    refine sum_le_sum fun y hy => ?_
    obtain ⟨y1, y2, y3⟩ := mem_filter.1 hy
    have hy' := mem_chast.1 y1
    have n1 : y - x ∉ T := fun r => by
      have := dvd_sub (hB y hy'.1 hy'.2.1 hy'.2.2) (hB _ r (by omega) (by omega))
      rw [sub_sub_cancel] at this; exact hxd this
    have n2 := ind_ge P (y - x)
    unfold potT
    rw [ind_net n1, ind_da (raz y y1 y3)]; omega
  omega

end Ugol

/-! ## Дыры -/

/-- Кратные шага на [0, Ld): их L. -/
private lemma kratnye_card {d L : ℤ} (hd : 0 < d) (hL : 0 ≤ L) :
    (((Ico 0 (L * d)).filter fun x => d ∣ x).card : ℤ) = L := by
  have e : (Ico 0 (L * d)).filter (fun x => d ∣ x) = (Ico 0 L).image fun j => j * d := by
    ext x; simp only [mem_filter, mem_Ico, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, mul_comm _ _⟩
      · exact nonneg_of_mul_nonneg_right h1 hd
      · rw [mul_comm L d] at h2; exact lt_of_mul_lt_mul_left h2 hd.le
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨mul_nonneg h1 hd.le, mul_lt_mul_of_pos_right h2 hd⟩, dvd_mul_left _ _⟩
  rw [e, card_image_of_injective _ fun _ _ h => mul_right_cancel₀ hd.ne' h, Int.card_Ico]
  omega

/-- Числа множества и дыры вместе: все L кратных. -/
private lemma chast_dyry {A : Finset ℤ} {d L : ℤ} (hd : 0 < d) (hL : 0 ≤ L)
    (hA : ∀ x ∈ A, 0 ≤ x → x < L * d → d ∣ x) : ((chast A (L * d)).card : ℤ) + dyry A d L = L := by
  have h1 := card_filter_add_card_filter_not (s := (Ico 0 (L * d)).filter fun x => d ∣ x) (· ∈ A)
  have h2 := kratnye_card hd hL
  have e1 : ((Ico 0 (L * d)).filter fun x => d ∣ x).filter (· ∈ A) = chast A (L * d) := by
    ext x; simp only [mem_filter, mem_Ico, chast]
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hA x h.1 h.2.1 h.2.2⟩, h.1⟩⟩
  have e2 : ((Ico 0 (L * d)).filter fun x => d ∣ x).filter (· ∉ A) = ((Ico 0 L).filter fun j => j * d ∉ A).image fun j => j * d := by
    ext x; simp only [mem_filter, mem_Ico, mem_image]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, j, rfl⟩, h3⟩
      rw [mul_comm d j] at h1 h2 h3 ⊢
      exact ⟨j, ⟨⟨nonneg_of_mul_nonneg_left h1 hd, lt_of_mul_lt_mul_right h2 hd.le⟩, h3⟩, rfl⟩
    · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨⟨⟨mul_nonneg h1 hd.le, mul_lt_mul_of_pos_right h2 hd⟩, dvd_mul_left _ _⟩, h3⟩
  rw [e1, e2, card_image_of_injective _ fun _ _ h => mul_right_cancel₀ hd.ne' h] at h1
  unfold dyry
  omega

/-- Два окна сумм с началами r и l-r вмещают столько же, сколько отрезки [r, 2l-r) и [l-r, l+r). -/
private lemma dva_okna (P : Finset ℤ) {r l : ℤ} (h0 : 0 ≤ r) (hl : r ≤ l) :
    ((P.filter fun u => r ≤ u ∧ u < 2 * l - r).card : ℤ) + (P.filter fun u => l - r ≤ u ∧ u < l + r).card
      ≤ summ P r l + summ P (l - r) l := by
  unfold summ
  simp only [card_filter]
  push_cast
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  split_ifs <;> omega

namespace Ugol

variable {S T P Q : Finset ℤ} {l : ℤ}

/-- **Дыры.** Каждое кратное шага есть остаток занятой разности, поэтому остатков не меньше L. -/
lemma vse_ostatki {n : ℕ} (h : Ugol S T P Q n) {d L q : ℤ} (hd : 0 < d) (hn : (n : ℤ) = L * d)
    (hS : ∀ x ∈ S, 0 ≤ x → x < n → d ∣ x) (hT : ∀ y ∈ T, 0 ≤ y → y < n → d ∣ y)
    (hq : ∀ z : ℤ, 0 ≤ z → z ≤ n → summ P z n ≤ q) (hL : L + 2 * q < (chast S n).card + (chast T n).card) :
    L ≤ (((Q.filter fun v => -(n : ℤ) ≤ v ∧ v < n).image fun v : ℤ => (v : ZMod n)).card : ℤ) := by
  have hl := h.pol
  have : NeZero n := ⟨by omega⟩
  have hL0 : 0 ≤ L := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) hd
    omega
  have key : ∀ r : ℤ, 0 ≤ r → r < n → d ∣ r →
      (r : ZMod n) ∈ (Q.filter fun v => -(n : ℤ) ≤ v ∧ v < n).image fun v : ℤ => (v : ZMod n) := by
    intro r hr0 hrn hrd
    set A := chast S n with hA
    set B := chast T n with hB
    set Z := (Ico 0 (L * d)).filter fun x => d ∣ x with hZ
    have cZ : (Z.card : ℤ) = L := kratnye_card hd hL0
    -- y для данного x: x + r или x + r - n
    set t : ℤ → ℤ := fun x => if x + r < n then x + r else x + r - n with ht
    have t1 : ∀ x ∈ A, 0 ≤ t x ∧ t x < n ∧ d ∣ t x := fun x hx => by
      obtain ⟨x1, x2, x3⟩ := mem_chast.1 hx
      have x4 := dvd_add (hS x x1 x2 x3) hrd
      simp only [ht]; split_ifs with c
      · exact ⟨by omega, c, x4⟩
      · exact ⟨by omega, by omega, dvd_sub x4 (hn ▸ dvd_mul_left d L)⟩
    have t2 : Set.InjOn t A := fun x hx y hy e => by
      have hx := (mem_chast.1 (mem_coe.1 hx)).2
      have hy := (mem_chast.1 (mem_coe.1 hy)).2
      simp only [ht] at e; split_ifs at e <;> omega
    have s1 : A.image t ⊆ Z := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      obtain ⟨a1, a2, a3⟩ := t1 x hx
      exact mem_filter.2 ⟨mem_Ico.2 ⟨a1, hn ▸ a2⟩, a3⟩
    have s2 : B ⊆ Z := fun y hy => by
      obtain ⟨y1, y2, y3⟩ := mem_chast.1 hy
      exact mem_filter.2 ⟨mem_Ico.2 ⟨y2, hn ▸ y3⟩, hT y y1 y2 y3⟩
    have c1 := obschie s1 s2
    rw [card_image_of_injOn t2] at c1
    have c2 : (A.image t ∩ B).card ≤ (A.filter fun x => t x ∈ B).card := by
      refine (card_le_card (t := (A.filter fun x => t x ∈ B).image t) fun z hz => ?_).trans card_image_le
      obtain ⟨z1, z2⟩ := mem_inter.1 hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 z1
      exact mem_image_of_mem t (mem_filter.2 ⟨hx, z2⟩)
    set D := A.filter fun x => t x ∈ B with hD
    -- плохие x: сумма занята
    have c3 : ((D.filter fun x => x + t x ∈ P).card : ℤ) ≤ 2 * q := by
      have g1 : (((D.filter fun x => x + t x ∈ P).filter fun x => x + r < n).card : ℤ) ≤
          (P.filter fun u => r ≤ u ∧ u < 2 * (n : ℤ) - r).card := by
        exact_mod_cast card_le_card_of_injOn (fun x => 2 * x + r) (fun x hx => by
          obtain ⟨x1, x2⟩ := mem_filter.1 hx
          obtain ⟨x3, x4⟩ := mem_filter.1 x1
          have x5 := (mem_chast.1 (mem_filter.1 x3).1).2
          simp only [ht, ite_eq_left x2] at x4
          exact mem_filter.2 ⟨by change 2 * x + r ∈ P; rwa [show 2 * x + r = x + (x + r) by ring], by dsimp only; omega⟩)
          fun u _ v _ e => by dsimp only at e; omega
      have g2 : (((D.filter fun x => x + t x ∈ P).filter fun x => ¬ x + r < n).card : ℤ) ≤
          (P.filter fun u => (n : ℤ) - r ≤ u ∧ u < n + r).card := by
        exact_mod_cast card_le_card_of_injOn (fun x => 2 * x + r - n) (fun x hx => by
          obtain ⟨x1, x2⟩ := mem_filter.1 hx
          obtain ⟨x3, x4⟩ := mem_filter.1 x1
          have x5 := (mem_chast.1 (mem_filter.1 x3).1).2
          simp only [ht, ite_eq_right x2] at x4
          exact mem_filter.2 ⟨by change 2 * x + r - n ∈ P; rwa [show 2 * x + r - n = x + (x + r - n) by ring], by dsimp only; omega⟩)
          fun u _ v _ e => by dsimp only at e; omega
      have g3 := card_filter_add_card_filter_not (s := D.filter fun x => x + t x ∈ P) fun x => x + r < n
      have g4 := dva_okna P hr0 hrn.le
      have g5 := hq r hr0 hrn.le
      have g6 := hq (n - r) (by omega) (by omega)
      omega
    have c4 := card_filter_add_card_filter_not (s := D) fun x => x + t x ∈ P
    obtain ⟨x, hx⟩ : (D.filter fun x => ¬ x + t x ∈ P).Nonempty := card_pos.1 (by omega)
    obtain ⟨x1, x2⟩ := mem_filter.1 hx
    obtain ⟨x3, x4⟩ := mem_filter.1 x1
    obtain ⟨x5, x6, x7⟩ := mem_chast.1 x3
    obtain ⟨y5, y6, y7⟩ := mem_chast.1 x4
    have x8 := (h.nakr x x5 x6 x7.le _ y5 y6 y7).resolve_left x2
    refine mem_image.2 ⟨t x - x, mem_filter.2 ⟨x8, by omega⟩, ?_⟩
    simp only [ht]; split_ifs <;> simp
  have : (((Ico 0 (L * d)).filter fun x => d ∣ x).card : ℤ) ≤
      (((Q.filter fun v => -(n : ℤ) ≤ v ∧ v < n).image fun v : ℤ => (v : ZMod n)).card : ℤ) := by
    refine Int.ofNat_le.2 (card_le_card_of_injOn (fun v : ℤ => (v : ZMod n)) (fun r hr => ?_) fun u hu v hv e => ?_)
    · obtain ⟨r1, r2⟩ := mem_filter.1 hr
      have r1 := mem_Ico.1 r1
      exact key r r1.1 (by omega) r2
    · have hu := mem_Ico.1 (mem_filter.1 (mem_coe.1 hu)).1
      have hv := mem_Ico.1 (mem_filter.1 (mem_coe.1 hv)).1
      have := (ZMod.intCast_eq_intCast_iff' u v n).1 e
      rwa [Int.emod_eq_of_lt hu.1 (by omega), Int.emod_eq_of_lt hv.1 (by omega)] at this
  rwa [kratnye_card hd hL0] at this

end Ugol

/-- Пара кратных с разностью `jd` и незанятой суммой есть, пока j + дыры + суммы < L. -/
private lemma est_para {A B P : Finset ℤ} {d L j : ℤ} (hd : 0 < d) (hj : 0 ≤ j)
    (h : j + dyry A d L + dyry B d L + summ P 0 (L * d) + summ P (L * d) (L * d) < L) :
    ∃ i, 0 ≤ i ∧ i + j < L ∧ i * d ∈ A ∧ (i + j) * d ∈ B ∧ i * d + (i + j) * d ∉ P := by
  by_contra hc
  push Not at hc
  have hs : Ico 0 (L - j) ⊆ ((Ico 0 (L - j)).filter fun i => i * d ∉ A) ∪ (((Ico 0 (L - j)).filter fun i => (i + j) * d ∉ B) ∪
      ((Ico 0 (L - j)).filter fun i => i * d + (i + j) * d ∈ P)) := fun i hi => by
    have hi' := mem_Ico.1 hi
    have := hc i hi'.1 (by omega)
    simp only [mem_union, mem_filter, hi, true_and]
    tauto
  have k1 := (card_le_card hs).trans (card_union_le _ _)
  have k2 := card_union_le ((Ico 0 (L - j)).filter fun i => (i + j) * d ∉ B) ((Ico 0 (L - j)).filter fun i => i * d + (i + j) * d ∈ P)
  have k3 : (((Ico 0 (L - j)).filter fun i => i * d ∉ A).card : ℤ) ≤ dyry A d L :=
    Int.ofNat_le.2 (card_le_card fun i hi => by
      obtain ⟨i1, i2⟩ := mem_filter.1 hi
      have := mem_Ico.1 i1
      exact mem_filter.2 ⟨mem_Ico.2 (by omega), i2⟩)
  have k4 : (((Ico 0 (L - j)).filter fun i => (i + j) * d ∉ B).card : ℤ) ≤ dyry B d L :=
    Int.ofNat_le.2 (card_le_card_of_injOn (· + j) (fun i hi => by
      obtain ⟨i1, i2⟩ := mem_filter.1 hi
      have := mem_Ico.1 i1
      exact mem_filter.2 ⟨mem_Ico.2 (by dsimp only; omega), i2⟩) fun u _ v _ e => by dsimp only at e; omega)
  have k5 : (((Ico 0 (L - j)).filter fun i => i * d + (i + j) * d ∈ P).card : ℤ) ≤ summ P 0 (L * d) + summ P (L * d) (L * d) := by
    have g1 : ((Ico 0 (L - j)).filter fun i => i * d + (i + j) * d ∈ P).card ≤
        ((P.filter fun u => 0 ≤ u ∧ u < 0 + L * d) ∪ (P.filter fun u => L * d ≤ u ∧ u < L * d + L * d)).card := by
      refine card_le_card_of_injOn (fun i => i * d + (i + j) * d) (fun i hi => ?_) fun u _ v _ e => ?_
      · obtain ⟨i1, i2⟩ := mem_filter.1 hi
        have := mem_Ico.1 i1
        have g2 := mul_nonneg this.1 hd.le
        have g3 := mul_nonneg (show 0 ≤ i + j by omega) hd.le
        have g4 : i * d < L * d := mul_lt_mul_of_pos_right (by omega) hd
        have g5 : (i + j) * d < L * d := mul_lt_mul_of_pos_right (by omega) hd
        rw [mem_coe, mem_union, mem_filter, mem_filter]
        dsimp only
        rcases lt_or_ge (i * d + (i + j) * d) (L * d) with c | c
        · exact Or.inl ⟨i2, by omega⟩
        · exact Or.inr ⟨i2, by omega⟩
      · dsimp only at e
        have : (2 * u) * d = (2 * v) * d := by linarith
        have := mul_right_cancel₀ hd.ne' this
        omega
    have g2 := g1.trans (card_union_le _ _)
    unfold summ
    omega
  rw [Int.card_Ico] at k1
  omega

/-! ## Теорема 1 -/

/-- Сколько номеров j с обеих сторон от нуля заведомо есть среди занятых разностей: L - дыры - суммы - 1. -/
def yadro (S T P : Finset ℤ) (l d L : ℤ) : ℤ := L - dyry S d L - dyry T d L - (summ P 0 l + summ P l l) - 1

/-- Пункты 1-4 теоремы 1. Угол [0, l) это решётка с шагом `d`, l = L·d, при потерях не больше `Λ`. -/
structure Reshetka (S T P Q : Finset ℤ) (l d L Λ : ℤ) : Prop where
  shag : 0 < d
  delit : l = L * d
  kratnoS : ∀ x ∈ S, 0 ≤ x → x < l → d ∣ x
  kratnoT : ∀ y ∈ T, 0 ≤ y → y < l → d ∣ y
  dyryS : dyry S d L ≤ Λ + summ P l l - summ P 0 l
  dyryT : dyry T d L ≤ Λ + summ P l l - summ P 0 l
  raznosti : ∀ j, |j| ≤ yadro S T P l d L → j * d ∈ Q
  schet : dyry S d (yadro S T P l d L + 1) + dyry T d (yadro S T P l d L + 1)
    + 2 * summ P 0 (yadro S T P l d L * d + 1) ≤ Λ

namespace Ugol

variable {S T P Q : Finset ℤ} {l : ℤ}

/-- **Пункт 4.** Если разности jd, |j| ≤ J, заняты, то дыры и удвоенные занятые суммы на [0, Jd] оплачены потерями. -/
lemma punkt4 (h : Ugol S T P Q l) {d L J : ℤ} (hd : 0 < d) (hl : l = L * d) (hJ : J < L)
    (hS : ∀ x ∈ S, 0 ≤ x → x < l → d ∣ x) (hT : ∀ y ∈ T, 0 ≤ y → y < l → d ∣ y) (hQ : ∀ j, |j| ≤ J → j * d ∈ Q) :
    dyry S d (J + 1) + dyry T d (J + 1) + 2 * summ P 0 (J * d + 1) ≤ poteriUgla S T P Q l := by
  have hJl : J * d < l := by rw [hl]; exact mul_lt_mul_of_pos_right hJ hd
  have hk := h.chast_poter (X := Ico 0 (J * d + 1)) (Y := Ico 0 (J * d + 1))
    (fun x hx => by rw [mem_Ico] at hx; rw [mem_Icc]; omega) (fun x hx => by rw [mem_Ico] at hx ⊢; omega)
  -- дыра это кратное шага не из множества
  have dy : ∀ A : Finset ℤ, dyry A d (J + 1) ≤ ∑ x ∈ Ico 0 (J * d + 1), if d ∣ x ∧ x ∉ A then 1 else 0 := fun A => by
    have : ∑ x ∈ Ico 0 (J * d + 1), (if d ∣ x ∧ x ∉ A then (1 : ℤ) else 0)
        = (((Ico 0 (J * d + 1)).filter fun x => d ∣ x ∧ x ∉ A).card : ℤ) := by rw [card_filter]; push_cast; rfl
    rw [this]
    refine Int.ofNat_le.2 (card_le_card_of_injOn (fun j => j * d) (fun j hj => ?_) fun u _ v _ e => mul_right_cancel₀ hd.ne' e)
    obtain ⟨j1, j2⟩ := mem_filter.1 hj
    have j1 := mem_Ico.1 j1
    have g1 := mul_nonneg j1.1 hd.le
    have g2 : j * d ≤ J * d := mul_le_mul_of_nonneg_right (by omega) hd.le
    exact mem_filter.2 ⟨mem_Ico.2 (by dsimp only; omega), dvd_mul_left _ _, j2⟩
  have su : summ P 0 (J * d + 1) = ∑ x ∈ Ico 0 (J * d + 1), ind P x := by rw [sum_ind, summ, zero_add]
  have raz : ∀ x, 0 ≤ x → x < J * d + 1 → d ∣ x → x ∈ Q ∧ -x ∈ Q := fun x x0 x1 hx => by
    obtain ⟨j, rfl⟩ := hx
    have j0 : 0 ≤ j := nonneg_of_mul_nonneg_right x0 hd
    have j1 : j ≤ J := by rw [mul_comm] at x1; exact le_of_mul_le_mul_right (by omega) hd
    refine ⟨mul_comm j d ▸ hQ j (by rw [abs_of_nonneg j0]; exact j1), ?_⟩
    have := hQ (-j) (by rw [abs_neg, abs_of_nonneg j0]; exact j1)
    rwa [neg_mul, mul_comm] at this
  have s1 : dyry S d (J + 1) + summ P 0 (J * d + 1) ≤ ∑ x ∈ Ico 0 (J * d + 1), potS S P Q x := by
    rw [su]; refine (add_le_add_left (dy S) _).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have hx := mem_Ico.1 hx
    have q0 := ind_ge Q (-x)
    unfold potS
    by_cases c : d ∣ x
    · rw [ind_da (raz x hx.1 hx.2 c).2]
      by_cases c2 : x ∈ S
      · rw [ind_da c2]; simp [c2]
      · rw [ind_net c2]; simp [c, c2, add_comm]
    · have c2 : x ∉ S := fun r => c (hS x r hx.1 (by omega))
      rw [ind_net c2]; simp [c, q0]
  have s2 : dyry T d (J + 1) + summ P 0 (J * d + 1) ≤ ∑ x ∈ Ico 0 (J * d + 1), potT T P Q x := by
    rw [su]; refine (add_le_add_left (dy T) _).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have hx := mem_Ico.1 hx
    have q0 := ind_ge Q x
    unfold potT
    by_cases c : d ∣ x
    · rw [ind_da (raz x hx.1 hx.2 c).1]
      by_cases c2 : x ∈ T
      · rw [ind_da c2]; simp [c2]
      · rw [ind_net c2]; simp [c, c2, add_comm]
    · have c2 : x ∉ T := fun r => c (hT x r hx.1 (by omega))
      rw [ind_net c2]; simp [c, q0]
  linarith

/-- **Теорема 1: угол это решётка.** `q` не меньше числа занятых сумм на любом [z, z+l), 0 ≤ z ≤ l (в тексте p̂),
ν = max(1, λ + max(0, p₂-p₁) + 2q). Если столбцов на [0, l) не больше, чем строк, и не меньше 3ν, то выполнены
пункты 1-4 с Λ = λ, дыр в `T` не больше, чем в `S`, и J ≥ N - λ - 1 - 2p₂. -/
theorem reshetka (h : Ugol S T P Q l) {q : ℤ} (hq : ∀ z, 0 ≤ z → z ≤ l → summ P z l ≤ q)
    (hST : (chast S l).card ≤ (chast T l).card)
    (hN : 3 * max 1 (poteriUgla S T P Q l + max 0 (summ P l l - summ P 0 l) + 2 * q) ≤ (chast S l).card) :
    ∃ d L, Reshetka S T P Q l d L (poteriUgla S T P Q l) ∧ dyry T d L ≤ dyry S d L ∧
      (chast S l).card - poteriUgla S T P Q l - 1 - 2 * summ P l l ≤ yadro S T P l d L := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.pol.le
  have hn := h.pol
  set Λ := poteriUgla S T P Q n with hΛ
  have l0 : 0 ≤ Λ := h.poteri_ge
  have q0 : 0 ≤ q := (summ_ge P 0 n).trans (hq 0 le_rfl hn.le)
  have p1 := summ_ge P 0 n
  have p2 := summ_ge P n n
  have ho := h.skolko_ostatkov
  obtain ⟨ν, hν⟩ : ∃ ν, ν = max 1 (Λ + max 0 (summ P n n - summ P 0 n) + 2 * q) := ⟨_, rfl⟩
  rw [← hν] at hN
  have hν1 : 1 ≤ ν ∧ Λ + 2 * q ≤ ν ∧ Λ + (summ P n n - summ P 0 n) + 2 * q ≤ ν := by omega
  obtain ⟨d, L, hd, hnL, hB, hL⟩ := shag_reshetki (A := chast S n) (B := chast T n)
    (Q := Q.filter fun v => -(n : ℤ) ≤ v ∧ v < n) (q := q) (ν := ν) (by omega) (fun x hx => (mem_chast.1 hx).2)
    (mem_chast.2 ⟨h.nolT, le_rfl, hn⟩) hST (fun x hx => (mem_chast.1 hx).2) (fun y hy => by
      obtain ⟨y1, y2, y3⟩ := mem_chast.1 hy
      refine le_trans ?_ (hq y y2 y3.le)
      refine Int.ofNat_le.2 (card_le_card_of_injOn (· + y) (fun x hx => ?_) fun _ _ _ _ e => add_left_injective y e)
      obtain ⟨x1, x2⟩ := mem_filter.1 hx
      obtain ⟨x3, x4, x5⟩ := mem_chast.1 x1
      have := (h.nakr x x3 x4 x5.le y y1 y2 y3).resolve_right fun r => x2 (mem_filter.2 ⟨r, by omega⟩)
      exact mem_filter.2 ⟨this, by dsimp only; omega⟩) ho (by omega) hν1.1 hN
  have hT : ∀ y ∈ T, 0 ≤ y → y < n → d ∣ y := fun y y1 y2 y3 => hB y (mem_chast.2 ⟨y1, y2, y3⟩)
  have hS := h.S_kratno hT hq (by omega)
  have hL2 := (h.vse_ostatki hd hnL hS hT hq (by omega)).trans ho
  have hL0 : 0 ≤ L := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) hd
    omega
  have dS := chast_dyry hd hL0 (A := S) (by rw [← hnL]; exact hS)
  have dT := chast_dyry hd hL0 (A := T) (by rw [← hnL]; exact hT)
  rw [← hnL] at dS dT
  have d0 : 0 ≤ dyry S d L := Int.natCast_nonneg _
  have d1 : 0 ≤ dyry T d L := Int.natCast_nonneg _
  have hraz : ∀ j, |j| ≤ yadro S T P n d L → j * d ∈ Q := by
    have pd : ∀ i, 0 ≤ i → i < L → 0 ≤ i * d ∧ i * d < n := fun i i0 i1 =>
      ⟨mul_nonneg i0 hd.le, by rw [hnL]; exact mul_lt_mul_of_pos_right i1 hd⟩
    intro j hj
    unfold yadro at hj
    rcases le_total 0 j with c | c
    · rw [abs_of_nonneg c] at hj
      obtain ⟨i, i0, i1, i2, i3, i4⟩ := est_para (A := S) (B := T) (P := P) (L := L) hd c (by rw [← hnL]; omega)
      have a1 := pd i i0 (by omega)
      have a2 := pd (i + j) (by omega) i1
      have := (h.nakr _ i2 a1.1 a1.2.le _ i3 a2.1 a2.2).resolve_left i4
      rwa [add_mul, add_sub_cancel_left] at this
    · rw [abs_of_nonpos c] at hj
      obtain ⟨i, i0, i1, i2, i3, i4⟩ := est_para (A := T) (B := S) (P := P) (L := L) (j := -j) hd (by omega) (by rw [← hnL]; omega)
      have a1 := pd i i0 (by omega)
      have a2 := pd (i + -j) (by omega) i1
      have := (h.nakr _ i3 a2.1 a2.2.le _ i2 a1.1 a1.2).resolve_left (by rwa [add_comm])
      rwa [← sub_mul, show i - (i + -j) = j by ring] at this
  refine ⟨d, L, ⟨hd, hnL, hS, hT, by omega, by omega, hraz, ?_⟩, by omega, ?_⟩
  · exact h.punkt4 hd hnL (by unfold yadro; omega) hS hT hraz
  · unfold yadro; omega

end Ugol

/-! ## Потери угла на краю накрытия: уравнение (1) текста -/

/-- **λ не больше 2g.** `S`, `T`, `P`, `Q` это накрытие, у которого левый нижний угол в (0, 0). -/
theorem poteri_ugla_le {S T P Q : Finset ℤ} {W H l : ℤ} (hN : Nakryto S T P Q) (hS : Kraya S 0 W) (hT : Kraya T 0 H)
    (hl : 0 < l) (hW : l ≤ W) (hH : l ≤ H) : poteriUgla S T P Q l ≤ 2 * zapas S T P Q := by
  have hb := kray_ravenstvo S T P Q 0 W 0 H hS hT (by omega) (by omega)
  have i1 : ind S 0 = 1 := ind_da hS.levyj
  have i2 : ind T 0 = 1 := ind_da hT.levyj
  -- сумма 0 задевает край один раз и потому стоит единицу
  have hP : ind P 0 ≤ ∑ s ∈ P, (2 - popadS 0 W 0 H s) := by
    have g : ∀ s, 0 ≤ 2 - popadS 0 W 0 H s := fun s => by
      rw [(popadaniya 0 W 0 H s (by omega) (by omega)).1]; split_ifs <;> norm_num
    by_cases c : (0 : ℤ) ∈ P
    · refine le_trans ?_ (single_le_sum (fun s _ => g s) c)
      rw [ind_da c, (popadaniya 0 W 0 H 0 (by omega) (by omega)).1, ite_eq_right (by omega), ite_eq_left (by simp)]
      norm_num
    · rw [ind_net c]; exact sum_nonneg fun s _ => g s
  have hQ : 0 ≤ ∑ d ∈ Q, (2 - popadD 0 W 0 H d) := sum_nonneg fun d _ => by
    rw [(popadaniya 0 W 0 H d (by omega) (by omega)).2]; split_ifs <;> norm_num
  -- точки строки и столбца, угол один раз
  set X := (Icc 0 l).image fun x => ((x, 0) : ℤ × ℤ)
  set Y := (Ico 1 l).image fun y => ((0, y) : ℤ × ℤ)
  have hd : Disjoint X Y := disjoint_left.2 fun p h1 h2 => by
    obtain ⟨x, _, rfl⟩ := mem_image.1 h1
    obtain ⟨y, hy, e⟩ := mem_image.1 h2
    have := congrArg Prod.snd e
    have := mem_Ico.1 hy
    dsimp only at *; omega
  have hs : X ∪ Y ⊆ granitsa 0 W 0 H := fun p hp => by
    unfold granitsa
    rcases mem_union.1 hp with h | h <;> obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    · have := mem_Icc.1 hx
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 (by dsimp only; omega), mem_Icc.2 (by dsimp only; omega)⟩, by simp⟩
    · have := mem_Ico.1 hx
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 (by dsimp only; omega), mem_Icc.2 (by dsimp only; omega)⟩, by simp⟩
  have h1 := sum_le_sum_of_subset_of_nonneg hs fun p _ _ => poterya_neotr hN p
  rw [sum_union hd, sum_image fun _ _ _ _ e => congrArg Prod.fst e, sum_image fun _ _ _ _ e => congrArg Prod.snd e] at h1
  have e1 : ∑ x ∈ Icc 0 l, poterya S T P Q (x, 0) = ∑ x ∈ Icc 0 l, potS S P Q x := sum_congr rfl fun x _ => by
    simp only [poterya, potS, i2, add_zero, zero_sub, mul_one]
  have e2 : ∑ y ∈ Ico 0 l, potT T P Q y = potT T P Q 0 + ∑ y ∈ Ico 1 l, poterya S T P Q (0, y) := by
    have : Ico 0 l = insert 0 (Ico 1 l) := by ext x; simp only [mem_Ico, mem_insert]; omega
    rw [this, sum_insert (by simp)]
    congr 1
    exact sum_congr rfl fun y _ => by simp only [poterya, potT, i1, zero_add, sub_zero, one_mul]
  have e3 : potT T P Q 0 = ind P 0 + ind Q 0 - 1 := by rw [potT, i2]
  unfold poteriUgla
  rw [e2, e3, ← e1]
  linarith

/-! ## Обмен осей и выбор l -/

/-- Обмен осей: `S` и `T` меняются местами, разности меняют знак. -/
private lemma Reshetka.obmen {S T P Q : Finset ℤ} {l d L Λ : ℤ} (h : Reshetka T S P (otr Q) l d L Λ) :
    Reshetka S T P Q l d L Λ := by
  have e : yadro S T P l d L = yadro T S P l d L := by unfold yadro; ring
  refine ⟨h.shag, h.delit, h.kratnoT, h.kratnoS, h.dyryT, h.dyryS, fun j hj => ?_, ?_⟩
  · have := otr_mem.1 (h.raznosti (-j) (by rw [abs_neg, ← e]; exact hj))
    rwa [neg_mul, neg_neg] at this
  · have := h.schet
    rw [e]; linarith

private lemma Reshetka.oslabit {S T P Q : Finset ℤ} {l d L Λ Λ' : ℤ} (h : Reshetka S T P Q l d L Λ) (hl : Λ ≤ Λ') :
    Reshetka S T P Q l d L Λ' :=
  ⟨h.shag, h.delit, h.kratnoS, h.kratnoT, h.dyryS.trans (by omega), h.dyryT.trans (by omega), h.raznosti,
    h.schet.trans hl⟩

/-- Если в `A` на [0, m] больше N чисел, среди них есть такое, ниже которого их ровно N. -/
private lemma n_j_element {A : Finset ℤ} {m : ℤ} {N : ℕ} (h : N + 1 ≤ (A.filter fun x => 0 ≤ x ∧ x ≤ m).card) :
    ∃ x ∈ A, 0 ≤ x ∧ x ≤ m ∧ (chast A x).card = N := by
  set F := A.filter fun x => 0 ≤ x ∧ x ≤ m with hF
  have lt : ∀ x ∈ F, ∀ y ∈ F, x < y → (chast A x).card < (chast A y).card := fun x hx y hy hxy => by
    refine card_lt_card ⟨fun z hz => ?_, fun hh => ?_⟩
    · have := mem_chast.1 hz; exact mem_chast.2 ⟨this.1, by omega⟩
    · have hx := mem_filter.1 hx
      have := mem_chast.1 (hh (mem_chast.2 ⟨hx.1, by omega⟩)); omega
  have hm : Set.MapsTo (fun x => (chast A x).card) F (range F.card) := fun x hx => by
    refine mem_coe.2 (mem_range.2 (card_lt_card ⟨fun z hz => ?_, fun hh => ?_⟩))
    · have := mem_chast.1 hz
      have := mem_filter.1 (mem_coe.1 hx)
      exact mem_filter.2 ⟨(mem_chast.1 hz).1, by omega⟩
    · have := mem_chast.1 (hh (mem_coe.1 hx)); omega
  have hi : Set.InjOn (fun x => (chast A x).card) F := fun x hx y hy e => by
    dsimp only at e
    rcases lt_trichotomy x y with c | c | c
    · have := lt x hx y hy c; omega
    · exact c
    · have := lt y hy x hx c; omega
  obtain ⟨x, hx, e⟩ := surjOn_of_injOn_of_card_le _ hm hi (by rw [card_range]) (mem_coe.2 (mem_range.2 (show N < F.card by omega)))
  have hx := mem_filter.1 (mem_coe.1 hx)
  exact ⟨x, hx.1, hx.2.1, hx.2.2, e⟩

/-- **Выбор l.** Берём больший из двух (N+1)-х элементов. -/
theorem vybor_l {S T : Finset ℤ} {m : ℤ} {N : ℕ} (hN : 1 ≤ N) (hS : N + 1 ≤ (S.filter fun x => 0 ≤ x ∧ x ≤ m).card)
    (hT : N + 1 ≤ (T.filter fun x => 0 ≤ x ∧ x ≤ m).card) :
    ∃ l, 0 < l ∧ l ≤ m ∧ ((l ∈ S ∧ (chast S l).card = N ∧ N ≤ (chast T l).card) ∨
      (l ∈ T ∧ (chast T l).card = N ∧ N ≤ (chast S l).card)) := by
  obtain ⟨x, x1, x2, x3, x4⟩ := n_j_element hS
  obtain ⟨y, y1, y2, y3, y4⟩ := n_j_element hT
  have pol : ∀ (A : Finset ℤ) (z : ℤ), 0 ≤ z → (chast A z).card = N → 0 < z := fun A z z0 e => by
    obtain ⟨w, hw⟩ : (chast A z).Nonempty := card_pos.1 (by omega)
    have := mem_chast.1 hw; omega
  have mon : ∀ (A : Finset ℤ) (u v : ℤ), u ≤ v → (chast A u).card ≤ (chast A v).card := fun A u v huv =>
    card_le_card fun z hz => by have := mem_chast.1 hz; exact mem_chast.2 ⟨this.1, by omega⟩
  rcases le_total x y with c | c
  · exact ⟨y, pol T y y2 y4, y3, Or.inr ⟨y1, y4, x4 ▸ mon S x y c⟩⟩
  · exact ⟨x, pol S x x2 x4, x3, Or.inl ⟨x1, x4, y4 ▸ mon T y x c⟩⟩

/-! ## Угол любого накрытия -/

/-- **Теорема 1 для набора линий.** Накрытие с запасом не больше 4, угол в (0, 0), `W`, `H` ширина и высота. Если на
[0, m] больше N столбцов и больше N строк, а занятых сумм на [0, 2m) ровно p и N ≥ 24 + 9p, то угол это решётка. -/
theorem ugol_linii {S T P Q : Finset ℤ} {W H m : ℤ} {N : ℕ} (hN : Nakryto S T P Q) (hS : Kraya S 0 W)
    (hT : Kraya T 0 H) (hz : zapas S T P Q ≤ 4) (hW : m ≤ W) (hH : m ≤ H)
    (cS : N + 1 ≤ (S.filter fun x => 0 ≤ x ∧ x ≤ m).card) (cT : N + 1 ≤ (T.filter fun x => 0 ≤ x ∧ x ≤ m).card)
    (hp : 24 + 9 * summ P 0 (2 * m) ≤ N) :
    ∃ l d L, 0 < l ∧ l ≤ m ∧ N ≤ (chast S l).card ∧ N ≤ (chast T l).card ∧ Reshetka S T P Q l d L 8 ∧
      N - 9 - 2 * summ P l l ≤ yadro S T P l d L := by
  have p0 := summ_ge P 0 (2 * m)
  obtain ⟨l, l0, lm, hl⟩ := vybor_l (by omega) cS cT
  have mon : ∀ z, 0 ≤ z → z ≤ l → summ P z l ≤ summ P 0 (2 * m) := fun z z0 z1 =>
    Int.ofNat_le.2 (card_le_card fun u hu => by
      have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, by omega⟩)
  have m1 := mon l l0.le le_rfl
  have m2 := summ_ge P 0 l
  have m3 := summ_ge P l l
  rcases hl with ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩
  · have hU : Ugol S T P Q l := ⟨l0, hS.levyj, hT.levyj, l1, fun x hx _ _ y hy _ _ => hN x hx y hy⟩
    have hL := poteri_ugla_le hN hS hT l0 (by omega) (by omega)
    obtain ⟨d, L, r1, _, r3⟩ := hU.reshetka mon (by omega) (by omega)
    exact ⟨l, d, L, l0, lm, l2.ge, l3, r1.oslabit (by omega), by omega⟩
  · have hN' : Nakryto T S P (otr Q) := fun y hy x hx => by
      rw [add_comm, otr_mem, neg_sub]; exact hN x hx y hy
    have hz' : zapas T S P (otr Q) ≤ 4 := by unfold zapas at hz ⊢; rw [otr_card]; omega
    have hU : Ugol T S P (otr Q) l := ⟨l0, hT.levyj, hS.levyj, l1, fun x hx _ _ y hy _ _ => hN' x hx y hy⟩
    have hL := poteri_ugla_le hN' hT hS l0 (by omega) (by omega)
    obtain ⟨d, L, r1, _, r3⟩ := hU.reshetka mon (by omega) (by omega)
    refine ⟨l, d, L, l0, lm, l3, l2.ge, (r1.oslabit (by omega)).obmen, ?_⟩
    have e : yadro S T P l d L = yadro T S P l d L := by unfold yadro; ring
    omega

/-- Условия не пустые: угол с шагом 2 без потерь и без сумм, l = 6, N = 3. -/
example : Ugol {0, 2, 4, 6} {0, 2, 4} ∅ {-6, -4, -2, 0, 2, 4} 6 ∧
    poteriUgla {0, 2, 4, 6} {0, 2, 4} ∅ {-6, -4, -2, 0, 2, 4} 6 = 0 ∧ (chast {0, 2, 4, 6} 6).card = 3 :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide⟩

/-! ## Доска -/

/-- Отступы чисел из `A` от крайнего `a` внутрь доски: σ = 1 для левого и нижнего края, σ = -1 для правого и верхнего. -/
def otstupy (σ a : ℤ) (A : Finset ℤ) : Finset ℤ := A.image fun x => σ * (x - a)

/-- Отступы занятых диагоналей поперёк угла (a, c), через координаты ферзей. -/
def poperyok (k : ℕ) (C : Finset (ℤ × ℤ)) (σ τ a c : ℤ) : Finset ℤ :=
  C.image fun q => σ * (q.1 - 2 * k - a) + τ * (q.2 - 2 * k - c)

/-- Отступы занятых диагоналей, выходящих из угла (a, c). -/
def izUgla (k : ℕ) (C : Finset (ℤ × ℤ)) (σ τ a c : ℤ) : Finset ℤ :=
  C.image fun q => τ * (q.2 - 2 * k - c) - σ * (q.1 - 2 * k - a)

private lemma otstupy_card {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a : ℤ) (A : Finset ℤ) : (otstupy σ a A).card = A.card :=
  card_image_of_injective _ fun x y h => by rcases hσ with rfl | rfl <;> omega

/-- **Угол это решётка, любой из четырёх углов.** 2k+1 ферзей накрывают доску n = 4k+1 (условия чётности не касаемся,
k любое). `a` и `c` крайние свободные столбец и строка, знаки σ, τ показывают, с какой стороны. Отступы считаются внутрь
доски. Пусть m не больше расстояния до противоположных крайних свободных линий, среди отступов 0..m больше N свободных
столбцов и больше N свободных строк, p занятых диагоналей поперёк угла с отступами 0..2m-1 и N ≥ 24 + 9p. Тогда есть
l ≤ m и шаг d, делящий l, с пунктами 1-4 теоремы 1 при потерях не больше 8.
English: if 2k+1 queens dominate the (4k+1)-board and few occupied diagonals cross a corner of the rectangle of empty
lines, then the empty lines near this corner form an arithmetic progression with at most 8 + p holes. -/
theorem ugol_reshetka (k : ℕ) (C : Finset (ℤ × ℤ)) (hC : C.card = 2 * k + 1) (hN : Nakryvaet (4 * k + 1) C)
    (σ τ a c m : ℤ) (N : ℕ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (ha : a ∈ svobStolbtsy k C) (ha' : ∀ x ∈ svobStolbtsy k C, 0 ≤ σ * (x - a))
    (hc : c ∈ svobStroki k C) (hc' : ∀ y ∈ svobStroki k C, 0 ≤ τ * (y - c))
    (hW : ∃ x ∈ svobStolbtsy k C, m ≤ σ * (x - a)) (hH : ∃ y ∈ svobStroki k C, m ≤ τ * (y - c))
    (cS : N + 1 ≤ ((svobStolbtsy k C).filter fun x => σ * (x - a) ≤ m).card)
    (cT : N + 1 ≤ ((svobStroki k C).filter fun y => τ * (y - c) ≤ m).card)
    (hp : 24 + 9 * summ (poperyok k C σ τ a c) 0 (2 * m) ≤ N) :
    ∃ l d L, 0 < l ∧ l ≤ m ∧ N ≤ (chast (otstupy σ a (svobStolbtsy k C)) l).card ∧
      N ≤ (chast (otstupy τ c (svobStroki k C)) l).card ∧
      Reshetka (otstupy σ a (svobStolbtsy k C)) (otstupy τ c (svobStroki k C)) (poperyok k C σ τ a c)
        (izUgla k C σ τ a c) l d L 8 ∧
      N - 9 - 2 * summ (poperyok k C σ τ a c) l l ≤
        yadro (otstupy σ a (svobStolbtsy k C)) (otstupy τ c (svobStroki k C)) (poperyok k C σ τ a c) l d L := by
  have nak : Nakryto (otstupy σ a (svobStolbtsy k C)) (otstupy τ c (svobStroki k C)) (poperyok k C σ τ a c)
      (izUgla k C σ τ a c) := by
    intro x₀ hx₀ y₀ hy₀
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx₀
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hy₀
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
    obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
    rw [mem_Icc] at hx1 hy1
    obtain ⟨q, hq, hl⟩ := hN.2 (x + 2 * k, y + 2 * k) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega)
    have r : σ * (q.1 - 2 * k - a) + τ * (q.2 - 2 * k - c) = σ * (x - a) + τ * (y - c) ∨
        τ * (q.2 - 2 * k - c) - σ * (q.1 - 2 * k - a) = τ * (y - c) - σ * (x - a) := by
      rcases hl with hl | hl | hl | hl <;> dsimp only at hl
      · exact absurd (mem_image.2 ⟨q, hq, by omega⟩) hx2
      · exact absurd (mem_image.2 ⟨q, hq, by omega⟩) hy2
      all_goals rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega
    exact r.imp (fun e => mem_image.2 ⟨q, hq, e⟩) fun e => mem_image.2 ⟨q, hq, e⟩
  have kraj : ∀ (ρ b : ℤ) (A : Finset ℤ), b ∈ A → (∀ x ∈ A, 0 ≤ ρ * (x - b)) → (∃ x ∈ A, m ≤ ρ * (x - b)) →
      ∃ W, Kraya (otstupy ρ b A) 0 W ∧ m ≤ W := fun ρ b A hb hA ⟨x, hx, hm⟩ => by
    have h0 : (0 : ℤ) ∈ otstupy ρ b A := mem_image.2 ⟨b, hb, by simp⟩
    refine ⟨(otstupy ρ b A).max' ⟨_, h0⟩, ⟨h0, max'_mem _ _, fun z hz => ⟨?_, le_max' _ _ hz⟩⟩,
      hm.trans (le_max' (otstupy ρ b A) (ρ * (x - b)) (mem_image.2 ⟨x, hx, rfl⟩))⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    exact hA y hy
  have chislo : ∀ (ρ b : ℤ) (A : Finset ℤ), ρ = 1 ∨ ρ = -1 → (∀ x ∈ A, 0 ≤ ρ * (x - b)) →
      (A.filter fun x => ρ * (x - b) ≤ m).card ≤ ((otstupy ρ b A).filter fun x => 0 ≤ x ∧ x ≤ m).card :=
    fun ρ b A hρ hA => card_le_card_of_injOn (fun x => ρ * (x - b)) (fun x hx => by
      obtain ⟨x1, x2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_image_of_mem _ x1, hA x x1, x2⟩)
      fun x _ y _ e => by rcases hρ with rfl | rfl <;> dsimp only at e <;> omega
  obtain ⟨W, kS, mW⟩ := kraj σ a _ ha ha' hW
  obtain ⟨H, kT, mH⟩ := kraj τ c _ hc hc' hH
  refine ugol_linii nak kS kT ?_ mW mH (cS.trans (chislo σ a _ hσ ha')) (cT.trans (chislo τ c _ hτ hc')) hp
  have c1 : 2 * k ≤ (svobStolbtsy k C).card := svob_razmer k C _ hC
  have c2 : 2 * k ≤ (svobStroki k C).card := svob_razmer k C _ hC
  have c3 : (poperyok k C σ τ a c).card ≤ 2 * k + 1 := hC ▸ card_image_le
  have c4 : (izUgla k C σ τ a c).card ≤ 2 * k + 1 := hC ▸ card_image_le
  unfold zapas
  rw [otstupy_card hσ, otstupy_card hτ]
  omega

/-- **То же без вспомогательных обозначений, левый нижний угол.** `a`, `b` крайние свободные столбцы, `c`, `t` крайние
свободные строки, p занятых сумм от a+c до a+c+2m-1. Если на [a, a+m] и на [c, c+m] больше N свободных столбцов и строк и
N ≥ 24 + 9p, то есть l ≤ m и d ≥ 1, делящее l, для которых: все свободные столбцы из [a, a+l) и строки из [c, c+l) стоят
в решётке с шагом d, тех и других не меньше N; дыр в решётке не больше 8+p в каждой; разности c-a+jd при |j| ≤ N-9-2p
заняты все; на первых N-8-2p местах решётки дыры столбцов, дыры строк и удвоенные занятые суммы вместе не больше 8. -/
theorem ugol_reshetka_lev_niz (k : ℕ) (C : Finset (ℤ × ℤ)) (hC : C.card = 2 * k + 1) (hN : Nakryvaet (4 * k + 1) C)
    (a b c t m p : ℤ) (N : ℕ) (hA : Kraya (svobStolbtsy k C) a b) (hB : Kraya (svobStroki k C) c t)
    (hW : m ≤ b - a) (hH : m ≤ t - c)
    (cS : N + 1 ≤ ((svobStolbtsy k C).filter fun x => x ≤ a + m).card)
    (cT : N + 1 ≤ ((svobStroki k C).filter fun y => y ≤ c + m).card)
    (hp : (((zanSummy k C).filter fun u => a + c ≤ u ∧ u < a + c + 2 * m).card : ℤ) = p) (hNp : 24 + 9 * p ≤ N) :
    ∃ l d L : ℤ, 0 < d ∧ l = L * d ∧ 0 < l ∧ l ≤ m ∧
      (∀ x ∈ svobStolbtsy k C, x < a + l → d ∣ x - a) ∧ (∀ y ∈ svobStroki k C, y < c + l → d ∣ y - c) ∧
      N ≤ ((svobStolbtsy k C).filter fun x => x < a + l).card ∧ N ≤ ((svobStroki k C).filter fun y => y < c + l).card ∧
      (((Ico 0 L).filter fun j => a + j * d ∉ svobStolbtsy k C).card : ℤ) ≤ 8 + p ∧
      (((Ico 0 L).filter fun j => c + j * d ∉ svobStroki k C).card : ℤ) ≤ 8 + p ∧
      (∀ j, |j| ≤ N - 9 - 2 * p → c - a + j * d ∈ zanRaznosti C) ∧
      (((Ico 0 (N - 8 - 2 * p)).filter fun j => a + j * d ∉ svobStolbtsy k C).card : ℤ)
        + ((Ico 0 (N - 8 - 2 * p)).filter fun j => c + j * d ∉ svobStroki k C).card
        + 2 * ((zanSummy k C).filter fun u => a + c ≤ u ∧ u ≤ a + c + (N - 9 - 2 * p) * d).card ≤ 8 := by
  set E := svobStolbtsy k C with hE
  set F := svobStroki k C with hF
  set P := poperyok k C 1 1 a c with hP
  have mP : ∀ u, u ∈ P ↔ u + a + c ∈ zanSummy k C := fun u => by
    simp only [hP, poperyok, zanSummy, mem_image]
    exact exists_congr fun q => and_congr_right fun _ => by constructor <;> intro h <;> linarith
  have mQ : ∀ v, v ∈ izUgla k C 1 1 a c ↔ c - a + v ∈ zanRaznosti C := fun v => by
    simp only [izUgla, zanRaznosti, mem_image]
    exact exists_congr fun q => and_congr_right fun _ => by constructor <;> intro h <;> linarith
  have mA : ∀ (A : Finset ℤ) (e x : ℤ), x ∈ otstupy 1 e A ↔ e + x ∈ A := fun A e x => by
    simp only [otstupy, mem_image, one_mul]
    exact ⟨fun ⟨y, hy, h⟩ => by rwa [← h, add_sub_cancel], fun h => ⟨_, h, by ring⟩⟩
  have sP : ∀ z r, summ P z r = (((zanSummy k C).filter fun u => a + c + z ≤ u ∧ u < a + c + z + r).card : ℤ) := fun z r => by
    unfold summ
    rw [← card_image_of_injective _ (add_left_injective (a + c))]
    congr 2; ext u; simp only [mem_image, mem_filter, mP]
    constructor
    · rintro ⟨v, ⟨v1, v2⟩, rfl⟩; exact ⟨by rwa [← add_assoc], by omega⟩
    · rintro ⟨u1, u2⟩; exact ⟨u - (a + c), ⟨by rwa [show u - (a + c) + a + c = u by ring], by omega⟩, by ring⟩
  have hp' : summ P 0 (2 * m) = p := by rw [sP, ← hp]; simp only [add_zero]
  obtain ⟨l, d, L, l0, lm, n1, n2, R, hJ⟩ := ugol_reshetka k C hC hN 1 1 a c m N (Or.inl rfl) (Or.inl rfl) hA.levyj
    (fun x hx => by have := hA.mezhdu x hx; omega) hB.levyj (fun y hy => by have := hB.mezhdu y hy; omega)
    ⟨b, hA.pravyj, by omega⟩ ⟨t, hB.pravyj, by omega⟩
    (cS.trans (card_le_card fun x hx => by have := mem_filter.1 hx; exact mem_filter.2 ⟨this.1, by omega⟩))
    (cT.trans (card_le_card fun x hx => by have := mem_filter.1 hx; exact mem_filter.2 ⟨this.1, by omega⟩))
    (by rw [← hP, hp']; exact hNp)
  rw [← hE, ← hF, ← hP] at *
  have p1 := summ_ge P 0 l
  have p2 := summ_ge P l l
  have p3 : summ P l l ≤ p := by
    rw [← hp']
    exact Int.ofNat_le.2 (card_le_card fun u hu => by have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, by omega⟩)
  have hJ' : (N : ℤ) - 9 - 2 * p ≤ yadro (otstupy 1 a E) (otstupy 1 c F) P l d L := by omega
  have dy : ∀ (A : Finset ℤ) (e n : ℤ), dyry (otstupy 1 e A) d n = (((Ico 0 n).filter fun j => e + j * d ∉ A).card : ℤ) :=
    fun A e n => by simp only [dyry, mA]
  have chl : ∀ (A : Finset ℤ) (e : ℤ), (∀ x ∈ A, e ≤ x) → (chast (otstupy 1 e A) l).card ≤ (A.filter fun x => x < e + l).card :=
    fun A e _ => card_le_card_of_injOn (e + ·) (fun x hx => by
      have := mem_chast.1 hx; exact mem_filter.2 ⟨(mA A e x).1 this.1, by dsimp only; omega⟩)
      fun _ _ _ _ h => add_right_injective e h
  have dm : ∀ (A : Finset ℤ) (n n' : ℤ), n ≤ n' → dyry A d n ≤ dyry A d n' := fun A n n' h =>
    Int.ofNat_le.2 (card_le_card fun j hj => by
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      have := mem_Ico.1 j1
      exact mem_filter.2 ⟨mem_Ico.2 (by omega), j2⟩)
  refine ⟨l, d, L, R.shag, R.delit, l0, lm, fun x hx h => ?_, fun y hy h => ?_, n1.trans (chl E a fun x hx => (hA.mezhdu x hx).1),
    n2.trans (chl F c fun y hy => (hB.mezhdu y hy).1), ?_, ?_, fun j hj => (mQ _).1 (R.raznosti j (by omega)), ?_⟩
  · exact R.kratnoS _ ((mA E a _).2 (by rwa [add_sub_cancel])) (by have := hA.mezhdu x hx; omega) (by omega)
  · exact R.kratnoT _ ((mA F c _).2 (by rwa [add_sub_cancel])) (by have := hB.mezhdu y hy; omega) (by omega)
  · rw [← dy]; have := R.dyryS; omega
  · rw [← dy]; have := R.dyryT; omega
  · have q1 := R.schet
    have q2 := dm (otstupy 1 a E) ((N : ℤ) - 8 - 2 * p) (yadro (otstupy 1 a E) (otstupy 1 c F) P l d L + 1) (by omega)
    have q3 := dm (otstupy 1 c F) ((N : ℤ) - 8 - 2 * p) (yadro (otstupy 1 a E) (otstupy 1 c F) P l d L + 1) (by omega)
    have q4 : (((zanSummy k C).filter fun u => a + c ≤ u ∧ u ≤ a + c + ((N : ℤ) - 9 - 2 * p) * d).card : ℤ) ≤
        summ P 0 (yadro (otstupy 1 a E) (otstupy 1 c F) P l d L * d + 1) := by
      rw [sP]
      have := mul_le_mul_of_nonneg_right hJ' R.shag.le
      exact Int.ofNat_le.2 (card_le_card fun u hu => by have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, by omega⟩)
    rw [dy] at q2 q3
    omega

end Granica.Porog
