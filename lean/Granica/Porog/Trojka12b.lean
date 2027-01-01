import Granica.Porog.Trojka12a

/-!
# Теорема 12: тройка строк после промежутка (`poisk16-usileniya/ugol/ITOG3.md`, раздел 2), усиленный вид

Строки `f`, `f+d` свободны, дальше решётка f+jd не слишком редкая (ρ = p/q), ниже `f` не больше i свободных строк, а в каждом
классе по модулю 2d между `c` и `f` занято не меньше девяти. Тогда это не нарушитель, если i не слишком велико
(`trojka12`, `net_trojki`, `net_reshetki_posle_promezhutka`).

Чем это сильнее текста (i до 190 вместо 85 при сплошной решётке, d = 1):
* считаем на строке `f` сразу разности и суммы: их вместе |E| + (потери строки `f`), то есть не меньше 2k. В тексте считались
  только разности, не меньше k - 4,5 - 1,5i. Оборваны и левые хвосты разностей, и правые хвосты сумм: строки-то одни и те же;
* потери строки `f` входят в обе части и при ρ = 1 сокращаются;
* внутренних разностей и сумм вместе не больше ρ(L + 2L') + 2d, где L, L' потери строк `f` и `f+d` (`kuski_dva`), а не
  2ρ(L + L') + 2d: на строке `f` единицы потерь двух видов разные;
* строки ниже `f`, накрытые суммами слева или разностями справа, бесплатны (теорема 12а текста), и хвосты от них тоже короче.
-/

namespace Granica.Porog

open Finset

/-! ## Номера мест (повторено из `KrajBez2.lean`, там это закрыто) -/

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

/-! ## Единицы потерь -/

/-- Столбцы класса `r` по модулю `m` между `a` и `b`. -/
private def klS (a b m r : ℤ) : Finset ℤ := (Icc a b).filter fun x => m ∣ x - r

/-- Занятые столбцы из `S`, на которых строка `y` накрыта разностью. -/
private def edR (E V S : Finset ℤ) (y : ℤ) : Finset ℤ := S.filter fun p => y - p ∈ V ∧ p ∉ E
/-- Занятые столбцы из `S`, на которых строка `y` накрыта суммой. -/
private def edS (E U S : Finset ℤ) (y : ℤ) : Finset ℤ := S.filter fun p => p + y ∈ U ∧ p ∉ E
/-- Места из `S`, где на строке `y` заняты и сумма, и разность. -/
private def edO (U V S : Finset ℤ) (y : ℤ) : Finset ℤ := S.filter fun p => y - p ∈ V ∧ p + y ∈ U

private lemma card_ind (S : Finset ℤ) (P : ℤ → Prop) [DecidablePred P] : ((S.filter P).card : ℤ) = ∑ p ∈ S, if P p then 1 else 0 := by
  rw [card_filter]; push_cast; rfl

/-- На нижней строке единицы двух видов разные. -/
private lemma vmest_f {E F U V : Finset ℤ} (hN : Nakryto E F U V) (S : Finset ℤ) {y : ℤ} (hy : y ∈ F) :
    ((edR E V S y).card : ℤ) + (edS E U S y).card ≤ ∑ p ∈ S, otkl E U V y p := by
  unfold edR edS
  rw [card_ind, card_ind, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have h := fun hp => hN p hp y hy
  unfold otkl ind
  by_cases h1 : p + y ∈ U <;> by_cases h2 : y - p ∈ V <;> by_cases h3 : p ∈ E <;> simp_all

/-- На верхней строке одна потеря служит не больше двух раз. -/
private lemma vmest_fd {E F U V : Finset ℤ} (hN : Nakryto E F U V) (S : Finset ℤ) {y : ℤ} (hy : y ∈ F) :
    ((edR E V S y).card : ℤ) + (edS E U S y).card + 2 * (edO U V S y).card ≤ 2 * ∑ p ∈ S, otkl E U V y p := by
  unfold edR edS edO
  rw [card_ind, card_ind, card_ind, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have h := fun hp => hN p hp y hy
  unfold otkl ind
  by_cases h1 : p + y ∈ U <;> by_cases h2 : y - p ∈ V <;> by_cases h3 : p ∈ E <;> simp_all

/-- Для одного вида кусков хватает и одного раза. -/
private lemma vmest_fd1 {E F U V : Finset ℤ} (hN : Nakryto E F U V) (S : Finset ℤ) {y : ℤ} (hy : y ∈ F) :
    ((edR E V S y).card : ℤ) + (edO U V S y).card ≤ ∑ p ∈ S, otkl E U V y p := by
  unfold edR edO
  rw [card_ind, card_ind, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have h := fun hp => hN p hp y hy
  unfold otkl ind
  by_cases h1 : p + y ∈ U <;> by_cases h2 : y - p ∈ V <;> by_cases h3 : p ∈ E <;> simp_all

/-- **Одна сторона.** Внутренних разностей класса `r`, стоящих не у самого правого края, не больше ρ·(число единиц). -/
private theorem odna_storona {E F U V : Finset ℤ} {a b f d p q r ℓ : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hf : f ∈ F)
    (hfd : f + d ∈ F) (hp : 0 ≤ p) (hℓ : potK E U V a b f (2 * d) r + potK E U V a b (f + d) (2 * d) (r + d) ≤ ℓ)
    (hρ : CenaDo F f d p q ℓ) :
    q * ((vnK V a b f d r).filter fun x => x ≤ b - d).card ≤
      p * ((edR E V (klS a b (2 * d) r) f).card + (edR E V (klS a b (2 * d) (r + d)) (f + d)).card
        + (edO U V (klS a b (2 * d) (r + d)) (f + d)).card) := by
  classical
  set S₁ := klS a b (2 * d) r with hS₁
  set S₂ := klS a b (2 * d) (r + d) with hS₂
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
  set X' := X.filter fun x => x ≤ b - d with hX'
  set G := X'.filter fun x => f + (n x + 2) * d ∈ F with hG
  have mG : ∀ x ∈ G, x ∈ X ∧ x ≤ b - d ∧ f + (n x + 2) * d ∈ F := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    exact ⟨h3, h4, h2⟩
  have hg : ∀ x ∈ X, a ≤ x - d * n x - d ∧ x - d * n x ≤ x := fun x hx => by
    have h := hn x hx
    have h1 := h.lev
    have h2 : 0 ≤ d * n x := mul_nonneg (by omega) h.neotr
    rw [show x - 2 * d * (n x + 1) = x - 2 * (d * n x) - 2 * d by ring] at h1
    omega
  -- хорошее место: занятый столбец x-dn (на строке f или f+d), иначе место x+d строки f+d, где заняты и сумма, и разность
  have eA : ((G.filter fun x => x - d * n x ∉ E).filter fun x => n x % 2 = 0).card ≤ (edR E V S₁ f).card := by
    refine card_le_card_of_injOn (fun x => x - d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · obtain ⟨hx1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hx, hE⟩ := mem_filter.1 hx1
      obtain ⟨h3, h4, _⟩ := mG x hx
      have h := hn x h3
      have := hg x h3; have := hXg x h3; have := h.neotr
      obtain ⟨m, hm⟩ : ∃ m, n x = 2 * m := ⟨n x / 2, by omega⟩
      have e : x - d * n x = x - 2 * d * m := by rw [hm]; ring
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), ?_⟩, ?_, hE⟩)
      · dsimp only
        rw [e, show x - 2 * d * m - r = x - r - 2 * d * m by ring]
        exact dvd_sub (hXv x h3).2 (dvd_mul_right _ _)
      · dsimp only; rw [e]; exact h.zan m (by omega) (by omega)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hx')
      exact nomer_stolb (hn x (mG x (mem_filter.1 h1).1).1) (hn x' (mG x' (mem_filter.1 h3).1).1) he (by omega)
  have eB : ((G.filter fun x => x - d * n x ∉ E).filter fun x => ¬ n x % 2 = 0).card ≤ (edR E V S₂ (f + d)).card := by
    refine card_le_card_of_injOn (fun x => x - d * n x) (fun x hx => ?_) (fun x hx x' hx' he => ?_)
    · obtain ⟨hx1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hx, hE⟩ := mem_filter.1 hx1
      obtain ⟨h3, h4, _⟩ := mG x hx
      have h := hn x h3
      have := hg x h3; have := hXg x h3; have := h.neotr
      obtain ⟨m, hm⟩ : ∃ m, n x = 2 * m + 1 := ⟨n x / 2, by omega⟩
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), ?_⟩, ?_, hE⟩)
      · dsimp only
        rw [show x - d * n x - (r + d) = x - r - 2 * d * (m + 1) by rw [hm]; ring]
        exact dvd_sub (hXv x h3).2 (dvd_mul_right _ _)
      · dsimp only
        rw [show f + d - (x - d * n x) = f - (x - 2 * d * (m + 1)) by rw [hm]; ring]
        exact h.zan (m + 1) (by omega) (by omega)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hx')
      exact nomer_stolb (hn x (mG x (mem_filter.1 h1).1).1) (hn x' (mG x' (mem_filter.1 h3).1).1) he (by omega)
  have eO : (G.filter fun x => ¬ x - d * n x ∉ E).card ≤ (edO U V S₂ (f + d)).card := by
    refine card_le_card_of_injOn (fun x => x + d) (fun x hx => ?_) (fun x _ x' _ he => add_left_injective _ he)
    obtain ⟨hx, hE⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨h3, h4, h5⟩ := mG x hx
    have h := hn x h3
    have := hXg x h3
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 (by dsimp only; omega), ?_⟩, ?_, ?_⟩)
    · dsimp only
      rw [show x + d - (r + d) = x - r by ring]
      exact (hXv x h3).2
    · dsimp only
      rw [show f + d - (x + d) = f - x by ring]
      simpa using h.zan 0 le_rfl h.neotr
    · dsimp only
      rcases hN _ (not_not.1 hE) _ h5 with hu | hu
      · rwa [show x + d + (f + d) = x - d * n x + (f + (n x + 2) * d) by ring]
      · refine absurd hu ?_
        rw [show f + (n x + 2) * d - (x - d * n x) = f - (x - 2 * d * (n x + 1)) by ring]
        exact h.svob
  have g1 := card_filter_add_card_filter_not (s := G) (fun x => x - d * n x ∉ E)
  have g2 := card_filter_add_card_filter_not (s := G.filter fun x => x - d * n x ∉ E) (fun x => n x % 2 = 0)
  have hGed : (G.card : ℤ) ≤ (edR E V S₁ f).card + (edR E V S₂ (f + d)).card + (edO U V S₂ (f + d)).card := by omega
  have hGl : (G.card : ℤ) ≤ ℓ := by
    have v1 := vmest_f hN S₁ hf
    have v2 := vmest_fd1 hN S₂ hfd
    have e1 : potK E U V a b f (2 * d) r = ∑ p ∈ S₁, otkl E U V f p := rfl
    have e2 : potK E U V a b (f + d) (2 * d) (r + d) = ∑ p ∈ S₂, otkl E U V (f + d) p := rfl
    omega
  -- в куске с началом z из N мест ровно c(N) хороших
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
  exact itog.trans (mul_le_mul_of_nonneg_left hGed hp)

/-! ## Разности и суммы вместе -/

/-- Внутренние суммы одного класса столбцов. -/
def vnKS (U : Finset ℤ) (a b f d r : ℤ) : Finset ℤ := (vnutrSum U a b f d).filter fun x => 2 * d ∣ x - r

private lemma otr_kol {A B : Finset ℤ} (h : ∀ x, x ∈ A ↔ -x ∈ B) : A.card = B.card := by
  rw [← otr_card B]; congr 1; ext x; rw [h, otr_mem]

/-- **Куски двух видов вместе, один класс.** Внутренних разностей класса `r` не у правого края и внутренних сумм этого класса
не у левого края вместе не больше ρ(L + 2L'), где L потери строки `f` на классе `r`, L' потери строки `f+d` на классе `r+d`. -/
theorem kuski_dva_klass {E F U V : Finset ℤ} {a b f d p q ℓ : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hf : f ∈ F)
    (hfd : f + d ∈ F) (hp : 0 ≤ p) (r : ℤ) (hℓ : potK E U V a b f (2 * d) r + potK E U V a b (f + d) (2 * d) (r + d) ≤ ℓ)
    (hρ : CenaDo F f d p q ℓ) :
    q * (((vnK V a b f d r).filter fun x => x ≤ b - d).card + ((vnKS U a b f d r).filter fun x => a + d ≤ x).card) ≤
      p * (potK E U V a b f (2 * d) r + 2 * potK E U V a b (f + d) (2 * d) (r + d)) := by
  have h1 := odna_storona hN hd hf hfd hp hℓ hρ
  -- отражение столбцов: классы r и r+d переходят в -r и -r+d
  have kl : ∀ x s s' : ℤ, 2 * d ∣ s + s' → (2 * d ∣ x - s ↔ 2 * d ∣ -x - s') := fun x s s' hs => by
    constructor
    · intro h; have := dvd_add h hs; rw [show x - s + (s + s') = -(-x - s') by ring] at this; exact (dvd_neg).1 this
    · intro h; have := dvd_add h hs; rw [show -x - s' + (s + s') = -(x - s) by ring] at this; exact (dvd_neg).1 this
  have s1 : 2 * d ∣ r + -r := by rw [add_neg_cancel]; exact dvd_zero _
  have s2 : 2 * d ∣ r + d + (-r + d) := ⟨1, by ring⟩
  have pot : ∀ y s s', 2 * d ∣ s + s' → potK (otr E) V U (-b) (-a) y (2 * d) s' = potK E U V a b y (2 * d) s := fun y s s' hs => by
    unfold potK
    rw [show (Icc (-b) (-a)).filter (fun x => 2 * d ∣ x - s') = otr ((Icc a b).filter fun x => 2 * d ∣ x - s) from ?_, otr_sum]
    · exact sum_congr rfl fun x _ => otr_otkl E U V y x
    · ext x; rw [otr_mem, mem_filter, mem_filter, mem_Icc, mem_Icc, kl (-x) s s' hs, neg_neg]
      exact and_congr_left fun _ => by omega
  have h2 := odna_storona (a := -b) (b := -a) (r := -r) (otr_nakryto hN) hd hf hfd hp (ℓ := ℓ)
    (by rw [pot f r (-r) s1, pot (f + d) (r + d) (-r + d) s2]; exact hℓ) hρ
  have c1 : ((vnK U (-b) (-a) f d (-r)).filter fun x => x ≤ -a - d).card = ((vnKS U a b f d r).filter fun x => a + d ≤ x).card :=
    otr_kol fun x => by
      simp only [vnK, vnKS, vnutr, vnutrSum, mestaRaz, mem_filter, mem_Icc]
      rw [kl (-x) r (-r) s1, neg_neg, show -x + f = f - x by ring]
      constructor
      · rintro ⟨⟨⟨⟨e1, e2⟩, w, e3, e4, e5⟩, e6⟩, e7⟩
        exact ⟨⟨⟨by omega, e2, -w, by omega, by rwa [show -w - -x = x - w by ring], by rwa [show -w + f = f - w by ring]⟩, e6⟩, by omega⟩
      · rintro ⟨⟨⟨e1, e2, w, e3, e4, e5⟩, e6⟩, e7⟩
        exact ⟨⟨⟨⟨by omega, e2⟩, -w, by omega, by rwa [show x - -w = w - -x by ring], by rwa [show f - -w = w + f by ring]⟩, e6⟩, by omega⟩
  have kS : ∀ x s s', 2 * d ∣ s + s' → (x ∈ klS (-b) (-a) (2 * d) s' ↔ -x ∈ klS a b (2 * d) s) := fun x s s' hs => by
    unfold klS
    rw [mem_filter, mem_filter, mem_Icc, mem_Icc, kl (-x) s s' hs, neg_neg]
    exact and_congr_left fun _ => by omega
  have c2 : ∀ y s s', 2 * d ∣ s + s' → (edR (otr E) U (klS (-b) (-a) (2 * d) s') y).card = (edS E U (klS a b (2 * d) s) y).card :=
    fun y s s' hs => otr_kol fun x => by
      unfold edR edS
      rw [mem_filter, mem_filter, kS x s s' hs, otr_mem, show -x + y = y - x by ring]
  have c3 : ∀ y s s', 2 * d ∣ s + s' → (edO V U (klS (-b) (-a) (2 * d) s') y).card = (edO U V (klS a b (2 * d) s) y).card :=
    fun y s s' hs => otr_kol fun x => by
      unfold edO
      rw [mem_filter, mem_filter, kS x s s' hs, show -x + y = y - x by ring, show y - -x = x + y by ring]
      exact and_congr_right fun _ => and_comm
  rw [c1, c2 f r (-r) s1, c2 (f + d) (r + d) (-r + d) s2, c3 (f + d) (r + d) (-r + d) s2] at h2
  have v1 := vmest_f hN (klS a b (2 * d) r) hf
  have v2 := vmest_fd hN (klS a b (2 * d) (r + d)) hfd
  have e1 : potK E U V a b f (2 * d) r = ∑ p ∈ klS a b (2 * d) r, otkl E U V f p := rfl
  have e2 : potK E U V a b (f + d) (2 * d) (r + d) = ∑ p ∈ klS a b (2 * d) (r + d), otkl E U V (f + d) p := rfl
  rw [e1, e2]
  have h3 := mul_le_mul_of_nonneg_left (add_le_add v1 v2) hp
  linarith

/-! ## Сложение по классам -/

private lemma ostatok (x m r₀ : ℤ) (hm : 1 ≤ m) : (x - r₀) % m ∈ Ico 0 m ∧ m ∣ x - (r₀ + (x - r₀) % m) :=
  ⟨mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
    ⟨(x - r₀) / m, by have := Int.mul_ediv_add_emod (x - r₀) m; linarith⟩⟩

private lemma odin_ostatok {x m r₀ σ : ℤ} (hσ : σ ∈ Ico 0 m) (h : m ∣ x - (r₀ + σ)) : (x - r₀) % m = σ := by
  have hσ := mem_Ico.1 hσ
  rw [← Int.emod_eq_of_lt hσ.1 hσ.2]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by rwa [show x - r₀ - σ = x - (r₀ + σ) by ring]))

/-- Классы из набора `R` разбивают свою часть множества. -/
private lemma po_klassam (A : Finset ℤ) {m : ℤ} (hm : 1 ≤ m) (r₀ : ℤ) {R : Finset ℤ} (hR : R ⊆ Ico 0 m) (g : ℤ → ℤ) :
    ∑ σ ∈ R, ∑ x ∈ A.filter (fun x => m ∣ x - (r₀ + σ)), g x = ∑ x ∈ A.filter (fun x => (x - r₀) % m ∈ R), g x := by
  rw [← sum_fiberwise_of_maps_to (s := A.filter fun x => (x - r₀) % m ∈ R) (t := R) (g := fun x => (x - r₀) % m)
    fun x hx => (mem_filter.1 hx).2]
  refine sum_congr rfl fun σ hσ => sum_congr ?_ fun _ _ => rfl
  ext x; simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := odin_ostatok (hR hσ) h2
    exact ⟨⟨h1, h3 ▸ hσ⟩, h3⟩
  · rintro ⟨⟨h1, _⟩, h3⟩
    have := (ostatok x m r₀ hm).2
    rw [h3] at this
    exact ⟨h1, this⟩

private lemma card_po_klassam (A : Finset ℤ) {m : ℤ} (hm : 1 ≤ m) (r₀ : ℤ) {R : Finset ℤ} (hR : R ⊆ Ico 0 m) :
    ∑ σ ∈ R, ((A.filter fun x => m ∣ x - (r₀ + σ)).card : ℤ) = (A.filter fun x => (x - r₀) % m ∈ R).card := by
  have h := po_klassam A hm r₀ hR fun _ => 1
  simpa using h

/-! ## Двусторонний счёт -/

/-- Места строки `f`, накрытые суммами. -/
def mestaSum (U : Finset ℤ) (a b f : ℤ) : Finset ℤ := (Icc a b).filter fun x => x + f ∈ U

/-- Хвосты разностей: места с разностью, не лежащие во внутренних кусках. -/
def hvRaz (V : Finset ℤ) (a b f d : ℤ) : Finset ℤ := mestaRaz V a b f \ vnutr V a b f d
/-- Хвосты сумм, от правого края. -/
def hvSum (U : Finset ℤ) (a b f d : ℤ) : Finset ℤ := mestaSum U a b f \ vnutrSum U a b f d

/-- **Один класс столбцов.** Свободных столбцов класса `r` по модулю 2d не больше, чем мест этого класса в хвостах разностей и
сумм, плюс (ρ-1)L + 2ρL' и плюс крайние места. Здесь достаточно, чтобы оборвались хвосты одного этого класса. -/
theorem trojka_klass {E F U V : Finset ℤ} {a b f d p q ℓ : ℤ} (hN : Nakryto E F U V) (hE : ∀ x ∈ E, a ≤ x ∧ x ≤ b) (hd : 1 ≤ d)
    (hf : f ∈ F) (hfd : f + d ∈ F) (hp : 0 ≤ p) (r : ℤ)
    (hℓ : potK E U V a b f (2 * d) r + potK E U V a b (f + d) (2 * d) (r + d) ≤ ℓ) (hρ : CenaDo F f d p q ℓ) :
    q * (E.filter fun x => 2 * d ∣ x - r).card ≤
      q * (((hvRaz V a b f d).filter fun x => 2 * d ∣ x - r).card + ((hvSum U a b f d).filter fun x => 2 * d ∣ x - r).card
        + (((vnutr V a b f d).filter fun x => ¬ x ≤ b - d).filter fun x => 2 * d ∣ x - r).card
        + (((vnutrSum U a b f d).filter fun x => ¬ a + d ≤ x).filter fun x => 2 * d ∣ x - r).card)
      + ((p - q) * potK E U V a b f (2 * d) r + 2 * (p * potK E U V a b (f + d) (2 * d) (r + d))) := by
  have h1 := kuski_dva_klass hN hd hf hfd hp r hℓ hρ
  -- разностей и сумм вместе |E| и ещё потери
  have h2 : potK E U V a b f (2 * d) r = (((mestaSum U a b f).filter fun x => 2 * d ∣ x - r).card : ℤ)
      + ((mestaRaz V a b f).filter fun x => 2 * d ∣ x - r).card - (E.filter fun x => 2 * d ∣ x - r).card := by
    unfold potK otkl
    rw [sum_sub_distrib, sum_add_distrib]
    have e : ∀ (A : Finset ℤ) (φ : ℤ → ℤ) (B : Finset ℤ), (∀ x, x ∈ B ↔ x ∈ Icc a b ∧ 2 * d ∣ x - r ∧ φ x ∈ A) →
        ∑ x ∈ (Icc a b).filter (fun x => 2 * d ∣ x - r), ind A (φ x) = B.card := fun A φ B hB => by
      have : B = ((Icc a b).filter fun x => 2 * d ∣ x - r).filter fun x => φ x ∈ A := by
        ext x; rw [hB, mem_filter, mem_filter, and_assoc]
      rw [this, card_ind]; rfl
    rw [e U (fun x => x + f) ((mestaSum U a b f).filter fun x => 2 * d ∣ x - r) fun x => by
        simp only [mestaSum, mem_filter]; tauto,
      e V (fun x => f - x) ((mestaRaz V a b f).filter fun x => 2 * d ∣ x - r) fun x => by
        simp only [mestaRaz, mem_filter]; tauto,
      e E (fun x => x) (E.filter fun x => 2 * d ∣ x - r) fun x => by
        rw [mem_filter, mem_Icc]; exact ⟨fun h => ⟨hE x h.1, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩]
  have raz : ∀ A B : Finset ℤ, B ⊆ A → (A.filter fun x => 2 * d ∣ x - r).card =
      ((A \ B).filter fun x => 2 * d ∣ x - r).card + (B.filter fun x => 2 * d ∣ x - r).card := fun A B h => by
    rw [← card_union_of_disjoint (disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 (mem_filter.1 h1).1).2 (mem_filter.1 h2).1),
      ← filter_union, sdiff_union_of_subset h]
  have r1 := raz (mestaRaz V a b f) (vnutr V a b f d) (filter_subset _ _)
  have r2 := raz (mestaSum U a b f) (vnutrSum U a b f d) fun x hx => by
    obtain ⟨e1, e2, _⟩ := mem_filter.1 hx; exact mem_filter.2 ⟨e1, e2⟩
  have kr : ∀ (A : Finset ℤ) (P : ℤ → Prop) [DecidablePred P], (A.filter fun x => 2 * d ∣ x - r).card =
      ((A.filter fun x => 2 * d ∣ x - r).filter P).card + ((A.filter fun x => ¬ P x).filter fun x => 2 * d ∣ x - r).card := fun A P _ => by
    rw [← card_filter_add_card_filter_not (s := A.filter fun x => 2 * d ∣ x - r) P]
    congr 2; ext x; simp only [mem_filter]; tauto
  have k1 := kr (vnutr V a b f d) fun x => x ≤ b - d
  have k2 := kr (vnutrSum U a b f d) fun x => a + d ≤ x
  unfold vnK vnKS at h1
  unfold hvRaz hvSum
  set x1 := (((vnutr V a b f d).filter fun x => 2 * d ∣ x - r).filter fun x => x ≤ b - d).card
  set x2 := (((vnutrSum U a b f d).filter fun x => 2 * d ∣ x - r).filter fun x => a + d ≤ x).card
  set L := potK E U V a b f (2 * d) r
  set L' := potK E U V a b (f + d) (2 * d) (r + d)
  have h3 : ((E.filter fun x => 2 * d ∣ x - r).card : ℤ) =
      (((mestaRaz V a b f \ vnutr V a b f d).filter fun x => 2 * d ∣ x - r).card + ((mestaSum U a b f \ vnutrSum U a b f d).filter fun x => 2 * d ∣ x - r).card
        + (((vnutr V a b f d).filter fun x => ¬ x ≤ b - d).filter fun x => 2 * d ∣ x - r).card
        + (((vnutrSum U a b f d).filter fun x => ¬ a + d ≤ x).filter fun x => 2 * d ∣ x - r).card) + (x1 + x2) - L := by omega
  rw [h3]
  linarith

/-- **Двусторонний счёт.** `R` набор классов столбцов по модулю 2d (отступы от `a`). Свободных столбцов из этих классов не
больше, чем мест в хвостах разностей и сумм этих классов, плюс (ρ-1)L + 2ρL' + 2d, где L, L' потери строк `f`, `f+d`. -/
theorem trojka_schet {E F U V : Finset ℤ} {a b f d p q ℓ : ℤ} {R : Finset ℤ} (hN : Nakryto E F U V) (hE : ∀ x ∈ E, a ≤ x ∧ x ≤ b)
    (hd : 1 ≤ d) (hf : f ∈ F) (hfd : f + d ∈ F) (hq : 0 ≤ q) (hqp : q ≤ p) (hR : R ⊆ Ico 0 (2 * d))
    (hℓ : potStr E U V a b f + potStr E U V a b (f + d) ≤ ℓ) (hρ : CenaDo F f d p q ℓ) :
    q * (E.filter fun x => (x - a) % (2 * d) ∈ R).card ≤
      q * (((hvRaz V a b f d).filter fun x => (x - a) % (2 * d) ∈ R).card + ((hvSum U a b f d).filter fun x => (x - a) % (2 * d) ∈ R).card)
      + (p - q) * potStr E U V a b f + 2 * (p * potStr E U V a b (f + d)) + 2 * (q * d) := by
  have hm : 1 ≤ 2 * d := by omega
  have h := sum_le_sum fun σ (_ : σ ∈ R) => trojka_klass hN hE hd hf hfd (hq.trans hqp) (a + σ)
    ((add_le_add (potK_le hN hf a b (2 * d) (a + σ)) (potK_le hN hfd a b (2 * d) (a + σ + d))).trans hℓ) hρ
  rw [← mul_sum, card_po_klassam E hm a hR, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    card_po_klassam _ hm a hR, card_po_klassam _ hm a hR, card_po_klassam _ hm a hR, card_po_klassam _ hm a hR, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum] at h
  have e1 : ∑ σ ∈ R, potK E U V a b f (2 * d) (a + σ) ≤ potStr E U V a b f := by
    have := po_klassam (Icc a b) hm a hR (otkl E U V f)
    refine (le_of_eq this).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => otkl_ge hN hf x)
  have e2 : ∑ σ ∈ R, potK E U V a b (f + d) (2 * d) (a + σ + d) ≤ potStr E U V a b (f + d) := by
    have h1 := po_klassam (Icc a b) hm (a + d) hR (otkl E U V (f + d))
    refine (le_of_eq ((sum_congr rfl fun σ _ => ?_).trans h1)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => otkl_ge hN hfd x)
    rw [show a + σ + d = a + d + σ by ring]; rfl
  have k1 : (((vnutr V a b f d).filter fun x => ¬ x ≤ b - d).filter fun x => (x - a) % (2 * d) ∈ R).card ≤ (Icc (b - d + 1) b).card :=
    card_le_card fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_filter.1 hx).1
      have := mem_Icc.1 (mem_filter.1 (mem_filter.1 h1).1).1
      exact mem_Icc.2 (by omega)
  have k2 : (((vnutrSum U a b f d).filter fun x => ¬ a + d ≤ x).filter fun x => (x - a) % (2 * d) ∈ R).card ≤ (Icc a (a + d - 1)).card :=
    card_le_card fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_filter.1 hx).1
      have := mem_Icc.1 (mem_filter.1 h1).1
      exact mem_Icc.2 (by omega)
  rw [Int.card_Icc] at k1 k2
  have k3 := mul_le_mul_of_nonneg_left (show ((((vnutr V a b f d).filter fun x => ¬ x ≤ b - d).filter fun x => (x - a) % (2 * d) ∈ R).card : ℤ) +
    (((vnutrSum U a b f d).filter fun x => ¬ a + d ≤ x).filter fun x => (x - a) % (2 * d) ∈ R).card ≤ 2 * d by omega) hq
  have k4 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ p - q by omega)
  have k5 := mul_le_mul_of_nonneg_left e2 (hq.trans hqp)
  linarith

/-! ## Хвосты обрываются -/

/-- **Обрыв.** σ класс столбцов. Если в классе строк f-σ по модулю 2d между `c` и `f` занято не меньше девяти, хвост разностей
этого класса не доходит до угла (a, c). Если столько же занято в классе f-(b-a)+σ, не доходит до угла (b, c) хвост сумм. -/
theorem hvosty_oborvany {k : ℕ} {E F U V : Finset ℤ} {a b c t f d : ℤ} {R : Finset ℤ} (N : Nabor k E F U V a b c t) (hk : 31 ≤ k)
    (hf : f ∈ F) (hob : ∀ σ ∈ R, 9 ≤ ((Ioo c f).filter fun z => z ∉ F ∧ 2 * d ∣ z - (f - σ)).card ∧
      9 ≤ ((Ioo c f).filter fun z => z ∉ F ∧ 2 * d ∣ z - (f - (b - a) + σ)).card) :
    (∀ x ∈ (hvRaz V a b f d).filter fun x => (x - a) % (2 * d) ∈ R, x - a < f - c) ∧
      ∀ x ∈ (hvSum U a b f d).filter fun x => (x - a) % (2 * d) ∈ R, b - x < f - c := by
  have hN := N.lin.nakryto
  have hz := (zapas_linii N.lin (by omega)).2
  have w1 := card_le_card fun x hx => mem_Icc.2 (N.kE.mezhdu x hx)
  have w2 := card_le_card fun x hx => mem_Icc.2 (N.kF.mezhdu x hx)
  have r1 := N.lin.razA
  have r2 := N.lin.razB
  rw [Int.card_Icc] at w1 w2
  have ft := (N.kF.mezhdu f hf).2
  have dva := dva_stolbtsa lemma_poteri_kraya hN N.kE N.kF (by omega) (by omega)
  have pa := stolb_neotr hN N.kE.levyj c t
  have pb := stolb_neotr hN N.kE.pravyj c t
  -- девять занятых строк, на которых столбец x накрыт, это девять его потерь
  have mnogo : ∀ x ∈ E, potStolb F U V c t x ≤ 8 → ∀ r : ℤ, 9 ≤ ((Ioo c f).filter fun z => z ∉ F ∧ 2 * d ∣ z - r).card →
      (∀ z ∈ (Ioo c f).filter fun z => z ∉ F ∧ 2 * d ∣ z - r, x + z ∈ U ∨ z - x ∈ V) → False := fun x hx h8 r h9 hr => by
    have h1 := mesta_potK (a := c) (b := t) (m := 1) (r := 0) (X := (Ioo c f).filter fun z => z ∉ F ∧ 2 * d ∣ z - r)
      (nakryto_obmen hN) hx (fun z hz => by
        have := mem_Ioo.1 (mem_filter.1 hz).1; exact ⟨by omega, by omega, one_dvd _⟩) fun z hz =>
        ⟨(mem_filter.1 hz).2.1, by rw [otr_mem, neg_sub, add_comm]; exact hr z hz⟩
    have h2 := potK_le (nakryto_obmen hN) hx c t 1 0
    rw [potStr_obmen] at h2
    omega
  have del : ∀ x : ℤ, 2 * d ∣ x - a - (x - a) % (2 * d) := fun x => ⟨(x - a) / (2 * d), by
    have := Int.mul_ediv_add_emod (x - a) (2 * d); linarith⟩
  constructor
  · intro x hx
    by_contra hc
    obtain ⟨hx, hxR⟩ := mem_filter.1 hx
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    have hx' := mem_Icc.1 (mem_filter.1 h1).1
    refine mnogo a N.kE.levyj (by omega) _ (hob _ hxR).1 fun z hz => Or.inr ?_
    obtain ⟨h3, _, h5⟩ := mem_filter.1 hz
    have h3 := mem_Ioo.1 h3
    by_contra h4
    refine h2 (mem_filter.2 ⟨h1, a + f - z, mem_Icc.2 (by omega), Int.emod_eq_zero_of_dvd ?_, by rwa [show f - (a + f - z) = z - a by ring]⟩)
    have := dvd_add h5 (del x)
    rwa [show z - (f - (x - a) % (2 * d)) + (x - a - (x - a) % (2 * d)) = x - (a + f - z) by ring] at this
  · intro x hx
    by_contra hc
    obtain ⟨hx, hxR⟩ := mem_filter.1 hx
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    obtain ⟨h5, h6⟩ := mem_filter.1 h1
    have hx' := mem_Icc.1 h5
    refine mnogo b N.kE.pravyj (by omega) _ (hob _ hxR).2 fun z hz => Or.inl ?_
    obtain ⟨h3, _, h7⟩ := mem_filter.1 hz
    have h3 := mem_Ioo.1 h3
    by_contra h4
    refine h2 (mem_filter.2 ⟨h5, h6, b + z - f, mem_Icc.2 (by omega), Int.emod_eq_zero_of_dvd ?_, by rwa [sub_add_cancel]⟩)
    have := dvd_sub h7 (del x)
    rwa [show z - (f - (b - a) + (x - a) % (2 * d)) - (x - a - (x - a) % (2 * d)) = b + z - f - x by ring] at this

/-- **Сколько мест в оборванных хвостах.** Каждое место это строка ниже `f`, накрытая у столбца `a` разностью или у столбца
`b` суммой. Строки, накрытые слева суммой или справа разностью, не считаются, потерь на обоих столбцах не больше восьми. -/
theorem hvosty_malo {k : ℕ} {E F U V X₁ X₂ : Finset ℤ} {a b c t f : ℤ} (N : Nabor k E F U V a b c t) (hk : 31 ≤ k) (hf : f ∈ F)
    (hX₁ : X₁ ⊆ mestaRaz V a b f) (hX₂ : X₂ ⊆ mestaSum U a b f) (h : (∀ x ∈ X₁, x - a < f - c) ∧ ∀ x ∈ X₂, b - x < f - c) :
    (X₁.card : ℤ) + X₂.card ≤ 2 * (F.filter (· < f)).card
      - (U.filter fun u => a + c < u ∧ u < a + f).card - (V.filter fun v => c - b < v ∧ v < f - b).card + 8 := by
  have hN := N.lin.nakryto
  have hz := (zapas_linii N.lin (by omega)).2
  have w1 := card_le_card fun x hx => mem_Icc.2 (N.kE.mezhdu x hx)
  have w2 := card_le_card fun x hx => mem_Icc.2 (N.kF.mezhdu x hx)
  have r1 := N.lin.razA
  have r2 := N.lin.razB
  rw [Int.card_Icc] at w1 w2
  have hfc := N.kF.mezhdu f hf
  have dva := dva_stolbtsa lemma_poteri_kraya hN N.kE N.kF (by omega) (by omega)
  -- свободных строк от c (без неё) до f не больше, чем ниже f
  have fr : (((Ioc c f).filter fun z => z ∈ F).card : ℤ) ≤ (F.filter (· < f)).card := by
    rcases eq_or_lt_of_le hfc.1 with r | r
    · rw [r]; simp
    · have h1 : (Ioc c f).filter (fun z => z ∈ F) ⊆ insert f ((F.filter (· < f)).erase c) := fun z hz => by
        obtain ⟨z1, z2⟩ := mem_filter.1 hz
        have z1 := mem_Ioc.1 z1
        rcases eq_or_ne z f with e | e
        · exact mem_insert.2 (Or.inl e)
        · exact mem_insert_of_mem (mem_erase.2 ⟨by omega, mem_filter.2 ⟨z2, by omega⟩⟩)
      have h2 := (card_le_card h1).trans (card_insert_le _ _)
      have h3 := card_erase_add_one (mem_filter.2 ⟨N.kF.levyj, r⟩ : c ∈ F.filter (· < f))
      omega
  have kol : ∀ (A : Finset ℤ) (φ : ℤ → ℤ), ∑ z ∈ Ioc c f, ind A (φ z) = (((Ioc c f).filter fun z => φ z ∈ A).card : ℤ) := fun A φ => by
    rw [card_ind]; rfl
  have sub : Ioc c f ⊆ Icc c t := fun z hz => by have := mem_Ioc.1 hz; exact mem_Icc.2 (by omega)
  have st : ∀ x ∈ E, (((Ioc c f).filter fun z => x + z ∈ U).card : ℤ) + ((Ioc c f).filter fun z => z - x ∈ V).card
      - ((Ioc c f).filter fun z => z ∈ F).card ≤ potStolb F U V c t x := fun x hx => by
    rw [← kol U fun z => x + z, ← kol V fun z => z - x, ← kol F fun z => z, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum_of_subset_of_nonneg sub fun z _ _ => ?_
    have := fun hz => hN x hx z hz
    unfold ind
    by_cases e1 : x + z ∈ U <;> by_cases e2 : z - x ∈ V <;> by_cases e3 : z ∈ F <;> simp_all
  have sa := st a N.kE.levyj
  have sb := st b N.kE.pravyj
  have q1 : X₁.card ≤ ((Ioc c f).filter fun z => z - a ∈ V).card :=
    card_le_card_of_injOn (fun x => f - (x - a)) (fun x hx => by
      have h1 := mem_filter.1 (hX₁ (mem_coe.1 hx))
      have h2 := mem_Icc.1 h1.1
      have h3 := h.1 x hx
      exact mem_coe.2 (mem_filter.2 ⟨mem_Ioc.2 (by dsimp only; omega), by rw [show f - (x - a) - a = f - x by ring]; exact h1.2⟩))
      fun x _ y _ e => by dsimp only at e; omega
  have q2 : X₂.card ≤ ((Ioc c f).filter fun z => b + z ∈ U).card :=
    card_le_card_of_injOn (fun x => f - (b - x)) (fun x hx => by
      have h1 := mem_filter.1 (hX₂ (mem_coe.1 hx))
      have h2 := mem_Icc.1 h1.1
      have h3 := h.2 x hx
      exact mem_coe.2 (mem_filter.2 ⟨mem_Ioc.2 (by dsimp only; omega), by rw [show b + (f - (b - x)) = x + f by ring]; exact h1.2⟩))
      fun x _ y _ e => by dsimp only at e; omega
  have q3 : (U.filter fun u => a + c < u ∧ u < a + f).card ≤ ((Ioc c f).filter fun z => a + z ∈ U).card :=
    card_le_card_of_injOn (fun u => u - a) (fun u hu => by
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hu)
      exact mem_coe.2 (mem_filter.2 ⟨mem_Ioc.2 (by dsimp only; omega), by rwa [add_sub_cancel]⟩)) fun _ _ _ _ e => sub_left_injective e
  have q4 : (V.filter fun v => c - b < v ∧ v < f - b).card ≤ ((Ioc c f).filter fun z => z - b ∈ V).card :=
    card_le_card_of_injOn (fun v => v + b) (fun v hv => by
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hv)
      exact mem_coe.2 (mem_filter.2 ⟨mem_Ioc.2 (by dsimp only; omega), by rwa [add_sub_cancel_right]⟩)) fun _ _ _ _ e => add_left_injective b e
  omega

/-! ## Теорема 12 -/

/-- **Теорема 12, общий вид с живыми классами.** Строки `f`, `f+d` свободны. Ниже `f` не больше i свободных строк, ниже `f+d`
не больше i'. Из строк ниже `f` не меньше α накрыто у столбца `a` суммами и не меньше β у столбца `b` разностями (для `f+d`
это α', β'; всегда можно взять нули). Решётка f+jd не реже ρ = p/q при потерях до 16+2(i-α-β)+2(i'-α'-β'). `R` классы столбцов,
хвосты которых оборваны с обеих сторон, в остальных классах не больше M свободных столбцов. Тогда верно неравенство (*);
если оно неверно, это не нарушитель. -/
theorem trojka12_zhivye {k : ℕ} {E F U V : Finset ℤ} {a b c t f d p q i i' α β α' β' M : ℤ} {R : Finset ℤ}
    (N : Nabor k E F U V a b c t) (hk : 31 ≤ k) (hd : 1 ≤ d) (hf : f ∈ F) (hfd : f + d ∈ F) (hft : f + d < t) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hi : ((F.filter (· < f)).card : ℤ) ≤ i) (hi' : ((F.filter (· < f + d)).card : ℤ) ≤ i')
    (hα : α ≤ (U.filter fun u => a + c < u ∧ u < a + f).card) (hβ : β ≤ (V.filter fun v => c - b < v ∧ v < f - b).card)
    (hα' : α' ≤ (U.filter fun u => a + c < u ∧ u < a + (f + d)).card)
    (hβ' : β' ≤ (V.filter fun v => c - b < v ∧ v < f + d - b).card)
    (hρ : CenaDo F f d p q (16 + 2 * (i - α - β) + 2 * (i' - α' - β'))) (hR : R ⊆ Ico 0 (2 * d))
    (hob : ∀ σ ∈ R, 9 ≤ ((Ioo c f).filter fun z => z ∉ F ∧ 2 * d ∣ z - (f - σ)).card ∧
      9 ≤ ((Ioo c f).filter fun z => z ∉ F ∧ 2 * d ∣ z - (f - (b - a) + σ)).card)
    (hM : ((E.filter fun x => ¬ (x - a) % (2 * d) ∈ R).card : ℤ) ≤ M) :
    q * (2 * k - M) ≤ q * (2 * i - α - β + 8) + (p - q) * (8 + 2 * (i - α - β)) + 2 * (p * (8 + 2 * (i' - α' - β'))) + 2 * (q * d) := by
  have hN := N.lin.nakryto
  have hz := (zapas_linii N.lin (by omega)).2
  have w1 := card_le_card fun x hx => mem_Icc.2 (N.kE.mezhdu x hx)
  have r1 := N.lin.razA
  rw [Int.card_Icc] at w1
  have pusto : ∀ x y, DyryStolbtsa F U V x y t ∅ := fun x y z hz => absurd hz (notMem_empty z)
  have l1 := poteri_stroki hN N.kE N.kF (by omega) hf (by omega) (pusto a f) (pusto b f)
  have l2 := poteri_stroki hN N.kE N.kF (by omega) hfd hft (pusto a _) (pusto b _)
  rw [card_empty] at l1 l2
  push_cast at l1 l2
  have mi : ∀ y, ((U.filter fun u => a + c < u ∧ u < a + y).card : ℤ) + (V.filter fun v => c - b < v ∧ v < y - b).card ≤ mimo U V a b y t :=
    fun y => by
      unfold mimo
      exact add_le_add (Int.ofNat_le.2 (card_le_card fun u hu => by
        have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, Or.inl this.2.2⟩)) (Int.ofNat_le.2 (card_le_card fun v hv => by
        have := mem_filter.1 hv; exact mem_filter.2 ⟨this.1, Or.inl this.2.2⟩))
  have m1 := mi f
  have m2 := mi (f + d)
  have h1 := trojka_schet hN N.kE.mezhdu hd hf hfd hq hqp hR (by omega) hρ
  have h2 := hvosty_malo (X₁ := (hvRaz V a b f d).filter fun x => (x - a) % (2 * d) ∈ R)
    (X₂ := (hvSum U a b f d).filter fun x => (x - a) % (2 * d) ∈ R) N hk hf ((filter_subset _ _).trans sdiff_subset)
    ((filter_subset _ _).trans sdiff_subset)
    (hvosty_oborvany (d := d) N hk hf hob)
  have h0 := card_filter_add_card_filter_not (s := E) fun x => (x - a) % (2 * d) ∈ R
  have h3 := mul_le_mul_of_nonneg_left (show 2 * (k : ℤ) - M ≤ (E.filter fun x => (x - a) % (2 * d) ∈ R).card by omega) hq
  have h4 := mul_le_mul_of_nonneg_left (show (((hvRaz V a b f d).filter fun x => (x - a) % (2 * d) ∈ R).card : ℤ) +
    ((hvSum U a b f d).filter fun x => (x - a) % (2 * d) ∈ R).card ≤ 2 * i - α - β + 8 by omega) hq
  have h5 := mul_le_mul_of_nonneg_left (show potStr E U V a b f ≤ 8 + 2 * (i - α - β) by omega) (show 0 ≤ p - q by omega)
  have h6 := mul_le_mul_of_nonneg_left (show potStr E U V a b (f + d) ≤ 8 + 2 * (i' - α' - β') by omega) (hq.trans hqp)
  linarith

/-- **Теорема 12, усиленная.** То же, когда в каждом классе строк по модулю 2d между `c` и `f` занято не меньше девяти: тогда
оборваны все хвосты. -/
theorem trojka12 {k : ℕ} {E F U V : Finset ℤ} {a b c t f d p q i i' α β α' β' : ℤ} (N : Nabor k E F U V a b c t) (hk : 31 ≤ k)
    (hd : 1 ≤ d) (hf : f ∈ F) (hfd : f + d ∈ F) (hft : f + d < t) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hi : ((F.filter (· < f)).card : ℤ) ≤ i) (hi' : ((F.filter (· < f + d)).card : ℤ) ≤ i')
    (hα : α ≤ (U.filter fun u => a + c < u ∧ u < a + f).card) (hβ : β ≤ (V.filter fun v => c - b < v ∧ v < f - b).card)
    (hα' : α' ≤ (U.filter fun u => a + c < u ∧ u < a + (f + d)).card)
    (hβ' : β' ≤ (V.filter fun v => c - b < v ∧ v < f + d - b).card)
    (hρ : CenaDo F f d p q (16 + 2 * (i - α - β) + 2 * (i' - α' - β')))
    (hob : ∀ r : ℤ, 9 ≤ ((Ioo c f).filter fun z => z ∉ F ∧ 2 * d ∣ z - r).card) :
    q * (2 * k) ≤ q * (2 * i - α - β + 8) + (p - q) * (8 + 2 * (i - α - β)) + 2 * (p * (8 + 2 * (i' - α' - β'))) + 2 * (q * d) := by
  have h := trojka12_zhivye (M := 0) (R := Ico 0 (2 * d)) N hk hd hf hfd hft hq hqp hi hi' hα hβ hα' hβ' hρ subset_rfl
    (fun σ _ => ⟨hob _, hob _⟩) (by
      rw [filter_eq_empty_iff.2 fun x _ h => h (mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩)]; simp)
  rwa [sub_zero] at h

/-! ## Доска, любой край -/

/-- **Теорема 12 для доски.** Нарушитель, k ≥ 587, любой край, линии нумеруются от крайней свободной. Линии y и y+d свободны,
перед y ровно не больше i свободных, перед y+d не больше i'. Решётка y+jd не реже ρ = p/q: если среди y+jd, 2 ≤ j ≤ N+1,
свободно не больше 16+2i+2i', то N ≤ ρ·(их число). В каждом классе по модулю 2d между 0 и y занято не меньше девяти. Тогда
неверно, что 2k > 2i + 8 + (ρ-1)(8+2i) + 2ρ(8+2i') + 2d (здесь умножено на q). -/
theorem net_trojki (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (A : Finset ℤ)
    (hA : A = svobStroki k C ∨ A = svobStolbtsy k C) (σ a : ℤ) (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ A)
    (ha' : ∀ x ∈ A, 0 ≤ σ * (x - a)) (y d p q i i' : ℤ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hqp : q ≤ p) (h0 : a + σ * y ∈ A)
    (h1 : a + σ * (y + d) ∈ A) (hi : ((A.filter fun x => σ * (x - a) < y).card : ℤ) ≤ i)
    (hi' : ((A.filter fun x => σ * (x - a) < y + d).card : ℤ) ≤ i')
    (hρ : ∀ N : ℤ, 1 ≤ N → (((Icc 2 (N + 1)).filter fun j => a + σ * (y + j * d) ∈ A).card : ℤ) ≤ 16 + 2 * i + 2 * i' →
      q * N ≤ p * ((Icc 2 (N + 1)).filter fun j => a + σ * (y + j * d) ∈ A).card)
    (hob : ∀ r : ℤ, 9 ≤ ((Ioo 0 y).filter fun z => a + σ * z ∉ A ∧ 2 * d ∣ z - r).card)
    (h : q * (2 * i + 8) + (p - q) * (8 + 2 * i) + 2 * (p * (8 + 2 * i')) + 2 * (q * d) < q * (2 * k)) : False := by
  obtain ⟨E, F, U, V, a₀, b, c, t, N, g1, g2⟩ := kraj_est hk hC hA hσ ha ha'
  have i0 : 0 ≤ i := (Int.natCast_nonneg _).trans hi
  have i0' : 0 ≤ i' := (Int.natCast_nonneg _).trans hi'
  have e : ∀ j, c + y + j * d ∈ F ↔ a + σ * (y + j * d) ∈ A := fun j => by rw [add_assoc]; exact g1 _
  have hρ' : CenaDo F (c + y) d p q (16 + 2 * (i - 0 - 0) + 2 * (i' - 0 - 0)) := fun M h2 h3 => by
    unfold cena at h3 ⊢
    simp only [e] at h3 ⊢
    exact hρ M h2 (by omega)
  -- строка f+2d свободна: иначе цена одного места равна нулю
  have f2 : c + y + 2 * d ∈ F := by
    by_contra hc
    have h2 := hρ' 1 le_rfl
    have h3 : cena F (c + y) d 1 = 0 := by
      unfold cena
      rw [show (1 : ℤ) + 1 = 2 by norm_num, Icc_self, filter_singleton, ite_eq_right hc]; rfl
    rw [h3] at h2
    have := h2 (by omega)
    omega
  have ft := (N.nab.kF.mezhdu _ f2).2
  have n0 := fun (A B : Finset ℤ) => Int.natCast_nonneg (A ∩ B).card
  have hob' : ∀ r : ℤ, 9 ≤ ((Ioo c (c + y)).filter fun z => z ∉ F ∧ 2 * d ∣ z - r).card := fun r => by
    refine (hob (r - c)).trans (card_le_card_of_injOn (fun z => c + z) (fun z hz => ?_) fun _ _ _ _ h => add_right_injective c h)
    obtain ⟨z1, z2, z3⟩ := mem_filter.1 (mem_coe.1 hz)
    have z1 := mem_Ioo.1 z1
    exact mem_coe.2 (mem_filter.2 ⟨mem_Ioo.2 (by dsimp only; omega), fun h => z2 ((g1 z).1 h), by
      rwa [show c + z - r = z - (r - c) by ring]⟩)
  have := trojka12 (α := 0) (β := 0) (α' := 0) (β' := 0) N.nab (by omega) hd ((g1 y).2 h0) (by rw [add_assoc]; exact (g1 _).2 h1)
    (by omega) (by omega) hqp (by rw [g2]; exact hi) (by rw [add_assoc, g2]; exact hi') (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) hρ' hob'
  simp only [sub_zero] at this
  omega

/-- **Сплошная решётка после промежутка.** Нарушитель, k ≥ 587, любой край, d ≥ 1. Где-то между 0 и y есть 18d занятых линий
подряд. Тогда не могут быть свободны все линии y, y+d, ..., y+(18+2i+2i')d, где перед y не больше i свободных линий, перед
y+d не больше i', и i + 2i' + 12 + d < k. Если между y и y+d свободных нет, это i до (k-15-d)/3, при k = 587 и d = 1 до 190.
English: for n = 4k+1 ≥ 2349 and 2k+1 queens dominating the board without the parity condition, suppose that near an edge there
are 18d consecutive occupied lines and beyond them empty lines y, y+d, ..., y+(18+2i+2i')d, with at most i empty lines before y
and at most i' before y+d. Then i + 2i' + 12 + d ≥ k. No unproved hypotheses. -/
theorem net_reshetki_posle_promezhutka (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 587 ≤ k) (hC : Narushitel k C) (A : Finset ℤ)
    (hA : A = svobStroki k C ∨ A = svobStolbtsy k C) (σ a : ℤ) (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ A)
    (ha' : ∀ x ∈ A, 0 ≤ σ * (x - a)) (g y d i i' : ℤ) (hd : 1 ≤ d) (hg : 0 < g) (hgy : g + 18 * d ≤ y)
    (hpr : ∀ z, g ≤ z → z < g + 18 * d → a + σ * z ∉ A) (hi : ((A.filter fun x => σ * (x - a) < y).card : ℤ) ≤ i)
    (hi' : ((A.filter fun x => σ * (x - a) < y + d).card : ℤ) ≤ i')
    (hr : ∀ j : ℤ, 0 ≤ j → j ≤ 18 + 2 * i + 2 * i' → a + σ * (y + j * d) ∈ A) : (k : ℤ) ≤ i + 2 * i' + 12 + d := by
  have i0 : 0 ≤ i := (Int.natCast_nonneg _).trans hi
  have i0' : 0 ≤ i' := (Int.natCast_nonneg _).trans hi'
  by_contra hc
  refine net_trojki k C hk hC A hA σ a hσ ha ha' y d 1 1 i i' hd le_rfl le_rfl (by simpa using hr 0 le_rfl (by omega))
    (by simpa using hr 1 (by norm_num) (by omega)) hi hi' (fun M h1 h2 => ?_) (fun r => ?_) (by omega)
  · -- первые 17+2i+2i' строк решётки свободны все
    rw [one_mul, one_mul]
    set B := 18 + 2 * i + 2 * i' with hB
    rcases le_or_gt (M + 1) B with h3 | h3
    · rw [filter_true_of_mem fun j hj => by have := mem_Icc.1 hj; exact hr j (by omega) (by omega), Int.card_Icc]; omega
    · have h4 : (Icc 2 B).card ≤ ((Icc 2 (M + 1)).filter fun j => a + σ * (y + j * d) ∈ A).card := card_le_card fun j hj => by
        have := mem_Icc.1 hj; exact mem_filter.2 ⟨mem_Icc.2 (by omega), hr j (by omega) this.2⟩
      rw [Int.card_Icc] at h4
      omega
  · -- в 18d занятых линиях подряд по девять линий каждого класса
    have hd2 : (0 : ℤ) < 2 * d := by omega
    have e0 := Int.emod_nonneg (r - g) hd2.ne'
    have e1 := Int.emod_lt_of_pos (r - g) hd2
    have e2 := Int.mul_ediv_add_emod (r - g) (2 * d)
    have h1 : (Icc (0 : ℤ) 8).card ≤ ((Ioo 0 y).filter fun z => a + σ * z ∉ A ∧ 2 * d ∣ z - r).card := by
      refine card_le_card_of_injOn (fun j => g + (r - g) % (2 * d) + 2 * d * j) (fun j hj => ?_) fun _ _ _ _ h =>
        mul_left_cancel₀ hd2.ne' (add_left_cancel h)
      obtain ⟨j0, j1⟩ := mem_Icc.1 (mem_coe.1 hj)
      have m0 := mul_nonneg hd2.le j0
      have m1 : 2 * d * j ≤ 2 * d * 8 := mul_le_mul_of_nonneg_left j1 hd2.le
      refine mem_coe.2 (mem_filter.2 ⟨mem_Ioo.2 (by dsimp only; omega), hpr _ (by dsimp only; omega) (by dsimp only; omega), ?_⟩)
      exact ⟨j - (r - g) / (2 * d), by dsimp only; linarith⟩
    rwa [Int.card_Icc] at h1

end Granica.Porog
