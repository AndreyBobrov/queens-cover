import Granica.Porog.Osnova3
import Granica.Porog.Polovina

/-!
# Лемма 11 (закон параллелограмма), `LemmaZakon`

Текст для людей: `dokazatelstva/kraya.md`, лемма 11. Для каждого ферзя
2(2x-α)² + 2(2y-β)² = (2s-α-β)² + (2d-β+α)², где α = a₁+a₂, β = b₁+b₂. Слева сумма велика, потому что
занятых столбцов и строк много, справа мала, потому что почти все диагонали у центра.
-/

namespace Granica.Porog

open Finset

/-! ## Снизу: сумма квадратов по различным числам -/

/-- Сумма (2x-c)² по m различным целым x не меньше m(m²-1)/3. Убираем по два крайних числа. -/
private lemma niz_summa (c : ℤ) : ∀ (n : ℕ) (X : Finset ℤ), X.card = n →
    (n : ℤ) * ((n : ℤ) ^ 2 - 1) ≤ 3 * ∑ x ∈ X, (2 * x - c) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX
    have h0 : 0 ≤ ∑ x ∈ X, (2 * x - c) ^ 2 := sum_nonneg fun x _ => sq_nonneg _
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp <;> linarith
    · have hne : X.Nonempty := card_pos.1 (by omega)
      have hM := X.max'_mem hne
      have hm := X.min'_mem hne
      have hin : X ⊆ Icc (X.min' hne) (X.max' hne) := fun x hx =>
        mem_Icc.2 ⟨X.min'_le x hx, X.le_max' x hx⟩
      have hc := card_le_card hin
      rw [Int.card_Icc] at hc
      generalize X.max' hne = M at *
      generalize X.min' hne = m at *
      have hd : (n : ℤ) - 1 ≤ M - m := by omega
      have hmM : m ≠ M := by omega
      have hm' : m ∈ X.erase M := mem_erase.2 ⟨hmM, hm⟩
      have hk : ((X.erase M).erase m).card = n - 2 := by
        rw [card_erase_of_mem hm', card_erase_of_mem hM]; omega
      have h1 := ih (n - 2) (by omega) _ hk
      rw [← add_sum_erase X _ hM, ← add_sum_erase _ _ hm']
      generalize ∑ x ∈ (X.erase M).erase m, (2 * x - c) ^ 2 = q at *
      have hn : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      rw [hn] at h1
      have hn2 : (2 : ℤ) ≤ n := by exact_mod_cast h
      clear ih hin hc h0 hX hm hM hm' hk hne hn hmM h
      generalize (n : ℤ) = N at *
      have h2 : (N - 1) ^ 2 ≤ (M - m) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (2 * M - c + (2 * m - c))]

/-! ## Сверху: прямые у центра -/

/-- Сумма (2s-c)² по целым s с |2s-c| < 2R не больше 2R(4R²-1)/3. -/
private lemma centr_summa (c : ℤ) : ∀ (R : ℕ) (T : Finset ℤ), (∀ s ∈ T, |2 * s - c| < 2 * R) →
    3 * ∑ s ∈ T, (2 * s - c) ^ 2 ≤ 2 * R * (4 * (R : ℤ) ^ 2 - 1) := by
  intro R
  induction R with
  | zero =>
    intro T hT
    have : T = ∅ := eq_empty_of_forall_notMem fun s hs => by
      have := hT s hs; have := abs_nonneg (2 * s - c); push_cast at *; omega
    simp [this]
  | succ R ih =>
    intro T hT
    have h1 := ih (T.filter fun s => |2 * s - c| < 2 * R) fun s hs => (mem_filter.1 hs).2
    have h2 := sum_filter_add_sum_filter_not T (fun s => |2 * s - c| < 2 * R) fun s => (2 * s - c) ^ 2
    have h3 : (T.filter fun s => ¬|2 * s - c| < 2 * R) ⊆ {(c + 2 * R + 1) / 2, (c - 2 * R) / 2} := by
      intro s hs
      obtain ⟨hs, h4⟩ := mem_filter.1 hs
      have h5 := hT s hs
      push_cast at h5
      rw [abs_lt] at h4 h5
      simp only [mem_insert, mem_singleton]
      omega
    have h4 : (T.filter fun s => ¬|2 * s - c| < 2 * R).card ≤ 2 := (card_le_card h3).trans card_le_two
    have h5 : ∑ s ∈ T.filter (fun s => ¬|2 * s - c| < 2 * R), (2 * s - c) ^ 2
        ≤ (T.filter fun s => ¬|2 * s - c| < 2 * R).card • (2 * (R : ℤ) + 1) ^ 2 := by
      refine sum_le_card_nsmul _ _ _ fun s hs => ?_
      have h6 := abs_lt.1 (hT s (mem_filter.1 hs).1)
      push_cast at h6
      exact sq_le_sq' (by omega) (by omega)
    rw [nsmul_eq_mul] at h5
    have h6 : ((T.filter fun s => ¬|2 * s - c| < 2 * R).card : ℤ) ≤ 2 := by exact_mod_cast h4
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (2 * (R : ℤ) + 1))
    rw [← h2]
    push_cast
    nlinarith

/-- Сумма (2s-c)² по занятым прямым: центр точно, остальные по видам:
обычные не дальше M₁, далёкие `F` не дальше M₂, лишние `G` не дальше M₃. -/
private lemma verh_summa (S F G : Finset ℤ) (c M₁ M₂ M₃ : ℤ) (R : ℕ) (hR : 1 ≤ R)
    (hc : ∀ s, |2 * s - c| < 2 * R → s ∈ S)
    (h : ∀ s ∈ S, |2 * s - c| ≤ M₁ ∨ (s ∈ F ∧ |2 * s - c| ≤ M₂) ∨ (s ∈ G ∧ |2 * s - c| ≤ M₃)
      ∨ |2 * s - c| < 2 * R) :
    3 * ∑ s ∈ S, (2 * s - c) ^ 2 ≤ 2 * R * (4 * (R : ℤ) ^ 2 - 1)
      + 3 * ((S.card - (2 * R - 1)) * M₁ ^ 2 + F.card * M₂ ^ 2 + G.card * M₃ ^ 2) := by
  have h1 := centr_summa c R (S.filter fun s => |2 * s - c| < 2 * R) fun s hs => (mem_filter.1 hs).2
  have h2 := sum_filter_add_sum_filter_not S (fun s => |2 * s - c| < 2 * R) fun s => (2 * s - c) ^ 2
  have h3 := card_filter_add_card_filter_not (s := S) fun s => |2 * s - c| < 2 * R
  have h4 : Icc (c / 2 - R + 1) (c / 2 + R - 1) ⊆ S.filter fun s => |2 * s - c| < 2 * R := by
    intro s hs
    have h5 := mem_Icc.1 hs
    have h6 : |2 * s - c| < 2 * R := abs_lt.2 ⟨by omega, by omega⟩
    exact mem_filter.2 ⟨hc s h6, h6⟩
  have h5 := card_le_card h4
  rw [Int.card_Icc] at h5
  set T := S.filter fun s => ¬|2 * s - c| < 2 * R with hT
  have h6 : ((T.card : ℕ) : ℤ) ≤ S.card - (2 * R - 1) := by omega
  have h7 : ∑ s ∈ T, (2 * s - c) ^ 2 ≤ ∑ s ∈ T, (M₁ ^ 2 + (if s ∈ F then M₂ ^ 2 else 0)
      + if s ∈ G then M₃ ^ 2 else 0) := by
    refine sum_le_sum fun s hs => ?_
    obtain ⟨hs, h8⟩ := mem_filter.1 hs
    have a1 := sq_nonneg M₁
    have a2 : 0 ≤ if s ∈ F then M₂ ^ 2 else 0 := by split_ifs <;> positivity
    have a3 : 0 ≤ if s ∈ G then M₃ ^ 2 else 0 := by split_ifs <;> positivity
    rcases h s hs with h9 | ⟨h9, h10⟩ | ⟨h9, h10⟩ | h9
    · have := sq_le_sq' (abs_le.1 h9).1 (abs_le.1 h9).2
      linarith
    · have := sq_le_sq' (abs_le.1 h10).1 (abs_le.1 h10).2
      rw [ite_eq_left h9] at a2 ⊢
      linarith
    · have := sq_le_sq' (abs_le.1 h10).1 (abs_le.1 h10).2
      rw [ite_eq_left h9] at a3 ⊢
      linarith
    · exact absurd h9 h8
  have dolya (Q : Finset ℤ) (M : ℤ) : ∑ s ∈ T, (if s ∈ Q then M ^ 2 else 0) ≤ Q.card * M ^ 2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg M)
    exact_mod_cast card_le_card fun s hs => (mem_filter.1 hs).2
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h7
  have h8 := dolya F M₂
  have h9 := dolya G M₃
  have h10 := mul_le_mul_of_nonneg_right h6 (sq_nonneg M₁)
  rw [← h2]
  linarith

/-! ## Переход от ферзей к различным прямым -/

/-- По ферзям сумма не меньше, чем по различным прямым. -/
private lemma obraz_niz (C : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (c : ℤ) :
    ∑ x ∈ C.image f, (2 * x - c) ^ 2 ≤ ∑ z ∈ C, (2 * f z - c) ^ 2 := by
  rw [sum_comp (fun x => (2 * x - c) ^ 2) f]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  have : 1 ≤ (C.filter fun a => f a = f z).card := card_pos.2 ⟨z, mem_filter.2 ⟨hz, rfl⟩⟩
  rw [nsmul_eq_mul]
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast this)

/-- По ферзям сумма больше, чем по различным прямым, не больше чем на (число повторов)·M². -/
private lemma obraz_verh (C : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (c M : ℤ)
    (h : ∀ x ∈ C.image f, |2 * x - c| ≤ M) :
    ∑ z ∈ C, (2 * f z - c) ^ 2 ≤ ∑ x ∈ C.image f, (2 * x - c) ^ 2
      + ((C.card : ℤ) - (C.image f).card) * M ^ 2 := by
  have h1 : (C.card : ℤ) - (C.image f).card
      = ∑ x ∈ C.image f, (((C.filter fun a => f a = x).card : ℤ) - 1) := by
    rw [sum_sub_distrib, card_eq_sum_card_image f C]
    simp
  rw [sum_comp (fun x => (2 * x - c) ^ 2) f, h1, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have h2 := sq_le_sq' (abs_le.1 (h x hx)).1 (abs_le.1 (h x hx)).2
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  have h3 : 1 ≤ (C.filter fun a => f a = f z).card := card_pos.2 ⟨z, mem_filter.2 ⟨hz, rfl⟩⟩
  have h4 : (0 : ℤ) ≤ ((C.filter fun a => f a = f z).card : ℤ) - 1 := by
    have : (1 : ℤ) ≤ (C.filter fun a => f a = f z).card := by exact_mod_cast h3
    linarith
  rw [nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h2 h4]

/-! ## Числа -/

/-- Случай W+H > 6k+4. -/
private lemma chislo_dalyokie (k e : ℤ) (hk : 100000 ≤ k) (he : 0 ≤ e) (he' : e ≤ 5000) :
    4 * (k - e - 7) * (4 * (k - e - 7) ^ 2 - 1) + 3 * ((4 * e + 32) * (2 * k + 4) ^ 2
      + (2 * e + 4) * (6 * k + 2 * e + 17) ^ 2 + 8 * (12 * k + 2) ^ 2)
      < 4 * ((2 * k - 3) * ((2 * k - 3) ^ 2 - 1)) := by
  have h0 : 0 ≤ k := by linarith
  have h1 : 0 ≤ k - 20 * e := by linarith
  have h2 : 0 ≤ k - 100000 := by linarith
  nlinarith [mul_nonneg (mul_nonneg h0 h0) h1, mul_nonneg (mul_nonneg h0 he) h1,
    mul_nonneg (mul_nonneg he he) h1, mul_nonneg (mul_nonneg h0 h0) h2, mul_nonneg h0 h2,
    mul_nonneg (mul_nonneg h0 he) h2, mul_nonneg h0 he, mul_nonneg h0 h1, mul_nonneg he h1,
    pow_nonneg he 3]

/-- Случай W+H ≤ 6k+4. -/
private lemma chislo_blizkie (k e : ℤ) (hk : 100000 ≤ k) (he : 0 ≤ e) (he' : e ≤ 5000) :
    4 * (k - e - 7) * (4 * (k - e - 7) ^ 2 - 1) + 3 * ((4 * e + 32) * (4 * k + 2 * e + 21) ^ 2
      + 8 * (12 * k + 2) ^ 2)
      < 4 * ((2 * k - 3) * ((2 * k - 3) ^ 2 - 1)) := by
  have h0 : 0 ≤ k := by linarith
  have h1 : 0 ≤ k - 20 * e := by linarith
  have h2 : 0 ≤ k - 100000 := by linarith
  nlinarith [mul_nonneg (mul_nonneg h0 h0) h1, mul_nonneg (mul_nonneg h0 he) h1,
    mul_nonneg (mul_nonneg he he) h1, mul_nonneg (mul_nonneg h0 h0) h2, mul_nonneg h0 h2,
    mul_nonneg (mul_nonneg h0 he) h2, mul_nonneg h0 he, mul_nonneg h0 h1, mul_nonneg he h1,
    pow_nonneg he 3]

/-! ## Сборка -/

/-- Закон для расстановки: число занятых столбцов, строк, сумм и разностей. -/
private lemma ferzi (C : Finset (ℤ × ℤ)) (X Y S D : Finset ℤ) (p α β σ δ M₃ : ℤ)
    (hσ : σ = α + β) (hδ : δ = β - α)
    (hX : X = C.image fun c => c.1 - p) (hY : Y = C.image fun c => c.2 - p)
    (hS : S = C.image fun c => c.1 + c.2 - 2 * p) (hD : D = C.image fun c => c.2 - c.1)
    (h3 : ∀ s ∈ S, |2 * s - σ| ≤ M₃) (h4 : ∀ d ∈ D, |2 * d - δ| ≤ M₃) :
    2 * ((X.card : ℤ) * ((X.card : ℤ) ^ 2 - 1)) + 2 * ((Y.card : ℤ) * ((Y.card : ℤ) ^ 2 - 1))
      ≤ 3 * ∑ s ∈ S, (2 * s - σ) ^ 2 + 3 * ∑ d ∈ D, (2 * d - δ) ^ 2
        + 3 * ((2 * C.card - S.card - D.card) * M₃ ^ 2) := by
  subst hσ hδ
  have a1 := niz_summa α _ X rfl
  have a2 := niz_summa β _ Y rfl
  have b1 := obraz_niz C (fun c => c.1 - p) α
  have b2 := obraz_niz C (fun c => c.2 - p) β
  have b3 := obraz_verh C (fun c => c.1 + c.2 - 2 * p) (α + β) M₃ (by rw [← hS]; exact h3)
  have b4 := obraz_verh C (fun c => c.2 - c.1) (β - α) M₃ (by rw [← hD]; exact h4)
  rw [← hX] at b1
  rw [← hY] at b2
  rw [← hS] at b3
  rw [← hD] at b4
  have hT : 2 * ∑ c ∈ C, (2 * (c.1 - p) - α) ^ 2 + 2 * ∑ c ∈ C, (2 * (c.2 - p) - β) ^ 2
      = ∑ c ∈ C, (2 * (c.1 + c.2 - 2 * p) - (α + β)) ^ 2
        + ∑ c ∈ C, (2 * (c.2 - c.1) - (β - α)) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by ring
  linarith

/-- m(m²-1) растёт. -/
private lemma kub_rastyot (m n : ℤ) (h1 : 1 ≤ m) (h : m ≤ n) : m * (m ^ 2 - 1) ≤ n * (n ^ 2 - 1) := by
  have h2 : m ^ 2 - 1 ≤ n ^ 2 - 1 := by nlinarith
  exact mul_le_mul h h2 (by nlinarith) (by linarith)

/-- Последний счёт: собираем оценки числа прямых. -/
private lemma itog (k e s d m n f g P M₁ M₂ M₃ L : ℤ) (hk : 100000 ≤ k) (hm : 2 * k - 3 ≤ m)
    (hn : 2 * k - 3 ≤ n) (hsd : s + d ≤ 4 * k + 2) (hsd' : 4 * k - 2 ≤ s + d)
    (hf : f ≤ 2 * e + 4) (hg : g ≤ 4)
    (h : 2 * (m * (m ^ 2 - 1)) + 2 * (n * (n ^ 2 - 1)) ≤ 2 * P
      + 3 * ((s + d - (4 * (k - e - 7) - 2)) * M₁ ^ 2 + f * M₂ ^ 2 + g * M₃ ^ 2)
      + 3 * ((2 * (2 * k + 1) - s - d) * M₃ ^ 2))
    (hL : 2 * P + 3 * ((4 * e + 32) * M₁ ^ 2 + (2 * e + 4) * M₂ ^ 2 + 8 * M₃ ^ 2) < 4 * L)
    (hL' : L = (2 * k - 3) * ((2 * k - 3) ^ 2 - 1)) : False := by
  have c1 := kub_rastyot _ _ (by linarith) hm
  have c2 := kub_rastyot _ _ (by linarith) hn
  rw [← hL'] at c1 c2
  have c3 := mul_le_mul_of_nonneg_right
    (show s + d - (4 * (k - e - 7) - 2) ≤ 4 * e + 32 by linarith) (sq_nonneg M₁)
  have c4 := mul_le_mul_of_nonneg_right hf (sq_nonneg M₂)
  have c5 := mul_le_mul_of_nonneg_right
    (show g + (2 * (2 * k + 1) - s - d) ≤ 8 by linarith) (sq_nonneg M₃)
  linarith

/-- Свободных столбцов ровно столько, сколько не занято. -/
private lemma chislo_svobodnykh (k : ℕ) (X : Finset ℤ) (h : ∀ x ∈ X, -(2 * k : ℤ) ≤ x ∧ x ≤ 2 * k) :
    ((Icc (-(2 * k : ℤ)) (2 * k) \ X).card : ℤ) = 4 * k + 1 - X.card := by
  have h1 := card_sdiff_add_card_eq_card (show X ⊆ Icc (-(2 * k : ℤ)) (2 * k) from
    fun x hx => mem_Icc.2 (h x hx))
  rw [Int.card_Icc] at h1
  omega

/-- Ширина прямоугольника не меньше 2k-1. -/
private lemma shirina {k : ℕ} {Q : Finset ℤ} {a b : ℤ} (hQ : Kraya Q a b) (hr : 2 * k ≤ Q.card)
    (hk : 100000 ≤ k) :
    2 * (k : ℤ) - 1 ≤ b - a := by
  have h := card_le_card (show Q ⊆ Icc a b from fun x hx => mem_Icc.2 (hQ.mezhdu x hx))
  rw [Int.card_Icc] at h
  omega

/-- Вид прямой при W+H > 6k+4; `x`, `y` расстояния до двух её углов. -/
private lemma vid_dalyokie (k E R x y u : ℤ) (hR : R = k - E - 7) (hu : u = x - y)
    (h : x + y ≤ 8 * k) (hM : |u| ≤ 12 * k + 2) :
    |u| ≤ 2 * k + 4 ∨ (2 * (k + 2) < |u| ∧ |u| ≤ 6 * k + 2 * E + 17)
      ∨ (2 * min x y < 2 * R - 3 ∧ |u| ≤ 12 * k + 2) ∨ |u| < 2 * R := by
  rcases abs_cases u with h1 | h1 <;> omega

/-- Вид прямой при W+H ≤ 6k+4. -/
private lemma vid_blizkie (k E R x y u : ℤ) (hR : R = k - E - 7) (hu : u = x - y)
    (h : x + y ≤ 6 * k + 4) (hM : |u| ≤ 12 * k + 2) :
    |u| ≤ 4 * k + 2 * E + 21 ∨ (2 * min x y < 2 * R - 3 ∧ |u| ≤ 12 * k + 2) ∨ |u| < 2 * R := by
  rcases abs_cases u with h1 | h1 <;> omega

theorem lemma_zakon (h1 : Svedenie2) (h2 : LemmaKvadrat) (h3 : LemmaDyra)
    (h4 : LemmaLishnie) (h5 : LemmaDalyokie) : LemmaZakon := by
  intro k C a₁ a₂ b₁ b₂ hk ⟨hC, hN, hO⟩ hA hB hE
  have hL := h1 k C (by omega) hC hN hO
  have hkv := h2 k _ _ _ _ a₁ a₂ b₁ b₂ hL hA hB (by omega)
  obtain ⟨dS, dD⟩ := h3 k _ _ _ _ a₁ a₂ b₁ b₂ hL hA hB (by omega) hkv
  have hdal := h5 k _ _ _ _ a₁ a₂ b₁ b₂ hL hA hB hkv
  have hg := zapas_neotr hL.nakryto hA hB
  have dA := hL.doskaA _ hA.levyj
  have dA' := hL.doskaA _ hA.pravyj
  have dB := hL.doskaB _ hB.levyj
  have dB' := hL.doskaB _ hB.pravyj
  have rA := hL.razA
  have rB := hL.razB
  have rS := hL.razS
  have rD := hL.razD
  have wA := shirina hA rA hk
  have wB := shirina hB rB hk
  have na {c : ℤ × ℤ} (hc : c ∈ C) : 0 ≤ c.1 ∧ c.1 ≤ 4 * k ∧ 0 ≤ c.2 ∧ c.2 ≤ 4 * k := by
    have := hN.1 c hc
    unfold NaDoske at this
    push_cast at this
    omega
  have kA := chislo_svobodnykh k (C.image fun c => c.1 - 2 * k) fun x hx => by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    have := na hc
    omega
  have kB := chislo_svobodnykh k (C.image fun c => c.2 - 2 * k) fun x hx => by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    have := na hc
    omega
  have hS : ∀ s ∈ zanSummy k C, |2 * s - (a₁ + a₂ + b₁ + b₂)| ≤ 12 * k + 2 := fun s hs => by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hs
    have := na hc
    exact abs_le.2 ⟨by omega, by omega⟩
  have hD : ∀ d ∈ zanRaznosti C, |2 * d - (b₁ + b₂ - a₁ - a₂)| ≤ 12 * k + 2 := fun d hd => by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hd
    have := na hc
    exact abs_le.2 ⟨by omega, by omega⟩
  have hF := ferzi C _ _ (zanSummy k C) (zanRaznosti C) (2 * k) (a₁ + a₂) (b₁ + b₂)
    (a₁ + a₂ + b₁ + b₂) (b₁ + b₂ - a₁ - a₂) (12 * k + 2) (by ring) (by ring) rfl rfl
    (by unfold zanSummy; congr 1; funext c; ring) rfl hS hD
  change ((svobStolbtsy k C).card : ℤ) = _ at kA
  change ((svobStroki k C).card : ℤ) = _ at kB
  have hli := h4 _ _ _ _ a₁ a₂ b₁ b₂ _ hL.nakryto hA hB (by omega) (by omega) hkv (by omega) dS dD
  unfold zapas at hli
  clear h1 h2 h3 h4 h5 hN hO hL hA hB na
  generalize pustye k (svobStolbtsy k C) (svobStroki k C) a₁ a₂ b₁ b₂ = E at *
  generalize svobStolbtsy k C = A at *
  generalize svobStroki k C = B at *
  generalize zanSummy k C = S at *
  generalize zanRaznosti C = D at *
  generalize (C.image fun c => c.1 - 2 * (k : ℤ)).card = m at *
  generalize (C.image fun c => c.2 - 2 * (k : ℤ)).card = n at *
  obtain ⟨R, hR⟩ : ∃ R : ℕ, (R : ℤ) = k - E - 7 := ⟨k - E - 7, by omega⟩
  rw [← hR] at dS dD hli
  rw [hC] at hF
  push_cast at hF
  have hR1 : 1 ≤ R := by omega
  generalize hF₁ : S.filter fun s => 2 * (k + 2 : ℤ) < |2 * s - (a₁ + a₂ + b₁ + b₂)| = F₁ at hdal
  generalize hF₂ : D.filter fun d => 2 * (k + 2 : ℤ) < |2 * d - (b₁ + b₂ - a₁ - a₂)| = F₂ at hdal
  generalize hG₁ : S.filter fun s => 2 * min (s - a₁ - b₁) (a₂ + b₂ - s) < 2 * (R : ℤ) - 3 = G₁ at hli
  generalize hG₂ : D.filter fun d => 2 * min (d - b₁ + a₂) (b₂ - a₁ - d) < 2 * (R : ℤ) - 3 = G₂ at hli
  by_cases hW : 6 * (k : ℤ) + 4 < (a₂ - a₁) + (b₂ - b₁)
  · have hf := hdal hW
    have vS := verh_summa S F₁ G₁ _
      (2 * k + 4) (6 * k + 2 * E + 17) (12 * k + 2) R hR1 dS fun s hs => by
        simp only [← hF₁, ← hG₁, mem_filter, hs, true_and]
        exact vid_dalyokie k E R _ _ _ hR (by ring) (by omega) (hS s hs)
    have vD := verh_summa D F₂ G₂ _
      (2 * k + 4) (6 * k + 2 * E + 17) (12 * k + 2) R hR1 dD fun d hd => by
        simp only [← hF₂, ← hG₂, mem_filter, hd, true_and]
        exact vid_dalyokie k E R _ _ _ hR (by ring) (by omega) (hD d hd)
    have hL := chislo_dalyokie k E (by omega) (by omega) (by omega)
    rw [← hR] at hL
    refine itog k E S.card D.card m n (F₁.card + F₂.card) (G₁.card + G₂.card)
      (2 * R * (4 * (R : ℤ) ^ 2 - 1)) (2 * k + 4) (6 * k + 2 * E + 17) (12 * k + 2) _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) ?_ ?_ rfl
    · rw [← hR]; linarith
    · linarith
  · have vS := verh_summa S ∅ G₁ _
      (4 * k + 2 * E + 21) 0 (12 * k + 2) R hR1 dS fun s hs => by
        simp only [← hG₁, mem_filter, hs, true_and, notMem_empty, false_and, false_or]
        exact vid_blizkie k E R _ _ _ hR (by ring) (by omega) (hS s hs)
    have vD := verh_summa D ∅ G₂ _
      (4 * k + 2 * E + 21) 0 (12 * k + 2) R hR1 dD fun d hd => by
        simp only [← hG₂, mem_filter, hd, true_and, notMem_empty, false_and, false_or]
        exact vid_blizkie k E R _ _ _ hR (by ring) (by omega) (hD d hd)
    have hL := chislo_blizkie k E (by omega) (by omega) (by omega)
    rw [← hR] at hL
    refine itog k E S.card D.card m n 0 (G₁.card + G₂.card)
      (2 * R * (4 * (R : ℤ) ^ 2 - 1)) (4 * k + 2 * E + 21) 0 (12 * k + 2) _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) ?_ ?_ rfl
    · rw [← hR]; linarith
    · linarith

end Granica.Porog

open Granica.Porog in
#print axioms lemma_zakon
