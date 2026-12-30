import Granica.Porog.Osnova8
import Granica.Porog.Polovina

/-!
# Теорема K' (коллапс) при k ≥ 3500 (раньше 100000)

Тексты для людей: `dokazatelstva/kraya.md`, лемма 11, и `dokazatelstva/porog2m.md`, раздел 2. Ход тот же, что в
`Zakon.lean` и `Kollaps.lean`, закрытые леммы оттуда повторены здесь в пространстве `Malye`. Новое:
1. Пустых мест на оси без промежутка не больше 444 (`BezPromezhutka2.lean`), поэтому E ≤ 892.
2. Если E > 112, то хотя бы на одной оси пустых мест не больше 444 на всей длине, поэтому W+H ≤ 4k+897, и обычные
   прямые не дальше 2k+2E+914 от центра (раньше 4k+2E+21). Главный член с E в законе при этом сокращается.
-/

namespace Granica.Porog

open Finset

namespace Malye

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

/-! ## Числа

Подставляем k = 3500 + t, e = e₀ - f: все коэффициенты разности неотрицательны, кроме f² и t·f²,
а они поглощаются f и t·f, потому что f ≤ e₀. -/

/-- Случай W+H > 6k+4 (E ≤ 112). -/
private lemma chislo_dalyokie2 (k e : ℤ) (hk : 3500 ≤ k) (he : 0 ≤ e) (he' : e ≤ 112) :
    4 * (k - e - 7) * (4 * (k - e - 7) ^ 2 - 1) + 3 * ((4 * e + 32) * (2 * k + 4) ^ 2
      + (2 * e + 4) * (6 * k + 2 * e + 17) ^ 2 + 8 * (12 * k + 2) ^ 2)
      < 4 * ((2 * k - 3) * ((2 * k - 3) ^ 2 - 1)) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 3500 + t := ⟨k - 3500, by ring⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = 112 - f := ⟨112 - e, by ring⟩
  have ht : 0 ≤ t := by linarith
  have hf : 0 ≤ f := by linarith
  have h1 := mul_nonneg hf he
  linarith [pow_nonneg ht 3, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hf, mul_nonneg ht hf,
    mul_nonneg ht h1, h1, pow_nonneg hf 3]

/-- Случай W+H ≤ 6k+4 (E ≤ 112). -/
private lemma chislo_blizkie2 (k e : ℤ) (hk : 3500 ≤ k) (he : 0 ≤ e) (he' : e ≤ 112) :
    4 * (k - e - 7) * (4 * (k - e - 7) ^ 2 - 1) + 3 * ((4 * e + 32) * (2 * k + 2 * e + (2 * k + 4) + 17) ^ 2
      + 8 * (12 * k + 2) ^ 2)
      < 4 * ((2 * k - 3) * ((2 * k - 3) ^ 2 - 1)) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 3500 + t := ⟨k - 3500, by ring⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = 112 - f := ⟨112 - e, by ring⟩
  have ht : 0 ≤ t := by linarith
  have hf : 0 ≤ f := by linarith
  have h1 := mul_nonneg hf he
  linarith [pow_nonneg ht 3, pow_nonneg ht 2, mul_nonneg (pow_nonneg ht 2) hf, mul_nonneg ht hf,
    mul_nonneg ht h1, h1, pow_nonneg hf 3]

/-- Случай W+H ≤ 4k+897 (E ≤ 892). -/
private lemma chislo_uzkie (k e : ℤ) (hk : 3500 ≤ k) (he : 0 ≤ e) (he' : e ≤ 892) :
    4 * (k - e - 7) * (4 * (k - e - 7) ^ 2 - 1) + 3 * ((4 * e + 32) * (2 * k + 2 * e + 897 + 17) ^ 2
      + 8 * (12 * k + 2) ^ 2)
      < 4 * ((2 * k - 3) * ((2 * k - 3) ^ 2 - 1)) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 3500 + t := ⟨k - 3500, by ring⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = 892 - f := ⟨892 - e, by ring⟩
  have ht : 0 ≤ t := by linarith
  have hf : 0 ≤ f := by linarith
  have h1 := mul_nonneg hf he
  linarith [pow_nonneg ht 3, pow_nonneg ht 2, mul_nonneg ht hf, mul_nonneg ht h1, h1, pow_nonneg hf 3]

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
private lemma itog (k e s d m n f g P M₁ M₂ M₃ L : ℤ) (hk : 3500 ≤ k) (hm : 2 * k - 3 ≤ m)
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
    (hk : 3500 ≤ k) :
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

/-- Вид прямой при W+H ≤ 4k+Q. -/
private lemma vid_Q (k E R Q x y u : ℤ) (hR : R = k - E - 7) (hu : u = x - y)
    (h : x + y ≤ 4 * k + Q) (hM : |u| ≤ 12 * k + 2) :
    |u| ≤ 2 * k + 2 * E + Q + 17 ∨ (2 * min x y < 2 * R - 3 ∧ |u| ≤ 12 * k + 2) ∨ |u| < 2 * R := by
  rcases abs_cases u with h1 | h1 <;> omega

/-- Закон параллелограмма при k ≥ 3500: пустых мест не больше 112 или прямоугольник почти наименьший. -/
theorem zakon_ot_3500 (h1 : Svedenie2) (h2 : LemmaKvadrat) (h3 : LemmaDyra) (h4 : LemmaLishnie)
    (h5 : LemmaDalyokie) (k : ℕ) (C : Finset (ℤ × ℤ)) (a₁ a₂ b₁ b₂ : ℤ) (hk : 3500 ≤ k)
    (hNar : Narushitel k C) (hA : Kraya (svobStolbtsy k C) a₁ a₂) (hB : Kraya (svobStroki k C) b₁ b₂)
    (hE : pustye k (svobStolbtsy k C) (svobStroki k C) a₁ a₂ b₁ b₂ ≤ 112 ∨
      (pustye k (svobStolbtsy k C) (svobStroki k C) a₁ a₂ b₁ b₂ ≤ 892 ∧
        (a₂ - a₁) + (b₂ - b₁) ≤ 4 * k + 897)) : False := by
  obtain ⟨hC, hN, hO⟩ := hNar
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
    have hL := chislo_dalyokie2 k E (by omega) (by omega) (by omega)
    rw [← hR] at hL
    refine itog k E S.card D.card m n (F₁.card + F₂.card) (G₁.card + G₂.card)
      (2 * R * (4 * (R : ℤ) ^ 2 - 1)) (2 * k + 4) (6 * k + 2 * E + 17) (12 * k + 2) _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) ?_ ?_ rfl
    · rw [← hR]; linarith
    · linarith
  · obtain ⟨Q, hQ, hL⟩ : ∃ Q : ℤ, (a₂ - a₁) + (b₂ - b₁) ≤ 4 * k + Q ∧
        4 * ((k : ℤ) - E - 7) * (4 * ((k : ℤ) - E - 7) ^ 2 - 1)
          + 3 * ((4 * E + 32) * (2 * k + 2 * E + Q + 17) ^ 2 + 8 * (12 * (k : ℤ) + 2) ^ 2)
          < 4 * ((2 * (k : ℤ) - 3) * ((2 * (k : ℤ) - 3) ^ 2 - 1)) := by
      rcases hE with hE | ⟨hE, hW'⟩
      · exact ⟨2 * k + 4, by omega, chislo_blizkie2 k E (by omega) (by omega) (by omega)⟩
      · exact ⟨897, hW', chislo_uzkie k E (by omega) (by omega) (by omega)⟩
    have vS := verh_summa S ∅ G₁ _
      (2 * k + 2 * E + Q + 17) 0 (12 * k + 2) R hR1 dS fun s hs => by
        simp only [← hG₁, mem_filter, hs, true_and, notMem_empty, false_and, false_or]
        exact vid_Q k E R Q _ _ _ hR (by ring) (by omega) (hS s hs)
    have vD := verh_summa D ∅ G₂ _
      (2 * k + 2 * E + Q + 17) 0 (12 * k + 2) R hR1 dD fun d hd => by
        simp only [← hG₂, mem_filter, hd, true_and, notMem_empty, false_and, false_or]
        exact vid_Q k E R Q _ _ _ hR (by ring) (by omega) (hD d hd)
    rw [← hR] at hL
    refine itog k E S.card D.card m n 0 (G₁.card + G₂.card)
      (2 * R * (4 * (R : ℤ) ^ 2 - 1)) (2 * k + 2 * E + Q + 17) 0 (12 * k + 2) _ (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ rfl
    · rw [← hR]; linarith
    · linarith

/-! ## Счёт пустых мест -/

private theorem raz_kraya {A : Finset ℤ} {a b : ℤ} (h : Kraya A a b) : (A.card : ℤ) ≤ b - a + 1 := by
  have h1 : A ⊆ Icc a b := fun x hx => mem_Icc.2 (h.mezhdu x hx)
  have h2 := card_le_card h1
  have h3 := h.mezhdu _ h.levyj
  rw [Int.card_Icc] at h2
  omega

/-- Пустых мест между крайними ровно столько, сколько не хватает до полного отрезка. -/
private theorem pusto_vnutri {A : Finset ℤ} {a b : ℤ} (h : Kraya A a b) :
    ((Icc a b \ A).card : ℤ) = b - a + 1 - A.card := by
  have h1 : A ⊆ Icc a b := fun x hx => mem_Icc.2 (h.mezhdu x hx)
  have h2 := card_sdiff_add_card_eq_card h1
  have h3 := h.mezhdu _ h.levyj
  rw [Int.card_Icc] at h2
  omega

/-- Пустые места отрезка через занятые. -/
private theorem pusto_otrezok (A : Finset ℤ) (p : ℤ) (k : ℕ) :
    (Icc p (p + k) \ A).card + (Icc p (p + k) ∩ A).card = k + 1 := by
  rw [card_sdiff_add_card_inter, Int.card_Icc]
  omega

/-- Края перекрываются, только когда пустых мест почти нет. -/
private theorem kraya_cherez_vnutri {k : ℕ} {A : Finset ℤ} {a b : ℤ} (h : Kraya A a b)
    (hk : 1 ≤ k) (hA : 2 * k ≤ A.card) : pustyeKraya k A a b ≤ (Icc a b \ A).card + 2 := by
  have h1 := raz_kraya h
  have h2 := pusto_vnutri h
  have hL : Icc a (a + k) \ A ⊆ Icc a b \ A :=
    sdiff_subset_sdiff (Icc_subset_Icc le_rfl (by omega)) (Subset.refl _)
  have hR : Icc (b - k) b \ A ⊆ Icc a b \ A :=
    sdiff_subset_sdiff (Icc_subset_Icc (by omega) le_rfl) (Subset.refl _)
  unfold pustyeKraya
  by_cases hW : 2 * (k : ℤ) < b - a
  · have hd : Disjoint (Icc a (a + k) \ A) (Icc (b - k) b \ A) := by
      rw [disjoint_left]
      intro x hx hy
      have hx' := mem_Icc.1 (mem_sdiff.1 hx).1
      have hy' := mem_Icc.1 (mem_sdiff.1 hy).1
      omega
    have := card_le_card (union_subset hL hR)
    rw [card_union_of_disjoint hd] at this
    omega
  · have h3 := card_le_card hL
    have h4 := card_le_card hR
    omega

/-- Пустых мест в краях мало, если всё множество лежит в двух кусках длины не больше k + 14. -/
private theorem kraya_dva_kuska {k : ℕ} {A : Finset ℤ} {a b v w : ℤ} (h : Kraya A a b)
    (hA : 2 * k ≤ A.card) (hv : v - a ≤ k + 13) (hw : b - w ≤ k + 13)
    (hav : a ≤ v) (hwb : w ≤ b) (hvw : ∀ x ∈ A, x ≤ v ∨ w ≤ x) : pustyeKraya k A a b ≤ 56 := by
  have hL : A ⊆ (Icc a (a + k) ∩ A) ∪ (Ioc (a + k) (a + k + 13) ∪ Icc w b) := by
    intro x hx
    have h1 := h.mezhdu x hx
    have h2 := hvw x hx
    simp only [mem_union, mem_inter, mem_Icc, mem_Ioc, hx, and_true]
    omega
  have hR : A ⊆ (Icc (b - k) (b - k + k) ∩ A) ∪ (Ico (b - k - 13) (b - k) ∪ Icc a v) := by
    intro x hx
    have h1 := h.mezhdu x hx
    have h2 := hvw x hx
    simp only [mem_union, mem_inter, mem_Icc, mem_Ico, hx, and_true]
    omega
  have h1 := (card_le_card hL).trans (card_union_le _ _)
  have h2 := (card_le_card hR).trans (card_union_le _ _)
  have h3 := card_union_le (Ioc (a + (k : ℤ)) (a + k + 13)) (Icc w b)
  have h4 := card_union_le (Ico (b - (k : ℤ) - 13) (b - k)) (Icc a v)
  rw [Int.card_Ioc, Int.card_Icc] at h3
  rw [Int.card_Ico, Int.card_Icc] at h4
  have h5 := pusto_otrezok A a k
  have h6 := pusto_otrezok A (b - k) k
  unfold pustyeKraya
  rw [show b - (k : ℤ) + k = b by ring] at h2 h6
  clear hL hR hvw h
  omega

/-- Пустых мест в краях не больше 2 + m_A. -/
private theorem kraya_cherez_seredinu {k : ℕ} {A : Finset ℤ} {a b : ℤ} (h : Kraya A a b)
    (hA : 2 * k ≤ A.card) : pustyeKraya k A a b ≤ 2 + (seredina k A a b).card := by
  have hP : A ⊆ (Icc a (a + k) ∩ A) ∪ ((Icc (b - k) (b - k + k) ∩ A) ∪ seredina k A a b) := by
    intro x hx
    have h1 := h.mezhdu x hx
    simp only [mem_union, mem_inter, mem_Icc, seredina, mem_filter, hx, and_true, true_and]
    omega
  have h1 := (card_le_card hP).trans (card_union_le _ _)
  have h2 := card_union_le (Icc (b - (k : ℤ)) (b - k + k) ∩ A) (seredina k A a b)
  have h5 := pusto_otrezok A a k
  have h6 := pusto_otrezok A (b - k) k
  unfold pustyeKraya
  rw [show b - (k : ℤ) + k = b by ring] at h1 h2 h6
  omega

/-! ## Одна ось -/

/-- Условия на одну ось: `[a,b]` её края, `c` нижняя строка, у обоих нижних углов диагонали заняты. -/
private structure Os (k : ℕ) (A B S D : Finset ℤ) (a b c t : ℤ) : Prop where
  nakryto : Nakryto A B S D
  krA : Kraya A a b
  krB : Kraya B c t
  razA : 2 * k ≤ A.card
  razB : 2 * k ≤ B.card
  razS : S.card ≤ 2 * k + 1
  razD : D.card ≤ 2 * k + 1
  bolshoe : 3500 ≤ k
  ugol : ∀ i : ℤ, 1 ≤ i → i ≤ 34 → c + i - a ∈ D ∧ b + c + i ∈ S

private theorem otkl_neotr {A B S D : Finset ℤ} {c : ℤ} (h : Nakryto A B S D) (hc : c ∈ B) (x : ℤ) :
    0 ≤ otkl A S D c x := by
  unfold otkl ind
  by_cases hx : x ∈ A
  · rcases h x hx c hc with h1 | h1
    · rw [ite_eq_left h1, ite_eq_left hx]
      split_ifs <;> norm_num
    · rw [ite_eq_left h1, ite_eq_left hx]
      split_ifs <;> norm_num
  · rw [ite_eq_right hx]
    split_ifs <;> norm_num

/-- Чистое место накрыто ровно столько раз, сколько нужно. -/
private theorem chistoe {A S D : Finset ℤ} {c x : ℤ} (h : otkl A S D c x = 0) :
    (x ∈ A → (x + c ∈ S ∧ c - x ∉ D) ∨ (x + c ∉ S ∧ c - x ∈ D)) ∧ (x ∉ A → x + c ∉ S ∧ c - x ∉ D) := by
  unfold otkl ind at h
  by_cases h1 : x + c ∈ S <;> by_cases h2 : c - x ∈ D <;> by_cases h3 : x ∈ A <;>
    simp [h1, h2, h3] at h ⊢

private theorem Os.zapas_le {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (h : Os k A B S D a b c t) :
    zapas A B S D ≤ 4 := by
  have h1 := h.razA
  have h2 := h.razB
  have h3 := h.razS
  have h4 := h.razD
  unfold zapas
  omega

/-- Отступы от левого края. -/
private def ots (A : Finset ℤ) (a : ℤ) : Finset ℤ := A.image (· - a)

private theorem mem_ots {A : Finset ℤ} {a u : ℤ} : u ∈ ots A a ↔ a + u ∈ A := by
  unfold ots
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [show a + (x - a) = x by ring]
  · intro h
    exact ⟨a + u, h, by ring⟩

/-- Лемма 13 для оси: занятые строки `H` и места с потерями `N`. -/
private theorem Os.poteri {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (h : Os k A B S D a b c t) :
    2 * (((Icc (1 : ℤ) 34).filter fun i => c + i ∉ B).card : ℤ)
      + ((Icc 0 (b - a)).filter fun u => otkl A S D c (a + u) ≠ 0).card ≤ 2 * zapas A B S D := by
  have h1 := raz_kraya h.krA
  have h2 := raz_kraya h.krB
  have h3 := h.razA
  have h4 := h.razB
  have h5 := h.bolshoe
  have h6 := hU A B S D a b c t 34 h.nakryto h.krA h.krB (by omega) (by norm_num) (by omega) h.ugol
  have h7 : (((Icc 0 (b - a)).filter fun u => otkl A S D c (a + u) ≠ 0).card : ℤ)
      ≤ ∑ x ∈ Icc a b, otkl A S D c x := by
    calc (((Icc 0 (b - a)).filter fun u => otkl A S D c (a + u) ≠ 0).card : ℤ)
        ≤ ((Icc a b).filter fun x => otkl A S D c x ≠ 0).card := by
          apply Nat.cast_le.2
          apply card_le_card_of_injOn (fun u => a + u)
          · intro u hu
            have hu' := mem_filter.1 (mem_coe.1 hu)
            have hu'' := mem_Icc.1 hu'.1
            exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩, hu'.2⟩)
          · intro u _ v _ huv
            exact add_left_cancel huv
      _ = ∑ x ∈ (Icc a b).filter (fun x => otkl A S D c x ≠ 0), 1 := by simp
      _ ≤ ∑ x ∈ (Icc a b).filter (fun x => otkl A S D c x ≠ 0), otkl A S D c x := by
          apply sum_le_sum
          intro x hx
          have hx1 := (mem_filter.1 hx).2
          have hx2 := otkl_neotr h.nakryto h.krB.levyj x
          omega
      _ ≤ ∑ x ∈ Icc a b, otkl A S D c x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun x _ _ => otkl_neotr h.nakryto h.krB.levyj x
  omega

private theorem Os.zapas_neotr {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (h : Os k A B S D a b c t) : 0 ≤ zapas A B S D := by
  have := h.poteri hU
  omega

/-- Условия лемм 14' и 15'' для отступов. -/
private theorem Os.usloviya {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (h : Os k A B S D a b c t) : ∃ H N : Finset ℤ, 2 * H.card + N.card ≤ 8 ∧
      (∀ u, 0 ≤ u → u ≤ b - a → u ∉ N →
        (u ∈ ots A a → (a + c + u ∈ S ∧ ¬c - a - u ∈ D) ∨ (¬a + c + u ∈ S ∧ c - a - u ∈ D)) ∧
        (u ∉ ots A a → ¬a + c + u ∈ S ∧ ¬c - a - u ∈ D)) ∧
      (∀ u ∈ ots A a, ∀ i, 1 ≤ i → i ≤ 34 → i ∉ H → a + c + (u + i) ∈ S ∨ c - a - (u - i) ∈ D) := by
  refine ⟨(Icc (1 : ℤ) 34).filter fun i => c + i ∉ B,
    (Icc 0 (b - a)).filter fun u => otkl A S D c (a + u) ≠ 0, ?_, ?_, ?_⟩
  · have h1 := h.poteri hU
    have h2 := h.zapas_le
    omega
  · intro u hu0 hu1 hu
    have h0 : otkl A S D c (a + u) = 0 := by
      by_contra hne
      exact hu (mem_filter.2 ⟨mem_Icc.2 ⟨hu0, hu1⟩, hne⟩)
    have h1 := chistoe h0
    rw [mem_ots, show a + c + u = a + u + c by ring, show c - a - u = c - (a + u) by ring]
    exact h1
  · intro u hu i hi1 hi2 hi
    have h0 : c + i ∈ B := by
      by_contra hne
      exact hi (mem_filter.2 ⟨mem_Icc.2 ⟨hi1, hi2⟩, hne⟩)
    rw [show a + c + (u + i) = a + u + (c + i) by ring, show c - a - (u - i) = c + i - (a + u) by ring]
    exact h.nakryto _ (mem_ots.1 hu) _ h0

/-- Разностей не выше левого нижнего угла не больше k + 5. -/
private theorem Os.polovina {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hP : LemmaPolovina)
    (h : Os k A B S D a b c t) : (D.filter (· ≤ c - a)).card ≤ k + 5 := by
  have h0 := (hP A B S D a b c t h.nakryto h.krA h.krB).1
  have h1 := h.razA
  have h2 := h.razB
  have h3 := h.razS
  have h4 := h.razD
  unfold zapas at h0
  omega

/-- Лемма 14': левый конец промежутка в 34 места не дальше k + 13 от края. -/
private theorem Os.levyj {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (hG : LemmaPromezhutok) (hP : LemmaPolovina) (h : Os k A B S D a b c t) {v : ℤ} (hv : v ∈ A)
    (hvb : v + 34 ≤ b) (hpusto : ∀ j, 1 ≤ j → j ≤ 34 → v + j ∉ A) : v - a ≤ k + 13 := by
  obtain ⟨H, N, h1, h2, h3⟩ := h.usloviya hU
  have hva := (h.krA.mezhdu v hv).1
  have h4 := hG (b - a) (v - a) (ots A a) H N (fun u => a + c + u ∈ S) (fun u => c - a - u ∈ D)
    h1 h2 h3 (by rw [mem_ots, show a + (v - a) = v by ring]; exact hv) (by omega) (by omega)
    (by
      intro j hj1 hj2
      rw [mem_ots, show a + (v - a + j) = v + j by ring]
      exact hpusto j hj1 hj2)
  have h5 : ((Ico 0 (v - a)).filter fun p => c - a - p ∈ D).card ≤ (D.filter (· ≤ c - a)).card := by
    apply card_le_card_of_injOn (fun p => c - a - p)
    · intro p hp
      have hp' := mem_filter.1 (mem_coe.1 hp)
      have hp'' := mem_Ico.1 hp'.1
      exact mem_coe.2 (mem_filter.2 ⟨hp'.2, by dsimp only; omega⟩)
    · intro p _ q _ hpq
      exact sub_right_injective hpq
  have h6 := h.polovina hP
  have h7 := card_filter_add_card_filter_not (s := Ico 0 (v - a)) (fun p => c - a - p ∈ D)
  rw [Int.card_Ico] at h7
  clear h2 h3 hpusto
  omega

/-! ## Отражение x -> -x -/

private def otrazh (A : Finset ℤ) : Finset ℤ := A.image fun x => -x

private theorem mem_otrazh {A : Finset ℤ} {x : ℤ} : x ∈ otrazh A ↔ -x ∈ A := by
  unfold otrazh
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [neg_neg]
  · intro h
    exact ⟨-x, h, neg_neg x⟩

private theorem card_otrazh (A : Finset ℤ) : (otrazh A).card = A.card :=
  card_image_of_injective _ neg_injective

/-- Отражение меняет местами суммы и разности, нижняя строка та же. -/
private theorem Os.otr {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (h : Os k A B S D a b c t) :
    Os k (otrazh A) B D S (-b) (-a) c t where
  nakryto := by
    intro x hx y hy
    rcases h.nakryto _ (mem_otrazh.1 hx) y hy with h1 | h1
    · right
      rwa [show y - x = -x + y by ring]
    · left
      rwa [show x + y = y - -x by ring]
  krA := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_otrazh, neg_neg]; exact h.krA.pravyj
    · rw [mem_otrazh, neg_neg]; exact h.krA.levyj
    · intro x hx
      have := h.krA.mezhdu _ (mem_otrazh.1 hx)
      omega
  krB := h.krB
  razA := by rw [card_otrazh]; exact h.razA
  razB := h.razB
  razS := h.razD
  razD := h.razS
  bolshoe := h.bolshoe
  ugol := by
    intro i h1 h2
    obtain ⟨h3, h4⟩ := h.ugol i h1 h2
    refine ⟨?_, ?_⟩
    · rwa [show c + i - -b = b + c + i by ring]
    · rwa [show -a + c + i = c + i - a by ring]

/-- То же для правого конца промежутка. -/
private theorem Os.pravyj {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (hG : LemmaPromezhutok) (hP : LemmaPolovina) (h : Os k A B S D a b c t) {w : ℤ} (hw : w ∈ A)
    (hwa : a + 34 ≤ w) (hpusto : ∀ j, 1 ≤ j → j ≤ 34 → w - j ∉ A) : b - w ≤ k + 13 := by
  have := h.otr.levyj hU hG hP (v := -w) (by rw [mem_otrazh, neg_neg]; exact hw) (by omega)
    (by
      intro j hj1 hj2
      rw [mem_otrazh, show -(-w + j) = w - j by ring]
      exact hpusto j hj1 hj2)
  omega

/-- Соседние элементы вокруг пустого отрезка `[p, q]`. -/
private theorem sosedi {A : Finset ℤ} {a b p q : ℤ} (h : Kraya A a b) (hap : a ≤ p) (hpq : p ≤ q)
    (hqb : q ≤ b) (hpusto : ∀ x ∈ A, x < p ∨ q < x) : ∃ v ∈ A, ∃ w ∈ A, v < p ∧ q < w ∧
      ∀ x ∈ A, x ≤ v ∨ w ≤ x := by
  have ha := hpusto a h.levyj
  have hb := hpusto b h.pravyj
  have hL : (A.filter (· < p)).Nonempty := ⟨a, mem_filter.2 ⟨h.levyj, by omega⟩⟩
  have hR : (A.filter (q < ·)).Nonempty := ⟨b, mem_filter.2 ⟨h.pravyj, by omega⟩⟩
  have h1 := mem_filter.1 (max'_mem _ hL)
  have h2 := mem_filter.1 (min'_mem _ hR)
  refine ⟨_, h1.1, _, h2.1, h1.2, h2.2, ?_⟩
  intro x hx
  rcases hpusto x hx with h3 | h3
  · exact Or.inl (le_max' _ _ (mem_filter.2 ⟨hx, h3⟩))
  · exact Or.inr (min'_le _ _ (mem_filter.2 ⟨hx, h3⟩))

/-- Итог для одной оси: либо края почти полны, либо пустых мест мало на всей оси. -/
private theorem Os.itog {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (hG : LemmaPromezhutok) (hZ : BezPromezhutkaDo 444) (hP : LemmaPolovina)
    (h : Os k A B S D a b c t) : pustyeKraya k A a b ≤ 56 ∨ (Icc a b \ A).card ≤ 444 := by
  by_cases hdyra : ∀ v, 0 ≤ v → v + 33 ≤ b - a → ∃ j, 0 ≤ j ∧ j ≤ 33 ∧ v + j ∈ ots A a
  · right
    obtain ⟨H, N, h1, h2, h3⟩ := h.usloviya hU
    have h4 := hZ (b - a) (ots A a) H N (fun u => a + c + u ∈ S) (fun u => c - a - u ∈ D) h1 h2 h3 hdyra
    refine le_trans ?_ h4
    apply card_le_card_of_injOn (fun x => x - a)
    · intro x hx
      have hx' := mem_sdiff.1 (mem_coe.1 hx)
      have hx'' := mem_Icc.1 hx'.1
      refine mem_coe.2 (mem_sdiff.2 ⟨mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩)
      rw [mem_ots, show a + (x - a) = x by ring]
      exact hx'.2
    · intro x _ y _ hxy
      exact sub_left_injective hxy
  · left
    push Not at hdyra
    obtain ⟨u, hu0, hu1, hu⟩ := hdyra
    have hpusto : ∀ x ∈ A, x < a + u ∨ a + u + 33 < x := by
      intro x hx
      by_contra hne
      refine hu (x - a - u) (by omega) (by omega) ?_
      rw [mem_ots, show a + (u + (x - a - u)) = x by ring]
      exact hx
    obtain ⟨v, hv, w, hw, hvp, hqw, hvw⟩ :=
      sosedi h.krA (by omega) (by omega) (by omega) hpusto
    have hv1 := (h.krA.mezhdu v hv).1
    have hw1 := (h.krA.mezhdu w hw).2
    have h1 := h.levyj hU hG hP hv (by omega) (by
      intro j hj1 hj2 hj
      have := hvw _ hj
      omega)
    have h2 := h.pravyj hU hG hP hw (by omega) (by
      intro j hj1 hj2 hj
      have := hvw _ hj
      omega)
    exact kraya_dva_kuska h.krA h.razA h1 h2 hv1 hw1 hvw

/-! ## Две оси вместе -/

/-- Либо у обеих осей края почти полны, либо пустых мест мало на всей хотя бы одной оси,
и тогда прямоугольник почти наименьший. -/
private theorem dve_osi {k : ℕ} {A B : Finset ℤ} {a₁ a₂ b₁ b₂ : ℤ} (hk : 3500 ≤ k)
    (hA : Kraya A a₁ a₂) (hB : Kraya B b₁ b₂) (rA : 2 * k ≤ A.card) (rB : 2 * k ≤ B.card)
    (rAB : A.card + B.card ≤ 4 * k + 4) (hkv : |(a₂ - a₁) - (b₂ - b₁)| ≤ 3)
    (h1 : pustyeKraya k A a₁ a₂ ≤ 56 ∨ (Icc a₁ a₂ \ A).card ≤ 444)
    (h2 : pustyeKraya k B b₁ b₂ ≤ 56 ∨ (Icc b₁ b₂ \ B).card ≤ 444) :
    pustye k A B a₁ a₂ b₁ b₂ ≤ 112 ∨
      (pustye k A B a₁ a₂ b₁ b₂ ≤ 892 ∧ (a₂ - a₁) + (b₂ - b₁) ≤ 4 * k + 897) := by
  have h3 := kraya_cherez_vnutri hA (by omega) rA
  have h4 := kraya_cherez_vnutri hB (by omega) rB
  have h5 := pusto_vnutri hA
  have h6 := pusto_vnutri hB
  have h7 := abs_le.1 hkv
  unfold pustye
  clear hA hB hkv
  omega

end Malye

open Malye

/-- Теорема K' (коллапс) от k₀ = 3500. -/
theorem kollaps_do_3500 (h1 : Svedenie2) (h2 : LemmaKvadrat) (h3 : LemmaDyra) (h4 : LemmaUgol)
    (h5 : LemmaPromezhutok) (h6 : BezPromezhutkaDo 444) (h7 : LemmaPolovina) (h8 : LemmaLishnie)
    (h9 : LemmaDalyokie) : KollapsDo 3500 := by
  intro k C a₁ a₂ b₁ b₂ hk hC hA hB hE
  have L := h1 k C (by omega) hC.1 hC.2.1 hC.2.2
  refine zakon_ot_3500 h1 h2 h3 h8 h9 k C a₁ a₂ b₁ b₂ hk hC hA hB ?_
  generalize svobStolbtsy k C = A at *
  generalize svobStroki k C = B at *
  generalize zanSummy k C = S at *
  generalize zanRaznosti C = D at *
  have hkv := h2 k A B S D a₁ a₂ b₁ b₂ L hA hB (by omega)
  obtain ⟨hS, hD⟩ := h3 k A B S D a₁ a₂ b₁ b₂ L hA hB (by omega) hkv
  have hkv' := abs_le.1 hkv
  -- ось столбцов
  have o1 : Os k A B S D a₁ a₂ b₁ b₂ :=
    { nakryto := L.nakryto, krA := hA, krB := hB, razA := L.razA, razB := L.razB, razS := L.razS
      razD := L.razD, bolshoe := hk
      ugol := by
        intro i hi1 hi2
        refine ⟨hD _ ?_, hS _ ?_⟩
        · rw [abs_lt]; constructor <;> omega
        · rw [abs_lt]; constructor <;> omega }
  -- ось строк: A <-> B, D -> -D
  have o2 : Os k B A S (otrazh D) b₁ b₂ a₁ a₂ :=
    { nakryto := by
        intro y hy x hx
        rcases L.nakryto x hx y hy with h | h
        · left
          rwa [add_comm]
        · right
          rwa [mem_otrazh, neg_sub]
      krA := hB, krB := hA, razA := L.razB, razB := L.razA, razS := L.razS
      razD := by rw [card_otrazh]; exact L.razD
      bolshoe := hk
      ugol := by
        intro i hi1 hi2
        refine ⟨mem_otrazh.2 (hD _ ?_), hS _ ?_⟩
        · rw [abs_lt]; constructor <;> omega
        · rw [abs_lt]; constructor <;> omega }
  have hz := o1.zapas_neotr h4
  have rAB : A.card + B.card ≤ 4 * k + 4 := by
    have r1 := L.razS
    have r2 := L.razD
    unfold zapas at hz
    omega
  exact dve_osi hk hA hB L.razA L.razB rAB hkv (o1.itog h4 h5 h6 h7) (o2.itog h4 h5 h6 h7)

/-- Граница коллапса растёт свободно. -/
theorem kollaps_do_mono {k₀ k₁ : ℕ} (hk : k₀ ≤ k₁) (h : KollapsDo k₀) : KollapsDo k₁ :=
  fun k C a₁ a₂ b₁ b₂ h1 => h k C a₁ a₂ b₁ b₂ (hk.trans h1)

theorem kollaps_do_60 (h1 : Svedenie2) (h2 : LemmaKvadrat) (h3 : LemmaDyra) (h4 : LemmaUgol)
    (h5 : LemmaPromezhutok) (h6 : BezPromezhutkaDo 444) (h7 : LemmaPolovina) (h8 : LemmaLishnie)
    (h9 : LemmaDalyokie) : KollapsDo 60000 :=
  kollaps_do_mono (by norm_num) (kollaps_do_3500 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- Следствие о серединах, от любого k₀ ≥ 4. -/
theorem seredina_do {k₀ : ℕ} (h4 : 4 ≤ k₀) (h1 : Svedenie2) (h : KollapsDo k₀) : SeredinaDo k₀ := by
  intro k C a₁ a₂ b₁ b₂ hk hC hA hB
  by_contra hne
  have L := h1 k C (by omega) hC.1 hC.2.1 hC.2.2
  refine h k C a₁ a₂ b₁ b₂ hk hC hA hB ?_
  have e1 := kraya_cherez_seredinu hA L.razA
  have e2 := kraya_cherez_seredinu hB L.razB
  unfold pustye
  omega

theorem seredina_do_60 (h1 : Svedenie2) (h : KollapsDo 60000) : SeredinaDo 60000 :=
  seredina_do (by norm_num) h1 h

end Granica.Porog

#print axioms Granica.Porog.kollaps_do_3500
#print axioms Granica.Porog.kollaps_do_60
#print axioms Granica.Porog.seredina_do_60
