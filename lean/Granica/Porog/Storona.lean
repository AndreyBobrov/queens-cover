import Granica.Porog.Osnova9

/-!
# Минусы одной стороны: шаги 3 и 4 вместе

Для каждого класса `i` из `T` лемма об одной паре даёт неравенство с любой годной опорой `ρ`:
это класс самого левого столбца доски или класс из `T`, чей самый левый столбец не правее,
чем у класса `i`. Дальше всё складывает лемма о выборе опор.
-/

namespace Granica.Porog

open Finset

/-- Самый левый столбец класса (для пустого класса 0). -/
private noncomputable def levyj (A : Finset ℤ) (m r : ℤ) : ℤ :=
  if h : (klass A m r).Nonempty then (klass A m r).min' h else 0

private lemma levyj_mem {A : Finset ℤ} {m r : ℤ} (h : (klass A m r).Nonempty) :
    levyj A m r ∈ A ∧ levyj A m r % m = r := by
  have h1 : levyj A m r ∈ klass A m r := by
    rw [levyj, dite_eq_left h]
    exact min'_mem _ h
  simpa [klass] using h1

private lemma levyj_le {A : Finset ℤ} {m r x : ℤ} (hx : x ∈ A) (hr : x % m = r) :
    levyj A m r ≤ x := by
  have h1 : x ∈ klass A m r := by simp [klass, hx, hr]
  rw [levyj, dite_eq_left ⟨x, h1⟩]
  exact min'_le _ _ h1

/-- Отсечка нулём перед вычитанием κ ничего не меняет. -/
private lemma max_max_sub (u κ : ℤ) (h : 0 ≤ κ) : max 0 (max 0 u - κ) = max 0 (u - κ) := by
  omega

private lemma summa_nedost (k : ℕ) (A : Finset ℤ) (m : ℤ) (hm : 1 ≤ m) :
    ∑ r ∈ Ico 0 m, max 0 ((nedost k A m r : ℚ) - ((4 * m + 10 : ℤ) : ℚ)) = (sverhN k A m : ℚ) := by
  rw [sverhN, Int.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← max_max_sub _ _ (by omega : 0 ≤ 4 * m + 10), nedost]
  norm_cast

private lemma summa_izbyt (k : ℕ) (S : Finset ℤ) (m : ℤ) (hm : 1 ≤ m) :
    ∑ r ∈ Ico 0 m, max 0 ((izbyt k S m r : ℚ) - ((4 * m + 10 : ℤ) : ℚ)) = (sverhI k S m : ℚ) := by
  rw [sverhI, Int.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← max_max_sub _ _ (by omega : 0 ≤ 4 * m + 10), izbyt]
  norm_cast

theorem lemma_storona (h1 : LemmaOdnaPara) (h2 : LemmaOpory) : LemmaStorona := by
  intro k A B S D a b p m T J w hN hK hp hm hT hne hpot hV
  have hm0 : 0 < m := by omega
  have key := h2 m p (a % m) T (levyj A m)
    (fun i => ((2 * m * ((minusy S D a b p m i).card : ℤ) - (2 * k + 6 * m)
      - 3 * izbyt k D m ((p - i) % m) : ℤ) : ℚ))
    (fun r => (nedost k A m r : ℚ)) (fun r => (nedost k (B.filter (p ≤ ·)) m r : ℚ))
    (fun r => (izbyt k S m r : ℚ)) ((4 * m + 10 : ℤ) : ℚ) w J hm hT
    (mem_Ico.2 ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩)
    (by exact_mod_cast (by omega : 0 ≤ 4 * m + 10)) ?_ hV
  · rw [summa_nedost k A m hm, summa_nedost k _ m hm, summa_izbyt k S m hm] at key
    have hs : ∑ i ∈ T, ((2 * m * ((minusy S D a b p m i).card : ℤ) - (2 * k + 6 * m)
        - 3 * izbyt k D m ((p - i) % m) : ℤ) : ℚ)
        = ((2 * m * ∑ r ∈ T, ((minusy S D a b p m r).card : ℤ) : ℤ) : ℚ)
          - T.card * (2 * k + 6 * m) - ((3 * ∑ r ∈ T, izbyt k D m ((p - r) % m) : ℤ) : ℚ) := by
      rw [← Int.cast_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,
        nsmul_eq_mul]
      push_cast
      ring
    rw [hs] at key
    push_cast at key ⊢
    linarith
  · intro i hi ρ hρ hop
    have hi' := mem_Ico.1 (hT hi)
    have hρ' := mem_Ico.1 hρ
    -- столбец опоры, который не правее всех столбцов класса `i`
    obtain ⟨e, heA, heρ, hel⟩ : ∃ e ∈ A, e % m = ρ ∧ ∀ x ∈ A, x % m = i → e ≤ x := by
      rcases hop with h | ⟨hρT, hf⟩
      · exact ⟨a, hK.levyj, h.symm, fun x hx _ => (hK.mezhdu x hx).1⟩
      · obtain ⟨h3, h4⟩ := levyj_mem (hne ρ hρT)
        exact ⟨_, h3, h4, fun x hx hxi => hf.trans (levyj_le hx hxi)⟩
    have h := h1 k A B S D a b p m i ρ e hN hp hm hi'.1 hi'.2 hρ'.1 hρ'.2 heA heρ hel (hpot i hi)
    have h' : 2 * m * ((minusy S D a b p m i).card : ℤ) - (2 * k + 6 * m)
        - 3 * izbyt k D m ((p - i) % m) ≤ nedost k A m ρ
        + 3 * nedost k (B.filter (p ≤ ·)) m ((p - i + ρ) % m)
        + 2 * izbyt k S m ((p - i + 2 * ρ) % m) := by linarith
    exact_mod_cast h'

end Granica.Porog

#print axioms Granica.Porog.lemma_storona
