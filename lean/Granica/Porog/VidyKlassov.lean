import Granica.Porog.Osnova9

/-!
# Лемма H, шаг 1: виды классов (porog960.md, раздел 2)

Вдоль класса G(x) - G(x-m) = otkl(p+m, x) - otkl(p, x), поэтому G падает только на местах потерь строки `p`.
При одной потере G падает один раз и не больше чем на 1, так что после +1 минусов уже не будет.
-/

namespace Granica.Porog

open Finset

private theorem otkl_v {A B S D : Finset ℤ} (hN : Nakryto A B S D) {y : ℤ} (hy : y ∈ B) (x : ℤ) :
    0 ≤ otkl A S D y x := by
  have h := hN x
  unfold otkl ind
  by_cases hx : x ∈ A
  · rcases h hx y hy with h | h <;> simp only [h, hx, ite_true] <;> split_ifs <;> omega
  · simp only [hx, ite_false]; split_ifs <;> omega

private theorem shag_v (A S D : Finset ℤ) (p m x : ℤ) :
    razn S D p (p + m) x = razn S D p (p + m) (x - m) + otkl A S D (p + m) x - otkl A S D p x := by
  unfold razn otkl
  rw [show x - m + (p + m) = x + p by ring, show p - (x - m) = p + m - x by ring]
  ring

/-- Вдоль класса G падает не больше, чем набралось потерь. -/
private theorem spusk {A B S D : Finset ℤ} (hN : Nakryto A B S D) {p m : ℤ} (hq : p + m ∈ B) (y : ℤ) :
    ∀ n : ℕ, razn S D p (p + m) (y - m) - ∑ i ∈ range (n + 1), otkl A S D p (y + i * m)
      ≤ razn S D p (p + m) (y + n * m) := by
  intro n
  induction n with
  | zero =>
    have h := shag_v A S D p m y
    have h' := otkl_v hN hq y
    simp only [zero_add, sum_range_one, Nat.cast_zero, zero_mul, add_zero]
    omega
  | succ n ih =>
    have h := shag_v A S D p m (y + ((n + 1 : ℕ) : ℤ) * m)
    have h' := otkl_v hN hq (y + ((n + 1 : ℕ) : ℤ) * m)
    rw [show y + ((n + 1 : ℕ) : ℤ) * m - m = y + n * m by push_cast; ring] at h
    rw [sum_range_succ]
    omega

theorem lemma_vidy : LemmaVidy := by
  intro A B S D a b p m r hN hp hq hm hl
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hGx, z, hz, hzx, hoz⟩, y, hy, hGy, t, ht, hyt, hot⟩ := hcon
  have nn : ∀ u, 0 ≤ otkl A S D p u := otkl_v hN hp
  have hz1 : 1 ≤ otkl A S D p z := by have := nn z; omega
  have ht1 : 1 ≤ otkl A S D p t := by have := nn t; omega
  -- потеря одна, поэтому z = t
  have hzt : z = t := by
    by_contra hne
    have h2 : ∑ u ∈ ({z, t} : Finset ℤ), otkl A S D p u ≤ ∑ u ∈ mesta a b m r, otkl A S D p u :=
      sum_le_sum_of_subset_of_nonneg (by intro u hu; simp only [mem_insert, mem_singleton] at hu
                                         rcases hu with rfl | rfl <;> assumption) fun u _ _ => nn u
    rw [sum_pair hne] at h2
    omega
  subst hzt
  simp only [mesta, mem_filter, mem_Icc] at hx hy
  have hd : m ∣ x - y := Int.ModEq.dvd (show y % m = x % m by omega)
  obtain ⟨c, hc⟩ := hd
  have hc0 : 0 ≤ c := by
    by_contra h
    have : m * c < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
    omega
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  have hs := spusk hN hq y n
  have hxn : y + (n : ℤ) * m = x := by linarith [mul_comm m (n : ℤ)]
  rw [hxn, hGx, hGy] at hs
  -- потери на пути от y до x лежат в классе, их не больше одной
  have hle : ∑ i ∈ range (n + 1), otkl A S D p (y + i * m) ≤ ∑ u ∈ mesta a b m r, otkl A S D p u := by
    rw [← sum_image (f := fun u => otkl A S D p u) (g := fun i : ℕ => y + (i : ℤ) * m)]
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => nn u
      intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
      have hi' : (i : ℤ) ≤ n := by have := mem_range.1 hi; omega
      have h1 : (i : ℤ) * m ≤ n * m := mul_le_mul_of_nonneg_right hi' (by omega)
      have h0 : 0 ≤ (i : ℤ) * m := mul_nonneg (by positivity) (by omega)
      simp only [mesta, mem_filter, mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, by rw [Int.add_mul_emod_self_right]; exact hy.2⟩
    · intro i _ j _ h
      have h' : (i : ℤ) * m = j * m := by simpa using h
      exact_mod_cast mul_right_cancel₀ (by omega : m ≠ 0) h'
  omega

end Granica.Porog

#print axioms Granica.Porog.lemma_vidy
