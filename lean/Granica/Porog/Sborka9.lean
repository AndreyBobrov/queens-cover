import Granica.Porog.Sborka8
import Granica.Porog.TrojkaRavnye
import Granica.Porog.TrojkaChislo

/-!
# Порог: сборка девятого круга (лемма 20')

`lemma20_ravnye`, `lemma20_raznye`: оценки середины по строкам p, p+m, p+2m и p, p+u, p+v, p+u+v для любого
нарушителя. Допущение одно, оценка перелива.
-/

namespace Granica.Porog

open Finset

theorem lemmaHDve : LemmaHDve := lemma_h_dve lemma_vidy lemmaStorona lemma_otrazhenie
theorem lemmaTrojkaRavnye : LemmaTrojkaRavnye := lemma_trojka_ravnye
theorem lemmaTrojkaChislo : LemmaTrojkaChislo := lemma_trojka_chislo
theorem lemmaTriStrokiChislo : LemmaTriStrokiChislo := lemma_tri_stroki_chislo

/-- Перелив минусов и плюсов вместе, умноженный на 2m, не больше `P` (в тексте 4mΨ). -/
def PerelivPara (k : ℕ) (A S D : Finset ℤ) (a b p m P : ℤ) : Prop :=
  ∃ P₁ P₂ : ℤ, PerelivMinus k A S D a b p m P₁ ∧ PerelivMinus k (otr A) D S (-b) (-a) p m P₂ ∧ P₁ + P₂ ≤ P

/-- `Q` = 2M(R): при любом делении `R` потерь на две стороны хватает уровней с весом не больше `Q`. -/
def Urovni (R : ℕ) (Q : ℚ) : Prop := ∀ n₁ n₂ : ℕ, n₁ + n₂ ≤ R → ∃ (j₁ j₂ : ℕ) (c₁ c₂ : ℚ),
  Ves j₁ n₁ c₁ ∧ Ves j₂ n₂ c₂ ∧ c₁ + c₂ ≤ Q ∧ 3 * ((j₁ : ℚ) + j₂) ≤ Q

/-- Оценка леммы H без сдвига: R·k/m + P/2m + (15 + 30/m)R + M(R)(2m + p + 2), `t` число строк ниже `p`. -/
def otsenkaH (k R t : ℕ) (m P : ℤ) (Q : ℚ) : ℚ :=
  R * k / m + P / (2 * m) + (15 + 30 / m) * R + Q / 2 * (2 * m + t + 2)

/-- Лемма H без сдвига для любого нарушителя при m ≤ 0,0107·n. -/
theorem dve_narushitel {k R : ℕ} {C : Finset (ℤ × ℤ)} {a b p m P : ℤ} {Q : ℚ} (hk : 15000 ≤ k)
    (hC : Narushitel k C) (hA : Kraya (svobStolbtsy k C) a b) (hp : p ∈ svobStroki k C)
    (hq : p + m ∈ svobStroki k C) (hm : 1 ≤ m) (hn : 10000 * m ≤ 107 * (4 * k + 1))
    (hR : ∑ x ∈ Icc a b, otkl (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) p x ≤ R)
    (hP : PerelivPara k (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) a b p m P) (hQ : Urovni R Q) :
    (dve k (zanSummy k C) (zanRaznosti C) a b p m : ℚ)
      ≤ otsenkaH k R ((svobStroki k C).filter (· < p)).card m P Q := by
  obtain ⟨P₁, P₂, h₁, h₂, h₃⟩ := hP
  have hL := svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2
  have hab : b - a ≤ 4 * k := by
    have h1 := hL.doskaA a hA.levyj
    have h2 := hL.doskaA b hA.pravyj
    omega
  have hB := lemmaByudzhet k _ _ _ _ m p hL hm (zapas107 k C m hk hC hm hn)
  simp only [sum_add_distrib] at hB
  have h := lemmaHDve k R _ _ _ _ a b p m P₁ P₂ _ Q hL.nakryto hA hab hp hq hm hR h₁ h₂
    (by simpa only [sverhN, sverhI] using hB) hQ
  have hm' : (0 : ℚ) < 2 * m := by exact_mod_cast (by omega : 0 < 2 * m)
  have h₃' : (P₁ : ℚ) + P₂ ≤ P := by exact_mod_cast h₃
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine le_of_mul_le_mul_left ?_ hm'
  have e : 2 * (m : ℚ) * otsenkaH k R ((svobStroki k C).filter (· < p)).card m P Q
      = P + R * (2 * k + 30 * m + 60) + Q * (m * (2 * m + ((svobStroki k C).filter (· < p)).card + 2)) := by
    unfold otsenkaH
    field_simp
    ring
  rw [e]
  push_cast at h
  linarith

/-- **Лемма 20', пункт 1.** Строки p, p+m, p+2m свободны, 2m ≤ 0,0107·n, `R` потери строки `p`. Тогда столбцов
середины не больше H(m) + H(2m) + 2m + R (в тексте 5R), где H оценка леммы H без сдвига (главный член 1,5·R·k/m).
English: three equally spaced free rows bound the number of middle free columns of any violator. -/
theorem lemma20_ravnye (k R : ℕ) (C : Finset (ℤ × ℤ)) (a b p m P P' : ℤ) (Q : ℚ) (hk : 15000 ≤ k)
    (hC : Narushitel k C) (hA : Kraya (svobStolbtsy k C) a b) (hp : p ∈ svobStroki k C)
    (hq : p + m ∈ svobStroki k C) (hr : p + 2 * m ∈ svobStroki k C) (hm : 1 ≤ m)
    (hn : 10000 * (2 * m) ≤ 107 * (4 * k + 1))
    (hR : ∑ x ∈ Icc a b, otkl (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) p x ≤ R)
    (hP : PerelivPara k (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) a b p m P)
    (hP' : PerelivPara k (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) a b p (2 * m) P')
    (hQ : Urovni R Q) :
    ((seredina k (svobStolbtsy k C) a b).card : ℚ)
      ≤ otsenkaH k R ((svobStroki k C).filter (· < p)).card m P Q
        + otsenkaH k R ((svobStroki k C).filter (· < p)).card (2 * m) P' Q + 2 * m + R := by
  have hL := svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2
  have h1 := dve_narushitel hk hC hA hp hq hm (by omega) hR hP hQ
  have h2 := dve_narushitel hk hC hA hp hr (by omega) hn hR hP' hQ
  have h := lemma_trojka_ravnye_sil k _ _ _ _ a b p m hL.nakryto hp hq (by omega)
  -- потери середины не больше потерь всей строки
  have hs : ∑ x ∈ Ioo (a + k) (b - k), otkl (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) p x
      ≤ ∑ x ∈ Icc a b, otkl (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) p x := by
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => ?_
    · have := mem_Ioo.1 hx
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · have hx := hL.nakryto x
      unfold otkl ind
      by_cases hA' : x ∈ svobStolbtsy k C
      · rcases hx hA' p hp with h | h <;> simp only [h, hA', ite_true] <;> split_ifs <;> omega
      · simp only [hA', ite_false]; split_ifs <;> omega
  have h' : ((seredina k (svobStolbtsy k C) a b).card : ℚ)
      ≤ dve k (zanSummy k C) (zanRaznosti C) a b p m + dve k (zanSummy k C) (zanRaznosti C) a b p (2 * m)
        + 2 * m + R := by
    have hz : ((seredina k (svobStolbtsy k C) a b).card : ℤ)
        ≤ dve k (zanSummy k C) (zanRaznosti C) a b p m + dve k (zanSummy k C) (zanRaznosti C) a b p (2 * m)
          + 2 * m + R := by linarith
    exact_mod_cast hz
  linarith

/-- **Лемма 20', пункт 2.** Строки p, p+u, p+v, p+u+v свободны, u+v ≤ 0,0107·n. Тогда столбцов середины
не больше H(u) + H(v) + H(u+v) + 2(u+v) + 2R (в тексте было 9R).
English: the same for free rows p, p+u, p+v, p+u+v. -/
theorem lemma20_raznye (k R : ℕ) (C : Finset (ℤ × ℤ)) (a b p u v P P' P'' : ℤ) (Q : ℚ) (hk : 15000 ≤ k)
    (hC : Narushitel k C) (hA : Kraya (svobStolbtsy k C) a b) (hp : p ∈ svobStroki k C)
    (hq : p + u ∈ svobStroki k C) (hr : p + v ∈ svobStroki k C) (hs : p + (u + v) ∈ svobStroki k C)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hn : 10000 * (u + v) ≤ 107 * (4 * k + 1))
    (hR : ∑ x ∈ Icc a b, otkl (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) p x ≤ R)
    (hP : PerelivPara k (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) a b p u P)
    (hP' : PerelivPara k (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) a b p v P')
    (hP'' : PerelivPara k (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) a b p (u + v) P'')
    (hQ : Urovni R Q) :
    ((seredina k (svobStolbtsy k C) a b).card : ℚ)
      ≤ otsenkaH k R ((svobStroki k C).filter (· < p)).card u P Q
        + otsenkaH k R ((svobStroki k C).filter (· < p)).card v P' Q
        + otsenkaH k R ((svobStroki k C).filter (· < p)).card (u + v) P'' Q + 2 * (u + v) + 2 * R := by
  have hL := svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2
  have h1 := dve_narushitel hk hC hA hp hq hu (by omega) hR hP hQ
  have h2 := dve_narushitel hk hC hA hp hr hv (by omega) hR hP' hQ
  have h3 := dve_narushitel hk hC hA hp hs (by omega) hn hR hP'' hQ
  have h := trojka_chislo_dve k _ _ _ _ a b p u v hL.nakryto hp (by omega) (by omega) (by omega)
  have h' : ((seredina k (svobStolbtsy k C) a b).card : ℚ)
      ≤ dve k (zanSummy k C) (zanRaznosti C) a b p u + dve k (zanSummy k C) (zanRaznosti C) a b p v
        + dve k (zanSummy k C) (zanRaznosti C) a b p (u + v) + 2 * (u + v) + 2 * R := by
    have hz : ((seredina k (svobStolbtsy k C) a b).card : ℤ)
        ≤ dve k (zanSummy k C) (zanRaznosti C) a b p u + dve k (zanSummy k C) (zanRaznosti C) a b p v
          + dve k (zanSummy k C) (zanRaznosti C) a b p (u + v) + 2 * (u + v) + 2 * R := by linarith
    exact_mod_cast hz
  linarith

end Granica.Porog

#print axioms Granica.Porog.lemmaTriStrokiChislo
#print axioms Granica.Porog.lemma20_ravnye
#print axioms Granica.Porog.lemma20_raznye
