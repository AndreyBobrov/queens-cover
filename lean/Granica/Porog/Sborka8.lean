import Granica.Porog.Sborka7
import Granica.Porog.VidyKlassov
import Granica.Porog.OdnaPara
import Granica.Porog.Opory
import Granica.Porog.Storona
import Granica.Porog.Otrazhenie9
import Granica.Porog.PolovinaKlassa

/-!
# Порог: сборка восьмого круга (лемма H, половина класса)

`polovina_klassa`: лемма H для любого нарушителя при m ≤ 0,0107·n. Допущение одно, оценка перелива.
-/

namespace Granica.Porog

open Finset

theorem lemmaVidy : LemmaVidy := lemma_vidy
theorem lemmaOdnaPara : LemmaOdnaPara := lemma_odna_para
theorem lemmaOpory : LemmaOpory := lemma_opory

/-- Минусы одной стороны, без допущений. -/
theorem lemmaStorona : LemmaStorona := lemma_storona lemma_odna_para lemma_opory

theorem lemmaOtrazhenie : LemmaOtrazhenie := lemma_otrazhenie

/-- Перелив плюсов даёт обе прежние формы перелива. -/
theorem lemmaPerelivSvyaz : LemmaPerelivSvyaz := lemma_pereliv_svyaz

theorem lemmaH : LemmaH := lemma_h lemma_vidy lemmaStorona lemma_otrazhenie

/-- **Половина класса.** Нарушитель на доске n = 4k+1, свободные строки `p` и `p+m`, m ≤ 0,0107·n, `R` потери
строки `p`, `P₁` и `P₂` переливы минусов и плюсов (умноженные на 2m), `Q` = 2M(R). Столбцов середины, где G ≠ 0,
не больше R·k/m + (P₁+P₂)/2m + m + (15 + 30/m)R + M(R)(2m + #{строк ниже p} + 2).
English: the half-class lemma for any violator; the only remaining hypothesis is the overflow bound. -/
theorem polovina_klassa (k R : ℕ) (C : Finset (ℤ × ℤ)) (a b p m P₁ P₂ : ℤ) (Q : ℚ) (hk : 15000 ≤ k)
    (hC : Narushitel k C) (hA : Kraya (svobStolbtsy k C) a b) (hp : p ∈ svobStroki k C)
    (hq : p + m ∈ svobStroki k C) (hm : 1 ≤ m) (hn : 10000 * m ≤ 107 * (4 * k + 1))
    (hR : ∑ x ∈ Icc a b, otkl (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) p x ≤ R)
    (h₁ : PerelivMinus k (svobStolbtsy k C) (zanSummy k C) (zanRaznosti C) a b p m P₁)
    (h₂ : PerelivMinus k (otr (svobStolbtsy k C)) (zanRaznosti C) (zanSummy k C) (-b) (-a) p m P₂)
    (hQ : ∀ n₁ n₂ : ℕ, n₁ + n₂ ≤ R → ∃ (j₁ j₂ : ℕ) (c₁ c₂ : ℚ), Ves j₁ n₁ c₁ ∧ Ves j₂ n₂ c₂ ∧ c₁ + c₂ ≤ Q ∧
      3 * ((j₁ : ℚ) + j₂) ≤ Q) :
    ((2 * m * (((Ioo (a + k) (b - k)).filter fun x =>
        razn (zanSummy k C) (zanRaznosti C) p (p + m) x ≠ 0).card : ℤ) : ℤ) : ℚ)
      ≤ ((P₁ + P₂ + R * (2 * k + 30 * m + 60) + 2 * m ^ 2 : ℤ) : ℚ)
        + Q * ((m * (2 * m + ((svobStroki k C).filter (· < p)).card + 2) : ℤ) : ℚ) ∧
    ((2 * m * (((Ioo (a + k) (b - k)).filter fun x =>
        razn (zanSummy k C) (zanRaznosti C) p (p + m) (x - m) ≠ 0).card : ℤ) : ℤ) : ℚ)
      ≤ ((P₁ + P₂ + R * (2 * k + 30 * m + 60) + 2 * m ^ 2 : ℤ) : ℚ)
        + Q * ((m * (2 * m + ((svobStroki k C).filter (· < p)).card + 2) : ℤ) : ℚ) := by
  have hL := svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2
  have hab : b - a ≤ 4 * k := by
    have h1 := hL.doskaA a hA.levyj
    have h2 := hL.doskaA b hA.pravyj
    omega
  refine lemmaH k R _ _ _ _ a b p m P₁ P₂ _ Q hL.nakryto hA hab hp hq hm hR h₁ h₂ ?_ hQ
  have h := lemmaByudzhet k _ _ _ _ m p hL hm (zapas107 k C m hk hC hm hn)
  simp only [sum_add_distrib] at h
  simpa only [sverhN, sverhI] using h

end Granica.Porog

#print axioms Granica.Porog.lemmaStorona
#print axioms Granica.Porog.lemmaOtrazhenie
#print axioms Granica.Porog.lemmaPerelivSvyaz
#print axioms Granica.Porog.lemmaH
#print axioms Granica.Porog.polovina_klassa
