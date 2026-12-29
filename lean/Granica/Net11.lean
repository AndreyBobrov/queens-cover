import Granica.Net11alfa
import Granica.Otrazhenie11
import Granica.Net11nechet
import Granica.Net11vroz

/-!
# Вид 11 невозможен при k >= 587: итог
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α β : ℤ}

/-- **Вид 11 невозможен при k >= 587**, то есть на всех досках больше 2345. -/
theorem net11_vse (hk : 587 ≤ k) (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 1)
    (hr : StrokiChetnosti k Q 1) : False := by
  obtain ⟨α, β, h11⟩ := vid11 h hc hr
  have hab := h11.odna_chetnost (by omega)
  rcases Int.emod_two_eq_zero_or_one α with ha | ha
  · have hb : β % 2 = 0 := by omega
    by_cases hq : (α, β) ∈ Q
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, V⟩ := h11.vmeste ha hb hq
      rcases V.pm hk with rfl | rfl
      · exact V.net_alfa hk
      · have h11' := h11.otrazitY
        rw [neg_neg] at h11'
        obtain ⟨_, _, _, _, _, _, _, _, _, _, V'⟩ := h11'.vmeste ha ha
          (mem_image.mpr ⟨(α, -α), hq, by simp⟩)
        exact V'.net_alfa hk
    · exact (h11.net_vroz hk ha hb hq).elim
  · exact (h11.net_nechet hk ha (by omega)).elim

end

end Granica
