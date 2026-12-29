import Granica.Net10chet
import Granica.Net10nechet

/-!
# Вид 10 невозможен при k >= 587, то есть на всех досках больше 2345
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α : ℤ}

/-- **Вид 10 невозможен при k >= 587.** -/
theorem net10 (hk : 587 ≤ k) (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 1)
    (hr : StrokiChetnosti k Q 0) : False := by
  obtain ⟨α, h10⟩ := vid10 h hc hr
  rcases Int.emod_two_eq_zero_or_one α with ha | ha
  · exact h10.net_chet hk ha
  · exact h10.net_nechet hk ha

end

end Granica
