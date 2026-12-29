import Granica.Net10
import Granica.Net11nechet
import Granica.Net11vmeste
import Granica.Net11vroz

/-!
# Все большие доски

**`granica_3381`**: при n = 4k+1 >= 3381 (k >= 845) и условии чётности 2k+1 ферзей не хватает.
Это законченная теорема, без перебора.

`ostatok11` и `ostatok00` говорят, что остаётся проверить счётом до границы 2345 (587 <= k < 845).
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka}

/-- **Что остаётся от вида 11 при k >= 587:** α и β чётны, на их пересечении ферзь,
лишних линий три (и k < 705) или четыре (и k < 845). -/
theorem ostatok11 (hk : 587 ≤ k) (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 1)
    (hr : StrokiChetnosti k Q 1) :
    ∃ α β : ℤ, Vid11 k Q α β ∧ α % 2 = 0 ∧ β % 2 = 0 ∧ (α, β) ∈ Q ∧
      ∃ a a' X X' b b' Y Y',
        Klass chet k (k + 1) (ZanD Q) (ZanS Q) (Iskl α β) a a' X X' ∧
        Klass nech k k (ZanD Q) (ZanS Q) (Iskl α β) b b' Y Y' ∧
        ∃ E G : Multiset ℤ,
          Q.val.map polD = (obyazBez a X b Y).val + E ∧
          Q.val.map polS = (obyazBez a' X' b' Y').val + G ∧
          ((Multiset.card E + Multiset.card G = 3 ∧ k < 705) ∨
            (Multiset.card E + Multiset.card G = 4 ∧ k < 845)) := by
  obtain ⟨α, β, h11⟩ := vid11 h hc hr
  have hab := h11.odna_chetnost (by omega)
  rcases Int.emod_two_eq_zero_or_one α with ha | ha
  · have hb : β % 2 = 0 := by omega
    by_cases hq : (α, β) ∈ Q
    · obtain ⟨a, a', X, X', b, b', Y, Y', K0, K1, E, G, hE, hG, nE, nG, eg, -, -, hsq⟩ :=
        h11.chetnye_vmeste ha hb hq
      exact ⟨α, β, h11, ha, hb, hq, a, a', X, X', b, b', Y, Y', K0, K1, E, G, hE, hG,
        h11.net_vmeste hk ha hb hq K0 K1 hE hG nE nG eg hsq⟩
    · exact (h11.net_vroz hk ha hb hq).elim
  · exact (h11.net_nechet hk ha (by omega)).elim

/-- **Вид 11 невозможен при k >= 845.** -/
theorem net11 (hk : 845 ≤ k) (h : Rasstanovka k Q) (hc : StolbtsyChetnosti k Q 1)
    (hr : StrokiChetnosti k Q 1) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1⟩ := ostatok11 (by omega) h hc hr
  omega

end

/-- **Теорема для всех больших досок.** Пусть n = 4k+1 >= 3381, ферзи `C` накрывают доску n×n,
причём заняты все столбцы одной чётности и все строки одной чётности.
Тогда ферзей больше (n+1)/2 = 2k+1. -/
theorem granica_3381 (k : ℕ) (C : Finset Kletka) (hn : 3381 ≤ 4 * k + 1)
    (h : SUsloviemO (4 * k + 1) C) : 2 * k + 1 < C.card :=
  svedenie 844
    (fun _ _ hk h hc hr => net00 (by omega) h hc hr)
    (fun _ _ hk h hc hr => net11 (by omega) h hc hr)
    (fun _ _ hk h hc hr => net10 (by omega) h hc hr)
    k C (by omega) h

end Granica
