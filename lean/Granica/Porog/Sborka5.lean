import Granica.Porog.Sborka4
import Granica.Porog.Razmery
import Granica.Porog.Dalnie
import Granica.Porog.LemmaC

/-!
# Порог 400 001: сборка пятого круга

`razmery_yavno`: лемма 1 для настоящей расстановки, пока при 500·m ≤ n.
-/

namespace Granica.Porog

theorem lemmaRazmery : LemmaRazmery := lemma_razmery
theorem lemmaByudzhet : LemmaByudzhet := lemma_byudzhet
theorem lemmaDalnie : LemmaDalnie := lemma_dalnie krayChast
theorem lemmaDveStrokiVerh : LemmaDveStrokiVerh := lemma_dve_stroki_verh krayChast
theorem lemmaC : LemmaC := lemma_c

/-- Размеры классов у нарушителя без единого условия, кроме границы для m. -/
theorem razmery_yavno (k : ℕ) (C : Finset (ℤ × ℤ)) (m r : ℤ) (hk : 15000 ≤ k) (hC : Narushitel k C)
    (hm : 1 ≤ m) (hn : 500 * m ≤ 4 * k + 1) (h0 : 0 ≤ r) (h1 : r < m) :
    m * (klass (svobStolbtsy k C) m r).card ≤ 2 * k + 2 + 2 * m ∧
    m * (klass (svobStroki k C) m r).card ≤ 2 * k + 2 + 2 * m ∧
    2 * k ≤ m * (klass (zanSummy k C) m r).card + 2 * m + 4 ∧
    2 * k ≤ m * (klass (zanRaznosti C) m r).card + 2 * m + 4 :=
  lemmaRazmery k _ _ _ _ m (svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2) hm
    (fun r t hr hr' ht ht' => lemmaZapasKlassov k C m r t hk hC hm hn hr hr' ht ht') r h0 h1

end Granica.Porog
