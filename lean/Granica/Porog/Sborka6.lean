import Granica.Porog.Sborka5
import Granica.Porog.TeoremaF
import Granica.Porog.PoteriZapas
import Granica.Porog.LemmaGZv

/-!
# Порог 400 001: сборка шестого круга

`razmery_do_107`: лемма 1 целиком, при m ≤ 0,0107·n.
-/

namespace Granica.Porog

theorem ravnomernost107 : RavnomernostDo 107 := ravnomernost_107 svedenie2
theorem zapas107 : ZapasDo 107 := lemma_zapas_iz_ravnomernosti svedenie2 107 le_rfl ravnomernost107
/-- Лемма 16', пункт 1, следует из `zapas107`. -/
theorem lemmaZapasKlassov : LemmaZapasKlassov := fun k C m r t hk hC hm hn hr hr' ht ht' =>
  zapas107 k C m hk hC hm (by omega) r t hr hr' ht ht'
theorem lemmaPustyeKlassy : LemmaPustyeKlassy := lemma_pustye_klassy svedenie2 lemmaZapasKlassov
theorem lemmaPoteriSleva : LemmaPoteriSleva := lemma_poteri_sleva krayChast
theorem lemmaGZv : LemmaGZv := lemma_g_zv

/-- Лемма 1 (размеры классов) для любого нарушителя при m ≤ 0,0107·n. -/
theorem razmery_do_107 (k : ℕ) (C : Finset (ℤ × ℤ)) (m r : ℤ) (hk : 15000 ≤ k) (hC : Narushitel k C)
    (hm : 1 ≤ m) (hn : 10000 * m ≤ 107 * (4 * k + 1)) (h0 : 0 ≤ r) (h1 : r < m) :
    m * (klass (svobStolbtsy k C) m r).card ≤ 2 * k + 2 + 2 * m ∧
    m * (klass (svobStroki k C) m r).card ≤ 2 * k + 2 + 2 * m ∧
    2 * k ≤ m * (klass (zanSummy k C) m r).card + 2 * m + 4 ∧
    2 * k ≤ m * (klass (zanRaznosti C) m r).card + 2 * m + 4 :=
  lemmaRazmery k _ _ _ _ m (svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2) hm (zapas107 k C m hk hC hm hn) r h0 h1

end Granica.Porog
