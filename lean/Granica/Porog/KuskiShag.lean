import Granica.Porog.Dyry

/-!
# Внутренние куски с шагом 2d (`LemmaKuskiShag`, `dokazatelstva/reshetka.md`, пункт 2)

Частный случай `kuski_dyry` из `Dyry.lean`: окно 29 строк, не больше пяти дыр.
-/

namespace Granica.Porog

open Finset

/-- Во внутренних кусках не больше 6·(потери двух строк) + d мест. -/
theorem kuski_shag {E F U V : Finset ℤ} {a b c d : ℤ} (hN : Nakryto E F U V) (hd : 1 ≤ d) (hc : c ∈ F)
    (hcd : c + d ∈ F) (hc2 : c + 2 * d ∈ F) (h5 : ((Icc (3 : ℤ) 29).filter fun j => c + j * d ∉ F).card ≤ 5)
    (h22 : potStr E U V a b c + potStr E U V a b (c + d) ≤ 22) :
    ((vnutr V a b c d).card : ℤ) ≤ 6 * (potStr E U V a b c + potStr E U V a b (c + d)) + d := by
  have := kuski_dyry (a := a) (b := b) (h := 5) hN hd hc hcd hc2 h5 (by push_cast; omega)
  push_cast at this
  omega

theorem lemma_kuski_shag : LemmaKuskiShag := fun E F U V a b c d hN _ hd hc hcd hc2 h5 h8 h14 => by
  have := kuski_shag (a := a) (b := b) hN hd hc hcd hc2 h5 (by omega)
  omega

end Granica.Porog

#print axioms Granica.Porog.lemma_kuski_shag
