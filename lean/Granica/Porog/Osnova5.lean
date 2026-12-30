import Granica.Porog.Osnova

/-!
# Порог: усиленная лемма о половине диагоналей

Замена `LemmaPolovina`: запас входит один раз, если прямоугольник не шире, чем выше,
а иначе разность размеров берётся со знаком. Доказательства здесь нет.
-/

namespace Granica.Porog

open Finset

/-- Усиленная лемма 5. Множества непусты, одиночные разрешены. -/
def LemmaPolovinaSil : Prop := ∀ (E F U V : Finset ℤ) (a b c t : ℤ), Nakryto E F U V →
  Kraya E a b → Kraya F c t →
  (b - a ≤ t - c →
    2 * ((V.filter (· ≤ c - a)).card : ℤ) ≤ V.card + zapas E F U V + 1 ∧
    2 * ((U.filter (· ≤ c + b)).card : ℤ) ≤ U.card + zapas E F U V + 1) ∧
  (t - c < b - a →
    2 * ((V.filter (· ≤ c - a)).card : ℤ) ≤ V.card + ((E.card : ℤ) - F.card) + 2 * zapas E F U V ∧
    2 * ((U.filter (· ≤ c + b)).card : ℤ) ≤ U.card + ((E.card : ℤ) - F.card) + 2 * zapas E F U V)

end Granica.Porog
