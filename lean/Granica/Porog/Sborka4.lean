import Granica.Porog.Sborka3
import Granica.Porog.Ravnomernost
import Granica.Porog.Klassy16

/-!
# Порог: сборка четвёртого круга (классы по модулю)
-/

namespace Granica.Porog

theorem lemmaRavnomernost : LemmaRavnomernost := lemma_ravnomernost svedenie2
theorem summaZapasov : SummaZapasov := summa_zapasov
theorem lemmaZapasKlassov : LemmaZapasKlassov := lemma_zapas_klassov svedenie2 lemmaRavnomernost
theorem lemmaPustyeKlassy : LemmaPustyeKlassy := lemma_pustye_klassy svedenie2 lemmaZapasKlassov

end Granica.Porog
