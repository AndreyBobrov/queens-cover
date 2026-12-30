import Granica.Porog.KrayRavenstvo
import Granica.Porog.KrayPoteri
import Granica.Porog.Polovina
import Granica.Porog.DveStroki
import Granica.Porog.Uchastok

/-!
# Порог: сборка

Леммы доказаны в своих файлах, часть с гипотезами. Здесь гипотезы подставлены,
и каждая формулировка из `Osnova.lean` становится безусловной теоремой.
-/

namespace Granica.Porog

theorem krayChast : KrayChast := kray_chast popadaniya kray_ravenstvo
theorem lemmaStroka : LemmaStroka := lemma_stroka krayChast
theorem lemmaZazor : LemmaZazor := lemma_zazor
theorem lemmaPolovina : LemmaPolovina := lemma_polovina
theorem lemmaDveStroki : LemmaDveStroki := lemma_dve_stroki krayChast lemmaStroka
theorem lemmaUchastok : LemmaUchastok := lemma_uchastok
theorem lemmaPromezhutok : LemmaPromezhutok := lemma_promezhutok

end Granica.Porog
