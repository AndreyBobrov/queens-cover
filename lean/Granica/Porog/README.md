# Порог без условия чётности на Lean (часть)

*In English.* Work in progress: a formalisation of the proof that for large n = 4k+1 no 2k+1 queens dominate the board, without the parity condition. **Done:** the edge lemmas, the gap lemma and the collapse theorem (`kollaps_yavno`). Also done: exact class sizes, the far-row bound, the common budget, the column-gap lemma C, the row-gap lemma G* and the range of distances (up to 0.0107n). **Not done:** the overflow lemma, the half-class lemma and the case analysis, so the threshold itself is not yet a Lean theorem. Statements are in `Osnova*.lean`, assembled theorems in `Sborka*.lean`; no `sorry`, no `native_decide`, standard axioms only.

Доказательство для людей: [dokazatelstva](../../../dokazatelstva/README.md). **Сам порог на Lean ещё не доказан.** Готовы общие части, на которых стоят все последние пороги.

**Главное, что доказано:** `kollaps_yavno` в `Sborka3.lean` (теорема K', коллапс). Если k >= 100 000 и 2k+1 ферзей накрывают доску, но условия чётности нет, то свободных столбцов и строк, которые дальше k от обоих крайних свободных, вместе больше k-47. Осталось доказать обратное: что их меньше.

| Лемма в тексте | Формулировка | Файл с доказательством |
|---|---|---|
| 2.1 (баланс на краю), [porog.md](../../../dokazatelstva/porog.md) | `KrayRavenstvo`, `Popadaniya`, `KrayChast` | `KrayRavenstvo`, `KrayPoteri` |
| 1 (потери на строке), 5 (половина диагоналей), [stroenie.md](../../../dokazatelstva/stroenie.md) | `LemmaStroka`, `LemmaPolovina` | `KrayPoteri`, `Polovina` |
| усиленная 5, используется в [porog400.md](../../../dokazatelstva/porog400.md) | `LemmaPolovinaSil` | `PolovinaSil` |
| A1 (две строки), [porog12.md](../../../dokazatelstva/porog12.md) | `LemmaDveStroki` | `DveStroki` |
| факты 1 и 3 (от ферзей к линиям) | `Svedenie2` | `Svedenie2` |
| 6-11 (заполненные края), [kraya.md](../../../dokazatelstva/kraya.md) | `LemmaZazor`, `LemmaKvadrat`, `LemmaDyra`, `LemmaLishnie`, `LemmaDalyokie`, `LemmaZakon` | `KrayPoteri`, `Kvadrat`, `Dyra`, `Dalyokie`, `Zakon` |
| 13, 14', 15', 15'', теорема K', [porog2m.md](../../../dokazatelstva/porog2m.md) | `LemmaUgol`, `LemmaPromezhutok`, `LemmaUchastok`, `LemmaBezPromezhutka`, `TeoremaKollaps` | `BezPromezhutka`, `Uchastok`, `Kollaps` |
| G (промежуток между строками) | `LemmaG` | `LemmaG` |
| 19 и 20 в одной точке | `TriStroki`, `TrojkaUV` | `VTochke` |
| 3.2(1) грубо, 16' пункты 1 и 2 (классы по модулю) | `LemmaRavnomernost`, `SummaZapasov`, `LemmaZapasKlassov`, `LemmaPustyeKlassy` | `Ravnomernost`, `Klassy16` |
| [porog400.md](../../../dokazatelstva/porog400.md): лемма 1 (шаг 4), лемма 4 | `LemmaRazmery`, `LemmaByudzhet` | `Razmery` |
| там же: лемма 3 и последнее её утверждение | `LemmaDalnie`, `LemmaDveStrokiVerh` | `Dalnie` |
| там же: лемма C | `LemmaC` | `LemmaC` |
| там же: «минус L» для левой стороны, лемма G* (шаги 2-4) | `LemmaPoteriSleva`, `LemmaGZv` | `PoteriZapas`, `LemmaGZv` |
| там же: лемма 1 целиком, но до 0,0107n вместо 0,0039n | `RavnomernostDo`, `LemmaZapasIzRavnomernosti` | `TeoremaF`, `FurieKlassy`, `PoteriZapas` |

**Не сделано:** перелив (лемма 2), половина класса (лемма H), усиленная лемма 20', разбор случаев.

**Отличия от текста.**
- Лемма 15'' доказана короче и без перебора 52 956 наборов дыр, но с постоянной 1646 вместо 524. Поэтому теорема K' здесь при k >= 100 000, а не 15 000; порогу 400 001 (k >= 100 000) этого ровно хватает, а порогу 320 001 (k >= 80 000) уже нет: там нужна постоянная из текста.
- Лемма 5 доказана прямым подсчётом на левой и верхней сторонах, без баланса на всём краю.
- Лемма 1 доказана до δ <= 0,0107n. Продлить границу предложил Gemini (0,0094n, с анализом Фурье), при переводе в Lean нашёлся путь без Фурье и с лучшей постоянной: `razmery_do_107` в `Sborka6.lean`.
- Лемма G* требует оценки перелива на местах, где класс чист только справа (`PerelivPravyj`). С чистотой всего класса она неверна (контрпример проверен в Lean, сюда не включён).
- В лемме 8 пересечение групп оценено точнее, в леммах 7 и 11 подсчёт упрощён.

**Как сделано.** Определения и формулировки (`Osnova*.lean`) написаны отдельно и проверены счётом на случайных накрытиях до того, как их начали доказывать. Доказательства писали параллельные запуски Claude, каждый в своём файле, без права менять формулировки. Человек-специалист это не проверял.
