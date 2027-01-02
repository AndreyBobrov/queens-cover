# Порог без условия чётности на Lean (часть)

*In English.* Work in progress: a formalisation of the proof that for large n = 4k+1 no 2k+1 queens dominate the board, without the parity condition. **Done:** the edge lemmas, the gap lemma and the collapse theorem (`kollaps_ot_3500`, k >= 3500). Also done: exact class sizes, the far-row bound, the common budget, the column-gap lemma C, the row-gap lemma G*, the range of distances (up to 0.0107n) the half-class lemma (`polovina_klassa`) and the bounds from three or four free rows (`lemma20_ravnye`, `lemma20_raznye`). Lemmas C, G*, the half-class lemma and lemma 20' take the overflow bound as a hypothesis. **Not done:** the overflow lemma itself, the assembly of theorem T3 and the case analysis, so the threshold itself is not yet a Lean theorem. Statements are in `Osnova*.lean`, assembled theorems in `Sborka*.lean`; no `sorry`, no `native_decide`, standard axioms only.

**С чего начать читать:** [CHITAT.md](../../CHITAT.md) ([English](../../HOW-TO-READ.md)).

Доказательство для людей: [dokazatelstva](../../../dokazatelstva/README.md). **Сам порог на Lean ещё не доказан.** Готовы общие части, на которых стоят все последние пороги.

**Главное, что доказано:** `kollaps_ot_3500` в `Sborka7.lean` (теорема K', коллапс). Если k >= 3500 и 2k+1 ферзей накрывают доску, но условия чётности нет, то свободных столбцов и строк, которые дальше k от обоих крайних свободных, вместе больше k-47. Осталось доказать обратное: что их меньше.

| Лемма в тексте | Формулировка | Файл с доказательством |
|---|---|---|
| 2.1 (баланс на краю), [porog.md](../../../dokazatelstva/porog.md) | `KrayRavenstvo`, `Popadaniya`, `KrayChast` | `KrayRavenstvo`, `KrayPoteri` |
| 1 (потери на строке), 5 (половина диагоналей), [stroenie.md](../../../dokazatelstva/stroenie.md) | `LemmaStroka`, `LemmaPolovina` | `KrayPoteri`, `Polovina` |
| усиленная 5, используется в [porog400.md](../../../dokazatelstva/porog400.md) | `LemmaPolovinaSil` | `PolovinaSil` |
| A1 (две строки), [porog12.md](../../../dokazatelstva/porog12.md) | `LemmaDveStroki` | `DveStroki` |
| факты 1 и 3 (от ферзей к линиям) | `Svedenie2` | `Svedenie2` |
| 6-11 (заполненные края), [kraya.md](../../../dokazatelstva/kraya.md) | `LemmaZazor`, `LemmaKvadrat`, `LemmaDyra`, `LemmaLishnie`, `LemmaDalyokie`; лемма 11 это `zakon_ot_3500` | `KrayPoteri`, `Kvadrat`, `Dyra`, `Dalyokie`, `Kollaps` |
| 13, 14', 15', 15'', теорема K', [porog2m.md](../../../dokazatelstva/porog2m.md) | `LemmaUgol`, `LemmaPromezhutok`, `LemmaUchastok`, `BezPromezhutkaDo`, `KollapsDo` | `UgolPoteri`, `Uchastok`, `BezPromezhutka`, `Kollaps` |
| 19 и 20 в одной точке | `TriStroki`, `TrojkaUV` | `VTochke` |
| 16' пункты 1 и 2 (классы по модулю) | `SummaZapasov`, `LemmaZapasKlassov`, `LemmaPustyeKlassy` | `Klassy16`, `Sborka6` |
| [porog400.md](../../../dokazatelstva/porog400.md): лемма 1 (шаг 4), лемма 4 | `LemmaRazmery`, `LemmaByudzhet` | `Razmery` |
| там же: лемма 3 и последнее её утверждение | `LemmaDalnie`, `LemmaDveStrokiVerh` | `Dalnie` |
| там же: лемма C | `LemmaC` | `LemmaC` |
| там же: «минус L» для левой стороны, лемма G* (шаги 2-4) | `LemmaPoteriSleva`, `LemmaGZv` | `PoteriZapas`, `LemmaGZv` |
| там же: лемма 1 целиком, но до 0,0107n вместо 0,0039n | `RavnomernostDo`, `LemmaZapasIzRavnomernosti` | `TeoremaF`, `FerziPoKlassam`, `FurieKlassy`, `PoteriZapas` |
| [porog320.md](../../../dokazatelstva/porog320.md): теорема T3, шаги 1 и 3 | `LemmaTriPodryad`, `TeoremaTri` | `TriStrokiPodryad` |
| [porog960.md](../../../dokazatelstva/porog960.md), раздел 2, и [porog400.md](../../../dokazatelstva/porog400.md), раздел 5: лемма H (половина класса) | `LemmaVidy`, `LemmaOdnaPara`, `LemmaOpory`, `LemmaStorona`, `LemmaH` | `VidyKlassov`, `OdnaPara`, `Opory`, `Storona`, `PolovinaKlassa` |
| [porog960.md](../../../dokazatelstva/porog960.md), раздел 3: лемма 20'; лемма 19 | `LemmaHDve`, `LemmaTrojkaRavnye`, `LemmaTrojkaChislo`, `LemmaTriStrokiChislo` | `PolovinaKlassa`, `TrojkaRavnye`, `TrojkaChislo` |
| отражение столбцов, связь видов перелива | `LemmaOtrazhenie`, `LemmaPerelivSvyaz` | `Otrazhenie9` |

## Сплошные края: теорема без допущений
`net_so_sploshnymi_krayami` в `Sborka10.lean`: если n = 4k+1 >= 2349, 2k+1 ферзей накрывают доску, а условия чётности нет, то хотя бы с одной стороны 19 крайних свободных линий не идут подряд. Перелив здесь не нужен, недоказанных гипотез нет. Текст: [splosh.md](../../../dokazatelstva/splosh.md).

*In English.* `net_so_sploshnymi_krayami` is unconditional: for n >= 2349 a dominating placement of 2k+1 queens without the parity condition cannot have its 19 outermost empty lines consecutive on all four sides.

| Лемма в тексте | Формулировка | Файл |
|---|---|---|
| потери на краю | `LemmaPoteriKraya` | `PoteriKraya` |
| 1 и 2 (лишние у края) | `LemmaKrajNiz`, `LemmaKrajVerh` | `KrajSplosh` |
| 3 (сплошные куски) | `LemmaOtrezki` | `Otrezki` |
| 4 (обе чётности на одном месте) | `LemmaSerediny`, сильнее `serediny_sil` | `Serediny` |
| Ж1 и суммы раздела 5 | `LemmaZh1`, `LemmaOsi`, `LemmaKuski`, `LemmaFerzi` | `Potentsial` |
| сборка | `SploshDo` | `Splosh`, `Sborka10` |

## Несплошные края: четыре теоремы без допущений
Все для n = 4k+1 >= 2349, 2k+1 ферзей и без условия чётности.
- `net_reshetki` (`Sborka13.lean`): свободные линии у угла не идут с шагом d >= 2, даже с пятью дырами и несколькими посторонними линиями. Текст: [reshetka.md](../../../dokazatelstva/reshetka.md).
- `net_pochti_sploshnyh_krayov` (`Sborka14.lean`): у двух противоположных краёв свободные строки не идут почти подряд. Текст: [pochti.md](../../../dokazatelstva/pochti.md).
- `net_razrezhennyh` (`Razrezh.lean`): первые три свободные строки не стоят далеко друг от друга: оба промежутка не бывают 59 и больше, равные не бывают 13 и больше. `srednyaya_stroka`: то же для любых трёх свободных строк с равным шагом. Условие чётности здесь не участвует совсем. Текст: [razrezh.md](../../../dokazatelstva/razrezh.md), лемма о плохих классах это `lemmaDveStroki`.
- `ugol_reshetka_lev_niz`, `ugol_reshetka` (`UgolReshetka.lean`): **угол это решётка**, теорема 1 из [ugol-poteri.md](../../../dokazatelstva/ugol-poteri.md). Если у угла больше N свободных столбцов и больше N строк, а занятых диагоналей поперёк угла p и N >= 24+9p, то свободные линии у угла стоят с одним шагом, дыр не больше 8+p. Годится для любого накрытия 2k+1 ферзями, условия чётности и n >= 2349 не нужны. Без допущений.
- `shag_raven_odnomu`, `ugol_sploshnoj` (`ShagDva.lean`): теорема 2 того же текста: у нарушителя при n >= 2349 шаг этой решётки равен 1, то есть угол сплошной. Без допущений.
- **`net_ugla_s_poteryami`, `net_ugla_lev_niz`, `net_sploshnogo_ugla` (`UgolSploshnoj1-3.lean`): вся теорема из [ugol-poteri.md](../../../dokazatelstva/ugol-poteri.md).** При n >= 2349 у угла нарушителя, где в пределах m больше N свободных столбцов и больше N строк, занятых диагоналей поперёк угла больше, чем меньшее из (N-24)/9 и (N-134)/2. Без допущений. `net_ugla_lev_niz` то же для левого нижнего угла, без вспомогательных обозначений.
- **Край без прогрессий (`KrajBez1-5.lean`), теоремы 4-7 из [kraj-bez-progressij.md](../../../dokazatelstva/kraj-bez-progressij.md).** Линии нумеруются от крайней свободной вглубь доски, край любой из четырёх, n >= 2349, нарушитель, без допущений: `net_12_podryad` (линии 0-11 не все свободны), `net_kuska` (нет 21+4i свободных подряд, перед которыми ровно i свободных, i <= 25), `devyat_zanyatyh` (среди линий 0-125 занято не меньше девяти), `net_cherez_d` (линии 0, d, ..., 34d не все свободны при d = 2, 3, 4, прочие любые), `net_reshetki_i_klassa` (то же при любом d >= 2, если прочие в одном классе), `storony_ne_korotkie` (стороны не меньше 2k+17). Для любого накрытия 2k+1 ферзями: `net_redkih_uglov`, `dlinnaya_storona`.
- **Линии после пустого промежутка (`Trojka12a-g.lean`).** Нарушитель, n >= 2349, любой край, без допущений. `net_reshetki_sil`: если где-то у края 18d занятых линий подряд, то после них не бывает длинной сплошной прогрессии с шагом d, пока перед ней не больше i свободных линий; при d = 1 это i до 254 (доска 2349; само неравенство верно и до 287, но столько места на ней нет). `net_trojki_sil`: то же для прогрессии с пропусками. `net_ugla_73`: усиление `net_ugla_s_poteryami`, 73 вместо 134. `zanyato_bolshe`: среди линий 0, ..., 20+11s занято больше s (s <= 8). `para_strok`: две свободные строки на расстоянии 1-4, накрытые у края одинаково, стоят потери. `desyat_summ`: у каждого угла с 106 линиями каждого вида не меньше десяти диагоналей поперёк. Текст: [posle-promezhutka.md](../../../dokazatelstva/posle-promezhutka.md).
- `kuski` (`KuskiDyry.lean`): лемма о кусках для любого шага и любых дыр, для строк и столбцов, сумм и разностей.
- `net_pustyh_obshchee` (`NetPustyh.lean`): нет пустых классов столбцов и строк по модулю m, если 3m²+19 <= k (здесь n может быть и меньше 2349).

Без ферзей, для любых накрытий: `okno`, `sosedi`, `granitsy` (чистое окно, [okno.md](../../../dokazatelstva/okno.md)) и `ugol` (угол без потерь, [ugol.md](../../../dokazatelstva/ugol.md)) в `Okno.lean`.

*In English.* For n >= 2349, a dominating placement of 2k+1 queens without the parity condition cannot have empty lines forming a progression with difference d >= 2 near a corner (`net_reshetki`), nor almost consecutive empty rows near both opposite edges (`net_pochti_sploshnyh_krayov`). The three outermost empty rows cannot be far apart: not both gaps >= 59, no equal gaps >= 13 (`net_razrezhennyh`, for any dominating placement). All are unconditional. Edges of general shape remain open.

| Лемма в тексте | Формулировка | Файл |
|---|---|---|
| решётка, пункты 1, 3, 4 | `LemmaRaznostiNiza`, `LemmaHvosty`, `LemmaMestaKlassa` | `Hvosty` |
| решётка, пункт 2 | `LemmaKuskiShag`, сильнее `kuski_shag` | `KuskiShag`, по сути `kuski_dyry` в `Dyry` |
| решётка, пустые классы | `LemmaNetPustyh` | `NetPustyh`, `FerziPoKlassam` |
| решётка, сборка | `ReshetkaDo` | `Sborka11`, `Sborka13` |
| почти сплошной край, лемма 1 | `LemmaDyryNiz`, `LemmaDyryVerh` | `Dyry` |
| лемма 2 (согласование краёв, Gemini) | `LemmaSoglasovanie` | `Soglasovanie` |
| лемма 3 (цена дыры) | `LemmaChetyreStorony`, `LemmaCenaDyry`, `LemmaZahod` | `Zahod` |
| раздел 5 | `PochtiFinish` | `PochtiFinish` |
| сборка | `PochtiGeometriya`, `PochtiDo` | `Sborka12`, `Sborka14` |

## Чего ещё нет
**Для порога 2801** ([porog28.md](../../../dokazatelstva/porog28.md), нынешний, продолжает [porog14.md](../../../dokazatelstva/porog14.md)) в Lean есть: сплошной угол невозможен (`net_sploshnogo_ugla`), среди первых линий края занято не меньше девяти (`devyat_zanyatyh`), хвосты и лемма К (`KrajBez2.lean`), число диагоналей на строке (`mest_ne_menshe`), леммы о крае и половине, общий бюджет, размеры классов при k >= 15 000. Нет: леммы о плохих классах и цены пары, правил закрытия, размеров классов при меньших k, уточнений из нового текста и самого разбора случаев. Теорема о коллапсе этому порогу не нужна.

**Не сделано:** перелив (лемма 2), сборка теоремы T3, разбор случаев.

**Отличия от текста.**
- Лемма 15'' доказана короче, без перебора 52 956 наборов дыр и с лучшей постоянной: 444 вместо 524 (`BezPromezhutka`). Теорема K' доказана при k >= 3500 вместо 15 000 (`Kollaps`): если пустых мест больше 112, то хотя бы одна ось почти заполнена, и главное слагаемое в законе параллелограмма сокращается. Прежние версии убраны, они есть в истории репозитория.
- Лемма 5 доказана прямым подсчётом на левой и верхней сторонах, без баланса на всём краю.
- Лемма 1 доказана до δ <= 0,0107n. Продлить границу предложил Gemini (0,0094n, с анализом Фурье), при переводе в Lean нашёлся путь без Фурье и с лучшей постоянной: `razmery_do_107` в `Sborka6.lean`.
- Лемма G* требует оценки перелива на местах, где класс чист только справа (`PerelivPravyj`). С чистотой всего класса она неверна (контрпример проверен в Lean, сюда не включён).
- Лемма H разрезана на пять частей. Правая половина рассуждения получена из левой отражением столбцов. Перелив взят допущением в одной форме (`PerelivMinus`), из неё следуют обе прежние (`LemmaPerelivSvyaz`), так что доказать его достаточно один раз. Для любого нарушителя: `polovina_klassa` в `Sborka8.lean`.
- Лемма 20' доказана с меньшими постоянными: потери стоят R вместо 5R (равные расстояния) и 2R вместо 9R (разные). Для равных расстояний доказательство другое: одна сумма с вспомогательной функцией вместо счёта по классам. Для любого нарушителя: `lemma20_ravnye`, `lemma20_raznye` в `Sborka9.lean`.
- В лемме 8 пересечение групп оценено точнее, в леммах 7 и 11 подсчёт упрощён.

**Как сделано.** Определения и формулировки (`Osnova*.lean`) написаны отдельно и проверены счётом на случайных накрытиях до того, как их начали доказывать. Доказательства писали параллельные запуски Claude, каждый в своём файле, без права менять формулировки. Человек-специалист это не проверял.
