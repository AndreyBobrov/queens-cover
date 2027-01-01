# Доказательства без условия чётности

*In English.* A placement of 2k+1 queens covering the board n = 4k+1 satisfies the *parity condition* if it occupies all rows of one parity and all columns of one parity. Under that condition n <= 2345 ([proof](../granica.en.md), checked in Lean). The files here deal with the remaining placements ("violators"). **Current result: there are none for n >= 80 001** ([porog80.md](porog80.md), a self-contained text). All texts are in Russian. They were written by AI models (Claude, Gemini) and checked by separate programs; no human has read them yet. A large part of the lemmas, including the collapse theorem, is formalised in Lean ([list](../lean/Granica/Porog/README.md)); the overflow lemma, the current form of the half-class lemma, the lemmas on colours and the case analysis are not.

*Нарушитель*: расстановка 2k+1 ферзей, которая накрывает доску n = 4k+1, но занимает не все строки одной чётности или не все столбцы одной чётности. Без нарушителей последняя доска ряда не больше 2345 ([granica.md](../granica.md)).

## Что известно
| Доски | Нарушители | Откуда |
|---|---|---|
| 17 | есть, 12 расстановок | полный перебор |
| 21, 25, 29, 33, 37, 41 | нет | полный перебор, [otsevy.md](otsevy.md) |
| от 45 до 79 997 | **неизвестно** | предположение: нет, [stroenie.md](stroenie.md) |
| от 80 001 | нет | [porog80.md](porog80.md) |

## Что читать
**Нынешний порог: [porog80.md](porog80.md).** Это самостоятельный текст, прежние файлы для него не нужны. Мысль изложена в разделе 0 на полстраницы, главное в части I. Там же (раздел 7) сказано, что проверено в Lean и что нет.

**Путь к порогу 2349** (тогда граница 2345 верна без условия чётности). Другой подход: разобрать, как стоят свободные линии у краёв доски.
1. [splosh.md](splosh.md): **другой подход, который может дойти до 2349.** Если края сплошные (19 крайних свободных линий подряд с каждой стороны), нарушителей нет уже при n >= 1281; при n >= 2349 это проверено в Lean без допущений. Края общего вида не разобраны, поэтому общий порог это не меняет.
2. [ugol.md](ugol.md): шаг к несплошным краям. Если у угла нет потерь, свободные линии стоят решёткой с одним шагом. С потерями пока не доказано. Проверено в Lean.
3. [okno.md](okno.md): что верно между потерями. На любом куске строки без потерь столбцы идут по строгому узору, угол и посторонние диагонали ни при чём. Проверено в Lean.
4. [reshetka.md](reshetka.md): при n >= 2349 край не бывает решёткой с шагом 2 и больше, даже с пятью дырами и несколькими посторонними линиями. Проверено в Lean без допущений.
5. [pochti.md](pochti.md): при n >= 2349 край не бывает и почти сплошным: до пяти дыр у каждого из двух краёв и до трёх пропущенных строк. Проверено в Lean без допущений. До порога 2349 остаются края с потерями.
6. [razrezh.md](razrezh.md): при n >= 2349 край не бывает и очень разреженным: оба первых промежутка между свободными строками не могут быть 59 и больше, а равные промежутки больше 12. Короткое доказательство, проверено в Lean без допущений. Промежутки поменьше с потерями пока не разобраны.
7. [ugol-poteri.md](ugol-poteri.md): **угол с потерями.** При n >= 2349 возле любого угла, где много свободных строк и столбцов, много и занятых диагоналей поперёк угла. Если таких диагоналей мало, край не бывает ни сплошным, ни решёткой, сколько бы ни было дыр. Проверено в Lean без допущений.
8. [kraj-bez-progressij.md](kraj-bez-progressij.md): **край без прогрессий.** При n >= 2349 на краю нарушителя не бывает 12 свободных линий подряд, не бывают свободны 35 линий с шагом 2, 3 или 4 (остальные линии любые), а с большим шагом только вперемешку с линиями нескольких других классов. Проверено в Lean без допущений.
9. [posle-promezhutka.md](posle-promezhutka.md): **после промежутка.** Если у края нарушителя есть пустой промежуток, за ним не бывает длинной прогрессии свободных линий с небольшим шагом, даже когда до неё лежит много других (на доске 2349 при шаге 1 до 254). Проверено в Lean без допущений.

**Ещё:** [stroenie.md](stroenie.md) предположение, что нарушителей нет уже с доски 289, и доводы за него; [otsevy.md](otsevy.md) перебор досок 21-41; [kraya.md](kraya.md) что следует из заполненных краёв.

## Как опускался порог
| Порог | Файл | Кто нашёл |
|---:|---|---|
| 10^(1,5·10^15) | [porog.md](porog.md) | Gemini, по доказательству Korsky |
| 2,8·10^12 | [porog12.md](porog12.md) | Gemini |
| 6·10^7 | [porog7.md](porog7.md) | Claude |
| 2 000 001 | [porog2m.md](porog2m.md) | Gemini |
| 960 001 | [porog960.md](porog960.md) | Claude |
| 400 001 | [porog400.md](porog400.md) | Claude, проверил и упростил Gemini |
| 320 001 | [porog320.md](porog320.md) | Gemini (теоремы F и T3), усилил и собрал Claude |
| 160 001 | [porog160.md](porog160.md) | Claude, проверил Gemini |
| **80 001** | [porog80.md](porog80.md) | Gemini (два усиления, ступени), Claude (цвета и цепочки, единый текст) |

## Программы
Лежат рядом, в [src](src). Команды в текстах запускаются **из этой папки** (`dokazatelstva/`).

| Папка | К чему |
|---|---|
| `src/posle-promezhutka`, `src/kraj-bez-progressij`, `src/ugol-poteri`, `src/porog80`, `src/porog160`, `src/porog320`, `src/porog400`, `src/porog960`, `src/porog2m`, `src/porog7`, `src/porog12`, `src/porog` | проверки к одноимённым файлам |
| `src/stroenie` | к `stroenie.md` и `kraya.md` |
| `src/perebor` | полный перебор досок без условия чётности, к `otsevy.md` |
| `src/granica` | граница 2345, к [granica.md](../granica.md) |

**Проверить нынешний порог** (g++, Python без библиотек; процессор с AVX2):

    cd src/porog80
    P=8 python3 vtoraya.py      # вторая программа, весь счёт; итог в itog2.txt
    P=8 python3 vedi.py         # первая программа, весь счёт; итог в stupeni.txt
    python3 summy80.py          # распределения потерь
