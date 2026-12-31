# Доказательства без условия чётности

*In English.* A placement of 2k+1 queens covering the board n = 4k+1 satisfies the *parity condition* if it occupies all rows of one parity and all columns of one parity. Under that condition n <= 2345 ([proof](../granica.en.md), checked in Lean). The files here deal with the remaining placements ("violators"). **Current result: there are none for n >= 320 001** ([porog320.md](porog320.md)). All texts are in Russian. They were written by AI models (Claude, Gemini) and checked by separate programs; no human has read them yet. More than half of the lemmas, including the collapse theorem and both gap lemmas, are formalised in Lean ([list](../lean/Granica/Porog/README.md)); the overflow lemma, the half-class lemma and the case analysis are not.

*Нарушитель*: расстановка 2k+1 ферзей, которая накрывает доску n = 4k+1, но занимает не все строки одной чётности или не все столбцы одной чётности. Без нарушителей последняя доска ряда не больше 2345 ([granica.md](../granica.md)).

## Что известно
| Доски | Нарушители | Откуда |
|---|---|---|
| 17 | есть, 12 расстановок | полный перебор |
| 21, 25, 29, 33, 37, 41 | нет | полный перебор, [otsevy.md](otsevy.md) |
| от 45 до 319 997 | **неизвестно** | предположение: нет, [stroenie.md](stroenie.md) |
| от 320 001 | нет | [porog320.md](porog320.md) |

## Что читать и в каком порядке
Нынешнее доказательство стоит на нескольких файлах. Если читать всё с начала:
1. [porog.md](porog.md), начало (факты 1-4) и шаг 2 до леммы 3.2: баланс на краю прямоугольника (лемма 2.1), равномерность по модулю.
2. [stroenie.md](stroenie.md), леммы 1-5: через край проходит не больше половины диагоналей.
3. [kraya.md](kraya.md), леммы 6-11: если края заполнены, получается противоречие.
4. [porog12.md](porog12.md), только лемма A1.
5. [porog7.md](porog7.md), леммы 13-19: сравнение трёх строк.
6. [porog2m.md](porog2m.md): усиленные леммы 14-17, лемма о промежутке, схема разбора случаев.
7. [porog960.md](porog960.md), разделы 1-3: лемма о половине класса.
8. [porog400.md](porog400.md): пять усилений, все оценки в нынешнем виде.
9. [porog320.md](porog320.md): граница расстояний 0,0107n, три строки подряд и итог.
10. [splosh.md](splosh.md): **другой подход, который может дойти до 2349.** Если края сплошные (19 крайних свободных линий подряд с каждой стороны), нарушителей нет уже при n >= 1281; при n >= 2349 это проверено в Lean без допущений. Края общего вида не разобраны, поэтому общий порог это не меняет.
11. [ugol.md](ugol.md): шаг к несплошным краям. Если у угла нет потерь, свободные линии стоят решёткой с одним шагом. С потерями пока не доказано.
12. [reshetka.md](reshetka.md): при n >= 2349 край не бывает решёткой с шагом от 2 до 60, даже с пятью дырами и несколькими посторонними линиями.
13. [pochti.md](pochti.md): при n >= 2349 край не бывает и почти сплошным: до пяти дыр у каждого из двух краёв и до трёх пропущенных строк. После этого до порога 2349 не хватает только теоремы об угле с потерями.

Чтобы понять идею, хватит начала `porog7.md`, `porog960.md` и `porog400.md`.

**Проверено в Lean** ([перечень](../lean/Granica/Porog/README.md)): из шагов 1-4 всё, что нужно дальше (леммы 2-4 из `stroenie.md` теперь не используются и не переводились), из шагов 5-6 теорема о коллапсе, лемма G, сравнение строк в точке и часть леммы о классах. Из шага 8 проверены усиленная лемма 5, леммы 1, 3, 4, C, G*, H (половина класса) и 20', из шага 9 граница расстояний и шаги 1 и 3 теоремы T3. Теорема о коллапсе проверена при k >= 3500. **Не проверено:** перелив (лемма 2; леммы C, G*, H и 20' берут его допущением), сборка теоремы T3, разбор случаев.

## Как опускался порог
| Порог | Файл | Кто нашёл | Нужен ли сейчас |
|---:|---|---|---|
| 10^(1,5·10^15) | [porog.md](porog.md) | Gemini, по доказательству Korsky | леммы нужны |
| 2,8·10^12 | [porog12.md](porog12.md) | Gemini | только лемма A1 |
| 6·10^7 | [porog7.md](porog7.md) | Claude | леммы нужны |
| 2 000 001 | [porog2m.md](porog2m.md) | Gemini | леммы нужны |
| 960 001 | [porog960.md](porog960.md) | Claude | леммы нужны |
| 400 001 | [porog400.md](porog400.md) | Claude, проверил и упростил Gemini | леммы нужны |
| **320 001** | [porog320.md](porog320.md) | Gemini (теоремы F и T3), усилил и собрал Claude | нынешний |

## Программы
Лежат рядом, в [src](src). Команды в текстах запускаются **из этой папки** (`dokazatelstva/`).

| Папка | К чему |
|---|---|
| `src/porog320`, `src/porog400`, `src/porog960`, `src/porog2m`, `src/porog7`, `src/porog12`, `src/porog` | проверки к одноимённым файлам |
| `src/stroenie` | к `stroenie.md` и `kraya.md` |
| `src/perebor` | полный перебор досок без условия чётности, к `otsevy.md` |
| `src/granica` | граница 2345, к [granica.md](../granica.md) |

**Проверить нынешний порог** (нужен numpy, около 20 секунд):

    cd src/porog960 && gunzip -k derevo_*.txt.gz && python3 proverka_dereva.py
