# Поиск расстановок · The search for placements

Собрать всё нужное · Build everything: `src/sobrat.sh`. Запускать из корня проекта · Run from the project folder.

| Программа · Program | Что делает | What it does |
|---|---|---|
| **`noch.py`** | главный поиск: видеокарта собирает заготовки, перебор достраивает | the main search: the card collects leftovers, the exact search completes them |
| `pravilo.py` | доски до 450 за секунды, ядро по формуле | boards up to 450 in seconds, core by formula |
| `nachala.py`, `luchshe.py`, `linii.cpp`, `mesta.cpp`, `yadro_mc.cpp`, `zamena.txt` | начало для доски: четыре лишние линии и ядро | the start of a board: four excess lines and a core |
| `karta4.cpp`, `karta_shader.h`, `karta_cuda.cu`, `karta_cuda.h` | сбор заготовок на видеокарте | collecting leftovers on the card |
| `otsev.h`, `ostatok.h`, `skolko.cpp` | отсев безнадёжных заготовок, оценка числа решений | the sieve and the estimated number of solutions |
| `dostroyka.cpp`, `perebor2.h`, `perebor_ostatka.h`, `karta_perebor.cu` | достройка точным перебором | completing by exact search |
| `skachki2.cpp`, `polovina.py` | поиск без пустых ходов для малых досок | search without rejected moves, small boards |
| **`dve_proverki.sh`**, `proverka2.cpp`, `../check.py` | две независимые проверки расстановки | two independent checks of a placement |
| `reshatel3.py`, `tri.py`, `vidy2.py`, `perebor.cpp`, `dokazatelstvo.py`, `proverka_sert.py` | доски n = 4k+3: поиск, список наборов линий, сертификаты | boards n = 4k+3: search, list of line sets, certificates |
| `chetnye.py`, `chetyre.py`, `ugol.py`, `dva.py` | чётные доски | even boards |
| `svodka.py`, `svodka_vidy.py`, `tablica.py` | обновляют таблицы в описаниях | refresh the tables in the descriptions |
| `arenda.sh`, `proverka_gpu.cu`, `proba_karty.cpp` | проверка арендованной машины с картой | checking a rented machine |

Остальные файлы здесь это части перечисленных программ или более ранние версии, на которые те опираются. Старые опыты лежат в [starye](starye), программы к доказательствам в [dokazatelstva/src](../dokazatelstva/src). Что делает файл, сказано в его первых строках.

The other files here are parts of these programs or earlier versions they rely on. Old experiments are in [starye](starye), programs for the proofs in [dokazatelstva/src](../dokazatelstva/src). The first lines of every file say what it does.
