# Расстановки · Placements

`qN_M.json`: доска N×N и M ферзей. В поле `queens` пары [столбец, строка], счёт от 0. Остальные поля говорят, как расстановка найдена. Проверка: `python3 check.py rezultaty/q1385_693.json` или обе сразу, `src/dve_proverki.sh`. Новые доски и уже известные: [BOARDS.md](../BOARDS.md).

`qN_M.json` holds a board N×N with M queens. `queens` lists pairs [column, row], counted from 0. The other fields say how the placement was found.
