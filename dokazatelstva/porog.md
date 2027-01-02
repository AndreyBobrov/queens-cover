# Явный порог без условия чётности

**Прежний порог, файл оставлен для истории.** Нынешний: 2801, доказательство в файлах [porog14.md](porog14.md), [porog6.md](porog6.md), [porog3.md](porog3.md) и [porog28.md](porog28.md), по порядку; этот файл для него читать не нужно.

**Теорема.** Пусть n = 4k+1 >= 10^(1,5·10^15). Тогда (n+1)/2 = 2k+1 ферзей не накрывают доску n×n **ни при каком расположении**.

Порог огромный (в самом числе полтора квадриллиона цифр), для поиска расстановок он бесполезен. Смысл в другом: раньше для любых расстановок было известно только «начиная с некоторого n», без числа (S. Korsky, [Hexagon 2612.00069](https://hexagonmath.org/2612.00069v1); Бабичев и Бабичева, [arXiv 2612.30243](https://arxiv.org/abs/2612.30243); Y. Kong, [queen-domination-limit](https://github.com/YixiangKong/queen-domination-limit), проверено в Lean). Другого явного порога мы не нашли (поиск 29 декабря 2026). При условии О (заняты все строки одной чётности и все столбцы одной чётности) порог намного меньше: 2345, см. [granica.md](../granica.md).

**Как устроено.** Это доказательство Korsky, в котором предельный переход заменён конечными оценками. Нарушитель: накрывающая расстановка 2k+1 ферзей без условия О. Доказывается, что при таких n нарушителей нет; расстановки с условием О исключает теорема Kong (n >= 400001, Lean) или [granica.md](../granica.md).
1. Номера строк, столбцов и диагоналей делятся на классы по модулю M. Ферзей так мало, что почти для каждой пары классов край прямоугольника свободных клеток закрыт без лишнего (леммы 2.1, 3.2).
2. Тогда занятые диагонали класса образуют почти отрезок, а средние значения согласованы (леммы 2.3, 2.4, 3.3).
3. Поэтому разброс диагоналей мал: сумма дисперсий около 1/24. Закон параллелограмма требует не меньше 1/12. Противоречие.

**Кто и что проверил.** Доказательство нашла модель Gemini (Google) по нашему заданию. Claude (Anthropic) прочитал его построчно, исправил одну описку (13/n вместо 12/n в лемме 3.2, на итог не влияет), пересчитал все постоянные своей программой (`src/porog/porog_konstanty.py`) и испытал леммы на случайных накрытиях (`src/porog/porog_lemmy.py`, `src/porog/porog_lemma24.py`). Часть 3 леммы 4.3 (собственные значения матриц) проверена не выкладкой, а счётом по сетке: вышло 17,62 при заявленных 18,35. На теорему 3.4 с порогом 10^(4·10^19) эта лемма не влияет, она проверена выкладками целиком. Рецензии и формальной проверки не было. Если найдёте ошибку, откройте issue.

**Замечание о величине порога.** Ниже доказано 10^(4·10^19) (теорема 3.4), затем 10^(6·10^15) (теорема 4.5). Последнее число уменьшается ещё вчетверо в показателе. В случае 2 леммы 4.4 выпуклая функция a/v + bv на отрезке от k_fact до Q оценена как 2·sqrt(ab/k_fact), а на самом деле на обоих концах она равна sqrt(ab/k_fact) плюс ничтожная добавка. Поэтому те же оценки верны при k_fact = 3·10^15. Тогда log10 M < 1,4103·10^15, log10 N_0 > 8,9·10^13, условие обрезки 5,91·10^13 < log10(ρN_0) выполнено, остальные числа не меняются, и получается 10^(1,5·10^15).

Нумерация лемм и шагов сохранена из исходного отчёта, поэтому начинается с шага 2; шаг 1 был обсуждением, леммы 2.2 нет, она не нужна.

---

## Обозначения и основные факты

Работаем на доске $n \times n$ при $n = 4k + 1$ в координатах $x, y \in I_n := \{-2k, -2k+1, \dots, 2k\}$, с $q = 2k + 1$ ферзями. Диагонали задаются как
$$d = y - x, \qquad s = x + y$$

Множества занятых линий без повторов: $C, R, D, S$; свободных столбцов и строк: $A = I_n \setminus C$, $B = I_n \setminus R$. Числа повторов $r_W = 2k + 1 - |W| \ge 0$ для $W \in \{C, R, D, S\}$, сумма $T = r_C + r_R + r_D + r_S$. Тогда
$$|A| = 2k + r_C, \quad |B| = 2k + r_R, \quad |D| = 2k + 1 - r_D, \quad |S| = 2k + 1 - r_S.$$

Четыре основных факта:
- **Факт 1 ($T \le 4$):** при $k \ge 1$ имеем $|A|, |B| \ge 2k \ge 2$. На краю наименьшего прямоугольника вокруг $A \times B$ лежит $2|A| + 2|B| - 4$ клеток из $A \times B$; каждая диагональ встречает край не более чем в двух точках, откуда $|A| + |B| \le |D| + |S| + 2$ и $T \le 4$.
- **Факт 2 (модуль $M$):** для непустых $A_i, B_j$ ($i, j \in \mathbb{Z}/M\mathbb{Z}$) тот же подсчёт даёт $g_{i,j} := |S_{i+j}| + |D_{j-i}| + 2 - |A_i| - |B_j| \ge 0$ (а если $|A_i| = 1$ или $|B_j| = 1$, то даже $g_{i,j} \ge 1$). Если все $A_i, B_j$ непусты, то
  $$\sum_{i,j \in \mathbb{Z}/M\mathbb{Z}} g_{i,j} = 2M^2 + M(|S| + |D| - |A| - |B|) = 2M^2 + M(2 - T).$$
- **Факт 3 ($M = 2$, $k \ge 4$):** если $A_0, A_1 \ne \emptyset$, а в $B$ непуст лишь один класс, сложение факта 2 по $i \in \{0, 1\}$ даёт $|A| + 2|B| \le |S| + |D| + 4$, то есть $2k + T + r_R \le 6$, что невозможно при $k \ge 4$. Значит, все четыре класса $A_0, A_1, B_0, B_1$ непусты. Суммы факта 2 по $(0,0)+(1,1)$ и $(0,1)+(1,0)$ дают $4k + r_C + r_R \le 2(|S_c| + |D_c|) + 4 \le 4q_c + 4$, откуда числа ферзей каждого цвета $q_0, q_1 \in [k-1, k+2]$, и все восемь размеров $|A_p|, |B_q|, |D_r|, |S_r| \in [k-3, k+3]$.
- **Факт 4 (законы сумм):** тождества для сумм по ферзям с повторами: $\sum d = \sum y - \sum x$, $\sum s = \sum x + \sum y$, $2\sum x^2 + 2\sum y^2 = \sum d^2 + \sum s^2$.

## Шаг 2. Конечная количественная лемма 3.2 (с явными постоянными)

В этом шаге мы доказываем полностью конечный вариант леммы 3.2 Korsky для произвольных конечных множеств целых чисел $E, F, U, V \subset \mathbb{Z}$, удовлетворяющих условию покрытия:
$$\forall (x, y) \in E \times F \quad (x + y \in U \;\text{ или }\; y - x \in V). \tag{2.1}$$
Все леммы ниже не содержат $O(\cdot)$ и $o(\cdot)$ и проверены на всех полных узорах досок $n = 13$ и $n = 17$.

Для любого конечного множества $W \subset \mathbb{Z}$ и целого $r \ge 1$ обозначим
$$\Delta_r(W) := |(W + r) \triangle W| = 2|W \setminus (W + r)|,$$
а для целого $h \ge 1$:
$$\mathcal{A}_h(W) := \frac{1}{h} \sum_{r=1}^{h-1} \Delta_r(W), \qquad \mathcal{A}^+_h(W) := \frac{1}{h} \sum_{r=1}^{h} \Delta_r(W), \qquad \mathcal{D}_h(W) := \frac{1}{h^2} \sum_{r=1}^{h-1} 2(h - r)\Delta_r(W).$$
Заметим, что $\mathcal{A}_h, \mathcal{A}^+_h, \mathcal{D}_h$ являются линейными комбинациями величин $\Delta_r(W)$ с суммой весов соответственно $\frac{h-1}{h} < 1$, $1$ и $\frac{h-1}{h} < 1$, и инвариантны относительно отражения $W \mapsto -W$ и сдвигов $W \mapsto W + c$.

### Лемма 2.1 (Точный граничный баланс)
Пусть $E, F \subset \mathbb{Z}$ — конечные множества с $|E|, |F| \ge 2$, $a = \min E$, $b = \max E$, $c = \min F$, $t = \max F$, и пара $(U, V)$ покрывает $E \times F$ в смысле (2.1). Положим $g := |U| + |V| + 2 - |E| - |F|$. На границе $\partial R := \partial([a, b] \times [c, t]) \cap \mathbb{Z}^2$ (углы считаются по одному разу) для каждой точки $P = (x, y) \in \partial R$ определим
$$N(P) := 1_U(x + y) + 1_V(y - x) \in \{0, 1, 2\}, \qquad \Delta(P) := N(P) - 1_{E \times F}(P) \ge 0.$$
Пусть $\mathrm{hits}_U(s) := |\{P \in \partial R : x + y = s\}|$ и $\mathrm{hits}_V(d) := |\{P \in \partial R : y - x = d\}|$. Тогда $\mathrm{hits}_U(s), \mathrm{hits}_V(d) \in \{0, 1, 2\}$ и выполняется точное тождество
$$\sum_{P \in \partial R} \Delta(P) + \sum_{s \in U} \bigl(2 - \mathrm{hits}_U(s)\bigr) + \sum_{d \in V} \bigl(2 - \mathrm{hits}_V(d)\bigr) = 2g. \tag{2.2}$$
В частности, $g \ge 0$, $|U \setminus (a+c, b+t)| \le 2g$, $|V \setminus (c-b, t-a)| \le 2g$, и для каждой из четырёх сторон прямоугольника суммарная потеря не превосходит $2g$:
$$L_B := \sum_{x=a}^{b} \Delta(x, c) \le 2g, \quad L_T := \sum_{x=a}^{b} \Delta(x, t) \le 2g, \quad L_L := \sum_{y=c}^{t} \Delta(a, y) \le 2g, \quad L_R := \sum_{y=c}^{t} \Delta(b, y) \le 2g.$$

**Доказательство.** Каждая диагональ $x + y = s$ ($s \in \mathbb{Z}$) пересекает границу вещественного прямоугольника $[a, b] \times [c, t]$ в $0$ точках при $s \notin [a+c, b+t]$, в $1$ целой угловой точке при $s \in \{a+c, b+t\}$ и ровно в $2$ различных точках при $s \in (a+c, b+t)$, причём обе точки целочисленны (на вертикали $x \in \{a, b\}$ имеем $y = s - x \in \mathbb{Z}$, на горизонтали $y \in \{c, t\}$ имеем $x = s - y \in \mathbb{Z}$). Аналогично для $y - x = d$ на $[c-b, t-a]$. Поэтому
$$\sum_{P \in \partial R} N(P) = \sum_{s \in U} \mathrm{hits}_U(s) + \sum_{d \in V} \mathrm{hits}_V(d).$$
Поскольку $|\partial R \cap (E \times F)| = 2|E| + 2|F| - 4$, вычитание этой величины из $2|U| + 2|V|$ даёт (2.2). Из (2.1) следует $\Delta(P) \ge 0$ для всех $P \in \partial R$. При $s \notin (a+c, b+t)$ имеем $2 - \mathrm{hits}_U(s) \ge 1$, откуда $|U \setminus (a+c, b+t)| \le 2g$, и аналогично для $V$. $\blacksquare$

### Лемма 2.3 (Конечная лемма 3.2, часть 1: приближение диагоналей отрезками)

#### (а) Монотонность и дизъюнктность на одной стороне
В условиях леммы 2.1 пусть $h \ge 1$ таково, что $c + h \in F$. Тогда существуют неубывающие функции $\psi_B: [a+c, b+c] \cap \mathbb{Z} \to [0, 1]$ и $\psi_{B,V}: [c-b, c-a] \cap \mathbb{Z} \to [0, 1]$, для которых
$$\sum_{s=a+c}^{b+c} \bigl|1_U(s) - \psi_B(s)\bigr| \le \mathcal{A}_h(U) + \mathcal{D}_h(U) + \tfrac{1}{2}\mathcal{D}_h(E) + \Delta_h(V) + 3 L_B + (b - a + 1)\frac{L_B}{h} + 2h, \tag{2.5}$$
$$\sum_{d=c-b}^{c-a} \bigl|1_V(d) - \psi_{B,V}(d)\bigr| \le \mathcal{A}^+_h(V) + \mathcal{D}_h(U) + \tfrac{1}{2}\mathcal{D}_h(E) + \Delta_h(V) + 3 L_B + (b - a + 1)\frac{L_B}{h} + 2h. \tag{2.6}$$

**Доказательство.** Пусть $f(x) = 1_U(x+c)$, $g_{\mathrm{b}}(x) = 1_V(c-x)$, $e(x) = 1_E(x)$ и $\Delta(x) = \Delta(x, c)$. Для $u \in \mathbb{Z}$ положим
$$\bar f(u) := \frac{1}{h}\sum_{i=0}^{h-1} f(u+i), \quad \bar g(u) := \frac{1}{h}\sum_{j=0}^{h-1} g_{\mathrm{b}}(u-h+j), \quad \tilde g(u) := \frac{1}{h}\sum_{i=0}^{h-1} g_{\mathrm{b}}(u+i),$$
$$\bar e(u) := \frac{1}{h}\sum_{i=0}^{h-1} e(u+i), \quad \bar\Delta(u) := \frac{1}{h}\sum_{i=0}^{h-1} \Delta(u+i), \quad \phi(u) := \bar f(u) - \bar g(u).$$
Суммирование (2.4) по $x \in [p, q - 1]$ (для любых $a \le p \le q \le b + 1$) даёт телескопическое неравенство
$$\phi(q) - \phi(p) = \frac{1}{h}\sum_{x=p}^{q-1}\bigl(f(x+h) - f(x) + g_{\mathrm{b}}(x-h) - g_{\mathrm{b}}(x)\bigr) \ge -\frac{1}{h}\sum_{x=p}^{q-1}\Delta(x) \ge -\frac{L_B}{h}. \tag{2.7}$$
Определим $\tilde\psi(u) := \min_{q \in [u, b+1]} \phi(q)$ и $\psi_+(u) := \max(0, \tilde\psi(u)) \in [0, 1]$ на $[a, b+1]$. Функция $\psi_+$ не убывает, и в силу (2.7) имеем $\phi(u) - L_B/h \le \tilde\psi(u) \le \phi(u)$, откуда $|\phi_+(u) - \psi_+(u)| \le L_B/h$ для всех $u \in [a, b]$.

Определим $\psi_B(u + c) := 0$ при $u \in [a, a + h - 1]$, $\psi_B(u + c) := \psi_+(u)$ при $u \in [a + h, b - h + 1]$ и $\psi_B(u + c) := 1$ при $u \in [b - h + 2, b]$ (если $b - a + 1 < 2h$, положим $\psi_B \equiv 0$, тогда левая часть (2.5) не превосходит $b - a + 1 < 2h$, и (2.5) тривиально). Очевидно, $\psi_B$ не убывает и принимает значения в $[0, 1]$. На двух краевых участках суммарно не более $2h - 1 < 2h$ точек, вклад каждой не больше $1$. На внутреннем участке $I_{\mathrm{вн}} := [a + h, b - h + 1]$ воспользуемся тождеством $\bar f(u) - (\bar f(u) - \bar g(u))_+ = \min(\bar f(u), \bar g(u))$:
$$|f(u) - \psi_+(u)| \le |f(u) - \bar f(u)| + \min\bigl(\bar f(u), \tilde g(u)\bigr) + |\bar g(u) - \tilde g(u)| + \frac{L_B}{h}. \tag{2.8}$$

Оценим $\min(\bar f(u), \tilde g(u))$. Для $u \in I_{\mathrm{вн}}$ имеем $\bar f(u) + \tilde g(u) = \bar e(u) + \bar\Delta(u)$, где $\bar e(u) \in [0, 1]$ и $\bar\Delta(u) \ge 0$. Положим $A_0 := \min(\bar f(u), \bar e(u))$ и $B_0 := \bar e(u) - A_0$. Тогда $A_0, B_0 \ge 0$, $A_0 \le \bar f(u)$, $B_0 \le \tilde g(u)$, $A_0 + B_0 = \bar e(u) \le 1$ и $(\bar f(u) - A_0) + (\tilde g(u) - B_0) = \bar\Delta(u)$. Следовательно,
$$\min(\bar f(u), \tilde g(u)) \le \min(A_0, B_0) + \bar\Delta(u).$$
Покажем, что для любых $A_0, B_0 \ge 0$ с $A_0 + B_0 \le 1$ выполняется
$$\min(A_0, B_0) \le 2 A_0 B_0 + (A_0 + B_0)(1 - A_0 - B_0). \tag{2.9}$$
Без ограничения общности $A_0 \le B_0$, тогда $A_0 \le 1/2$ и $B_0 \in [A_0, 1 - A_0]$. Разность правой и левой частей (2.9) равна $B_0(1 - B_0) - A_0^2$. Вогнутая функция $t \mapsto t(1 - t)$ на отрезке $[A_0, 1 - A_0]$ достигает минимума на обоих концах, где равна $A_0(1 - A_0)$, откуда $B_0(1 - B_0) - A_0^2 \ge A_0(1 - 2A_0) \ge 0$. Подставляя $A_0 B_0 \le \bar f(u)\tilde g(u)$ и $A_0 + B_0 = \bar e(u)$, получаем
$$\min\bigl(\bar f(u), \tilde g(u)\bigr) \le 2 \bar f(u)\tilde g(u) + \bar e(u)\bigl(1 - \bar e(u)\bigr) + \bar\Delta(u). \tag{2.10}$$

Просуммируем все слагаемые (2.8) и (2.10) по $u \in I_{\mathrm{вн}}$ (при этом $u + i \in [a, b]$ для всех $0 \le i < h$):
1. $\sum_{u \in I_{\mathrm{вн}}} |f(u) - \bar f(u)| \le \frac{1}{h}\sum_{i=1}^{h-1} \sum_u |f(u) - f(u+i)| \le \mathcal{A}_h(U)$.
2. Так как $g_{\mathrm{b}}(y) \le 1 - f(y) + \Delta(y)$ для $y \in [a, b]$, имеем $f(x)g_{\mathrm{b}}(y) \le f(x)(1 - f(y)) + \Delta(y)$. Отсюда
   $$2\sum_{u \in I_{\mathrm{вн}}} \bar f(u)\tilde g(u) \le \frac{2}{h^2}\sum_{i=0}^{h-1}\sum_{j=0}^{h-1}\Bigl(\sum_{u \in I_{\mathrm{вн}}} f(u+i)(1 - f(u+j)) + \sum_{u \in I_{\mathrm{вн}}} \Delta(u+j)\Bigr) \le \mathcal{D}_h(U) + 2 L_B,$$
   поскольку при $i = j$ первое слагаемое равно $0$, а для каждого $r = |i - j| \in \{1, \dots, h-1\}$ имеется $2(h - r)$ пар $(i, j)$, для каждой из которых $\sum_u f(u+i)(1 - f(u+j)) \le |U \setminus (U \pm r)| = \frac{1}{2}\Delta_r(U)$.
3. Аналогично $\sum_{u \in I_{\mathrm{вн}}} \bar e(u)(1 - \bar e(u)) = \frac{1}{h^2}\sum_{i,j}\sum_{u \in I_{\mathrm{вн}}} e(u+i)(1 - e(u+j)) \le \frac{1}{2}\mathcal{D}_h(E)$.
4. $\sum_{u \in I_{\mathrm{вн}}} \bar\Delta(u) \le L_B$.
5. $\sum_{u \in I_{\mathrm{вн}}} |\bar g(u) - \tilde g(u)| \le \frac{1}{h}\sum_{i=0}^{h-1}\sum_{u \in I_{\mathrm{вн}}} |g_{\mathrm{b}}(u-h+i) - g_{\mathrm{b}}(u+i)| \le \Delta_h(V)$.
6. $\sum_{u \in I_{\mathrm{вн}}} L_B / h \le (b - a + 1) L_B / h$.

Сложение оценок 1–6 с краевым вкладом $< 2h$ даёт (2.5). Для (2.6) аналогично берём $\hat\psi(u) := \max_{p \in [a, u]} \phi(p)$ (тогда $\phi(u) \le \hat\psi(u) \le \phi(u) + L_B/h$), полагаем $\psi_-(u) := \max(0, -\hat\psi(u))$ (не возрастает по $u$, т.е. не убывает по $d = c - u$), и используем $|g_{\mathrm{b}}(u) - \psi_-(u)| \le |g_{\mathrm{b}}(u) - \bar g(u)| + \min(\bar f(u), \bar g(u)) + L_B/h$, где $\sum_{u \in I_{\mathrm{вн}}} |g_{\mathrm{b}}(u) - \bar g(u)| \le \frac{1}{h}\sum_{j=0}^{h-1}\Delta_{h-j}(V) = \mathcal{A}^+_h(V)$. Это даёт (2.6). $\blacksquare$

#### (б) Симметрии на остальные три стороны
Применяя пункт (а) после преобразований координат:
- **Верхний край ($y = t$, шаг $h_T$ с $t - h_T \in F$):** замена $(x, y) \mapsto (-x, -y)$ переводит $(E, F, U, V) \mapsto (-E, -F, -U, -V)$ и даёт невозрастающие функции $\psi_T(s)$ на $[a+t, b+t]$ (приближающую $1_U$) и $\psi_{T,V}(d)$ на $[t-b, t-a]$ (приближающую $1_V$) с теми же правыми частями (2.5)–(2.6) (с $h_T, L_T$).
- **Левый край ($x = a$, шаг $h_L$ с $a + h_L \in E$):** замена $(x, y) \mapsto (y, x)$ переводит $(E, F, U, V) \mapsto (F, E, U, -V)$ и даёт неубывающую $\psi_L(s)$ на $[a+c, a+t]$ (для $1_U$) и невозрастающую $\psi_{L,V}(d)$ на $[c-a, t-a]$ (для $1_V$) с правыми частями, где $E$ заменено на $F$, $b - a + 1$ на $t - c + 1$, $h, L_B$ на $h_L, L_L$.
- **Правый край ($x = b$, шаг $h_R$ с $b - h_R \in E$):** замена $(x, y) \mapsto (-y, -x)$ переводит $(E, F, U, V) \mapsto (-F, -E, -U, V)$ и даёт невозрастающую $\psi_R(s)$ на $[b+c, b+t]$ (для $1_U$) и неубывающую $\psi_{R,V}(d)$ на $[c-b, t-b]$ (для $1_V$) с аналогичными правыми частями (с $F, t-c+1, h_R, L_R$).

#### (в) Односторонняя геометрическая обрезка краёв
Пусть $F \subset [L_0, U_0] \cap \mathbb{Z}$ ($D_0 := U_0 - L_0$), $N_0 > 0$, $G \ge 1$, $\epsilon_{\mathrm{mon}} \in (0, 1)$, $\rho \in (0, 1/4)$. Положим
$$H_0 := \left\lceil \frac{4G}{\epsilon_{\mathrm{mon}}} \right\rceil, \qquad C := 1 + \left\lceil \frac{4}{\epsilon_{\mathrm{mon}}} \right\rceil, \qquad H_j := H_0 C^j, \qquad m := \left\lceil \frac{D_0}{\rho N_0} \right\rceil.$$
Если $H_0 C^m \le \rho N_0$ и $\frac{\rho N_0}{C - 1} < |F|$, то существует зависящее **только от $F$** усечение $F_{\mathrm{bot}} = F \cap [c', t]$ с $r_B := |F \setminus F_{\mathrm{bot}}| < \frac{\epsilon_{\mathrm{mon}} \rho}{4} N_0$ и шаг $h_B \in [H_0, \rho N_0]$ такие, что $c' + h_B \in F_{\mathrm{bot}}$ и для любого $g \le G$ выполнено
$$\frac{2(g + r_B)}{h_B} \le \epsilon_{\mathrm{mon}}. \tag{2.11}$$

**Доказательство.** Стартуем с $j = 0$, $F^{(0)} = F$, $c_0 = \min F$. Пока $F^{(j)} \cap [c_j + H_j, c_j + \rho N_0] = \emptyset$, удаляем $F^{(j)} \cap [c_j, c_j + H_j)$ (не более $H_j$ элементов), полагаем $F^{(j+1)} := F^{(j)} \setminus [c_j, c_j + H_j)$, $c_{j+1} := \min F^{(j+1)}$ и увеличиваем $j$ на $1$. На шаге $j \le m$ всего удалено не более $\sum_{i=0}^{j-1} H_i = H_0 \frac{C^j - 1}{C - 1} < \frac{H_j}{C - 1} \le \frac{H_m}{C - 1} \le \frac{\rho N_0}{C - 1} < |F|$, так что $F^{(j)}$ непусто, а минимум растёт строго более чем на $\rho N_0$ за шаг: $c_j > L_0 + j\rho N_0$. При $j = m$ это дало бы $c_m > L_0 + D_0 = U_0$, противоречие. Значит, процесс останавливается на некотором $j \le m - 1$, давая $h_B \in [H_j, \rho N_0]$ с $c_j + h_B \in F^{(j)}$ и $r_B < \frac{H_j}{C - 1} \le \frac{\epsilon_{\mathrm{mon}} \rho}{4} N_0$, откуда
$$\frac{2(g + r_B)}{h_B} < \frac{2G}{H_0} + \frac{2}{C - 1} \le \frac{\epsilon_{\mathrm{mon}}}{2} + \frac{\epsilon_{\mathrm{mon}}}{2} = \epsilon_{\mathrm{mon}}. \quad \blacksquare$$

Аналогично (независимо друг от друга) строятся: верхняя обрезка $F_{\mathrm{top}} = F \cap [c, t']$ (с $r_T, h_T$, зависит только от $F$), левая обрезка $E_{\mathrm{left}} = E \cap [a', b]$ ($r_L, h_L$, зависит только от $E$) и правая обрезка $E_{\mathrm{right}} = E \cap [a, b']$ ($r_R, h_R$, зависит только от $E$).

#### (г) Склейка, принцип «слоя-торта» и выравнивание длины отрезка
Пусть в условиях (в) для $E, F \subset [L_0, U_0] \cap \mathbb{Z}$ ($D_0 = U_0 - L_0$) и $U, V \subset [A_1, A_2] \cap \mathbb{Z}$ выполнено $|U|, |V| \le A_2 - A_1 + 1$, $r_L + r_R \le |E| - 2$, $r_B + r_T \le |F| - 2$ и $g \le G$. Применим (а)–(б) отдельно к четырём односторонне обрезанным прямоугольникам $E \times F_{\mathrm{bot}}$, $E \times F_{\mathrm{top}}$, $E_{\mathrm{left}} \times F$, $E_{\mathrm{right}} \times F$; обозначим их правые части в (2.5) через $\mathcal{E}_B^U, \mathcal{E}_T^U, \mathcal{E}_L^U, \mathcal{E}_R^U$, а в (2.6) через $\mathcal{E}_B^V, \mathcal{E}_T^V, \mathcal{E}_L^V, \mathcal{E}_R^V$. Положим $E' = E \cap [a', b']$, $F' = F \cap [c', t']$ и $g' := g + r_B + r_T + r_L + r_R$. Тогда существуют целочисленные отрезки $I'_U, I'_V \subset [A_1, A_2] \cap \mathbb{Z}$ точных размеров $|I'_U| = |U|$ и $|I'_V| = |V|$, для которых
$$|U \setminus I'_U| = |I'_U \setminus U| \le \epsilon_U := 2 g' + \max(\mathcal{E}_B^U, \mathcal{E}_L^U) + \max(\mathcal{E}_T^U, \mathcal{E}_R^U) \le 2 g' + \mathcal{E}_B^U + \mathcal{E}_L^U + \mathcal{E}_T^U + \mathcal{E}_R^U, \tag{2.12}$$
$$|V \setminus I'_V| = |I'_V \setminus V| \le \epsilon_V := 2 g' + \max(\mathcal{E}_B^V, \mathcal{E}_R^V) + \max(\mathcal{E}_T^V, \mathcal{E}_L^V) \le 2 g' + \mathcal{E}_B^V + \mathcal{E}_R^V + \mathcal{E}_T^V + \mathcal{E}_L^V. \tag{2.13}$$

**Доказательство.** Для $U$: поскольку $a \le a' \le b' \le b$ и $c \le c' \le t' \le t$, интервалы $[a+c', b+c']$ и $[a'+c, a'+t]$ содержат соответственно $[a'+c', b'+c']$ и $[a'+c', a'+t']$. Выбирая более длинный из двух последних, получаем неубывающую функцию $\psi_\uparrow: [a'+c', m_{\max}] \to [0, 1]$ ($m_{\max} := \max(b'+c', a'+t')$) с $\sum_{s=a'+c'}^{m_{\max}} |1_U(s) - \psi_\uparrow(s)| \le \max(\mathcal{E}_B^U, \mathcal{E}_L^U)$. Аналогично на $[m_{\min}, b'+t']$ ($m_{\min} := \min(b'+c', a'+t')$) получаем невозрастающую $\psi_\downarrow$ с ошибкой не больше $\max(\mathcal{E}_T^U, \mathcal{E}_R^U)$. Определим на $[a'+c', b'+t']$ функцию $\Psi_U(s) := \psi_\uparrow(s)$ при $s \le m_{\max}$ и $\Psi_U(s) := \psi_\downarrow(s)$ при $s > m_{\max}$. Для каждого $t \in [0, 1]$ множество $I_t := \{s \in [a'+c', b'+t'] : \Psi_U(s) \ge t\}$ является целочисленным отрезком (объединением пустого или примыкающего к $m_{\max}$ слева отрезка с пустым или примыкающим к $m_{\max} + 1$ справа). По тождеству «слоя-торта» $\int_0^1 |1_U(s) - 1_{I_t}(s)|\, dt = |1_U(s) - \Psi_U(s)|$ существует $t \in [0, 1]$, для которого
$$\sum_{s=a'+c'}^{b'+t'} |1_U(s) - 1_{I_t}(s)| \le \sum_{s=a'+c'}^{b'+t'} |1_U(s) - \Psi_U(s)| \le \max(\mathcal{E}_B^U, \mathcal{E}_L^U) + \max(\mathcal{E}_T^U, \mathcal{E}_R^U).$$
По лемме 2.1 для прямоугольника $E' \times F'$ (с запасом $g'$) имеем $|U \setminus (a'+c', b'+t')| \le 2g'$, откуда $|U \triangle I_t| \le \epsilon_U$. Наконец, выравниваем длину $I_t$ до $|U|$ внутри $[A_1, A_2]$: заменяя $I_t$ на $I_0 := I_t \cap [A_1, A_2]$ (что лишь уменьшает $|I_t \setminus U|$), положим $u_{\mathrm{out}} := |U \setminus I_0|$, $u_{\mathrm{in}} := |I_0 \setminus U|$ ($u_{\mathrm{out}} + u_{\mathrm{in}} \le \epsilon_U$). Если $|I_0| \ge |U|$, укорачиваем $I_0$ справа на $d = u_{\mathrm{in}} - u_{\mathrm{out}}$, получая $I'_U \subset I_0$ с $|I'_U| = |U|$ и $|U \setminus I'_U| \le u_{\mathrm{out}} + d = u_{\mathrm{in}} \le \epsilon_U$. Если $|I_0| < |U|$, расширяем $I_0$ внутри $[A_1, A_2]$ (сначала вправо до $A_2$, затем влево) до отрезка $I'_U \supset I_0$ длины $|U|$; тогда $|U \setminus I'_U| \le |U \setminus I_0| = u_{\mathrm{out}} \le \epsilon_U$. Так как $|I'_U| = |U|$, имеем $|I'_U \setminus U| = |U \setminus I'_U| \le \epsilon_U$. Для $V$ доказательство идентично на отрезке $[c'-b', t'-a']$ с парами (Bottom, Right) для возрастающей ветви и (Top, Left) для убывающей. $\blacksquare$

### Лемма 2.4 (Конечная лемма 3.2, часть 2: согласование центров через радиальные квантили)
Пусть непустые конечные множества $E \subset [L_E, U_E] \cap \mathbb{Z}$ ($a = |E|$, $D_E = U_E - L_E + 1$) и $F \subset [L_F, U_F] \cap \mathbb{Z}$ ($b = |F|$, $D_F = U_F - L_F + 1$) покрыты парой $(U, V)$ в смысле (2.1). Пусть $I'_U = [s_1, s_2] \cap \mathbb{Z}$ и $I'_V = [d_1, d_2] \cap \mathbb{Z}$ — непустые целочисленные отрезки с центрами $s_0 = (s_1 + s_2)/2$, $d_0 = (d_1 + d_2)/2$ и полуширинами $R_U = (s_2 - s_1)/2$, $R_V = (d_2 - d_1)/2$. Положим
$$R := \max(R_U, R_V), \quad \widehat{R} := R + 1, \quad x_0 := \frac{s_0 - d_0}{2}, \quad y_0 := \frac{s_0 + d_0}{2},$$
$$B := \bigl(|U \setminus I'_U| + |V \setminus I'_V|\bigr) \min(a, b), \quad z_* := \sqrt{2 B}, \quad \gamma := \max\Bigl(0, \; 2\widehat{R} - \frac{a + b}{2}\Bigr), \quad D := \max(D_E, D_F).$$
Если $4 z_* + 2\gamma < \min(a, b)$, то
$$\left|\sum_{x \in E} (x - x_0)\right| + \left|\sum_{y \in F} (y - y_0)\right| \le z_*\left(2D - \frac{a + b}{2} + 6 z_* + 4\gamma\right) + \bigl(D + 4(z_* + \gamma)\bigr)(z_* + \gamma). \tag{2.14}$$

**Доказательство.** Для любой пары $(x, y) \in E \times F$ с $||x - x_0| - |y - y_0|| > R$ имеем $|x + y - s_0| = |(x - x_0) + (y - y_0)| \ge ||x - x_0| - |y - y_0|| > R \ge R_U$ (то есть $x + y \notin I'_U$) и $|y - x - d_0| = |(y - y_0) - (x - x_0)| > R \ge R_V$ (то есть $y - x \notin I'_V$). По (2.1) либо $x + y \in U \setminus I'_U$, либо $y - x \in V \setminus I'_V$. Каждое фиксированное $s$ (или $d$) реализуется не более чем на $\min(a, b)$ парах из $E \times F$, поэтому число таких пар не превосходит $B$.

Перейдём к объединениям единичных интервалов (центрированным в $x_0, y_0$):
$$\widehat{E} := \bigcup_{x \in E} \bigl(x - x_0 - \tfrac{1}{2}, \; x - x_0 + \tfrac{1}{2}\bigr), \qquad \widehat{F} := \bigcup_{y \in F} \bigl(y - y_0 - \tfrac{1}{2}, \; y - y_0 + \tfrac{1}{2}\bigr).$$
Тогда $|\widehat{E}| = a$, $|\widehat{F}| = b$, $\int_{\widehat{E}} u\, du = \sum_{x \in E} (x - x_0)$, $\int_{\widehat{F}} v\, dv = \sum_{y \in F} (y - y_0)$, причём $\widehat{E}$ лежит в отрезке длины $D_E$ с центром $m_E - x_0$ ($m_E = (L_E + U_E)/2$), а $\widehat{F}$ — в отрезке длины $D_F$. Если $(u, v) \in \widehat{E} \times \widehat{F}$ соответствует $(x, y) \in E \times F$, то $||u| - |v|| \le ||x - x_0| - |y - y_0|| + 1$, поэтому множество $\{(u, v) \in \widehat{E} \times \widehat{F} : ||u| - |v|| > \widehat{R}\}$ имеет меру $\beta \le B$.

Для $r \ge 0$ положим $p_\pm(r) = 1_{\widehat{E}}(\pm r)$, $u'(r) = p_+(r) + p_-(r) \in \{0, 1, 2\}$, $u(r) = \int_0^r u'(s)\, ds$, и аналогично $q_\pm, v', v$ для $\widehat{F}$. Определим обобщённые обратные $r_E(t) := \inf\{r \ge 0 : u(r) \ge t\}$ ($t \in (0, a]$) и $r_F(s) := \inf\{r \ge 0 : v(r) \ge s\}$ ($s \in (0, b]$). Тогда $\beta = |\{(t, s) \in (0, a) \times (0, b) : |r_E(t) - r_F(s)| > \widehat{R}\}|$. Для $\phi_E(t) := r_E(t) - t/2$ и любых $0 < t_1 < t_2 \le a$ с $r_i = r_E(t_i)$ непрерывность $u$ даёт $t_2 - t_1 = \int_{r_1}^{r_2} u'(r)\, dr$, откуда
$$\phi_E(t_2) - \phi_E(t_1) = \frac{1}{2} \int_{r_1}^{r_2} \bigl(2 - u'(r)\bigr)\, dr \ge \frac{1}{2} \int_{r_1}^{r_2} \bigl|p_+(r) - p_-(r)\bigr|\, dr \ge 0, \tag{2.15}$$
так как $|p_+ - p_-| = 1_{u'=1} \le 2 - u'$. В частности, $\phi_E$ и аналогично $\phi_F$ не убывают.

Положим $c_0 := \min(a, b)/2$ и для $z \in (0, c_0)$ рассмотрим невозрастающие функции
$$\lambda_1(z) := \phi_E(a - z) - \phi_F(z) - \bigl(\widehat{R} - \tfrac{a}{2}\bigr), \qquad \lambda_2(z) := \phi_F(b - z) - \phi_E(z) - \bigl(\widehat{R} - \tfrac{b}{2}\bigr),$$
$M(z) := \max(\lambda_1(z), \lambda_2(z), 0)$. Пусть $z_0 := \inf\{z \in (0, c_0) : z/2 \ge M(z)\}$ (если множество пусто, $z_0 := c_0$). Для каждого $z \in (0, z_0)$ имеем $\lambda_1(z) > z/2$ или $\lambda_2(z) > z/2$. В первом случае для любых $(\xi, \eta) \in (0, z)^2$ с $\xi + \eta < z$ монотонность $\phi_E, \phi_F$ даёт
$$r_E(a - \xi) - r_F(\eta) - \widehat{R} = \phi_E(a - \xi) - \phi_F(\eta) - \bigl(\widehat{R} - \tfrac{a}{2}\bigr) - \frac{\xi + \eta}{2} \ge \lambda_1(z) - \frac{\xi + \eta}{2} > 0,$$
что даёт треугольник плохих пар площади $z^2 / 2$; во втором случае аналогично получаем $\beta \ge z^2 / 2$. Переходя к пределу $z \uparrow z_0$, находим $\beta \ge z_0^2 / 2$, откуда $z_0 \le \sqrt{2\beta} \le \sqrt{2B} = z_*$. По условию $4 z_* + 2\gamma < \min(a, b)$, поэтому $z_0 \le z_* < c_0 / 2$.

Возьмём произвольное $z \in (z_0, c_0)$ такое, что $4z + 2\gamma < \min(a, b)$. Тогда $\lambda_1(z), \lambda_2(z) \le z/2$, и их сумма даёт
$$\bigl(\phi_E(a - z) - \phi_E(z)\bigr) + \bigl(\phi_F(b - z) - \phi_F(z)\bigr) = \lambda_1(z) + \lambda_2(z) + \bigl(2\widehat{R} - \tfrac{a+b}{2}\bigr) \le z + \gamma. \tag{2.16}$$
Положим $r_1 := r_E(z)$, $r_2 := r_E(a - z)$ и $\delta_0 := |m_E - x_0|$. Если $r_1 > D_E/2 - \delta_0$, то для всех $r \in [r_1, r_2]$ не более одной из точек $\pm r$ попадает в отрезок $[m_E - x_0 - D_E/2, m_E - x_0 + D_E/2]$, откуда $u'(r) \le 1 \le 2 - u'(r)$ и $a - 2z = \int_{r_1}^{r_2} u' \le \int_{r_1}^{r_2} (2 - u') = 2(\phi_E(a-z) - \phi_E(z)) \le 2(z + \gamma)$, что противоречит $4z + 2\gamma < a$. Следовательно, $r_1 \le D_E/2 - \delta_0$. На интервале $[D_E/2 - \delta_0, r_2]$ (если он непуст) снова $2 - u'(r) \ge 1$, поэтому
$$r_2 - \bigl(\tfrac{D_E}{2} - \delta_0\bigr) \le \int_{r_1}^{r_2} (2 - u'(r))\, dr \le 2(z + \gamma) \implies r_2 \le \frac{D_E}{2} - \delta_0 + 2(z + \gamma) \le \frac{D}{2} + 2(z + \gamma).$$
Поскольку $a - 2z = \int_{r_1}^{r_2} u' \le 2(r_2 - r_1)$, имеем $r_1 \le r_2 - a/2 + z \le (D_E - a)/2 - \delta_0 + 3z + 2\gamma$. В то же время $M_E := \sup_{u \in \widehat{E}} |u| \le D_E/2 + \delta_0$, так что при сложении $\delta_0$ сокращается:
$$r_1 + M_E \le D_E - \frac{a}{2} + 3z + 2\gamma \le D - \frac{a}{2} + 3z + 2\gamma.$$
Разбивая $\int_{\widehat{E}} u\, du = \int_0^\infty r(p_+(r) - p_-(r))\, dr$ на $[0, r_1]$, $[r_1, r_2]$ и $[r_2, \infty)$ (внешние участки имеют меру ровно $z$ каждый) и складывая с аналогичной оценкой для $\widehat{F}$ (с учётом (2.15) и (2.16)):
$$\left|\int_{\widehat{E}} u\, du\right| + \left|\int_{\widehat{F}} v\, dv\right| \le z\bigl(2D - \tfrac{a+b}{2} + 6z + 4\gamma\bigr) + \bigl(\tfrac{D}{2} + 2(z + \gamma)\bigr) \cdot 2(z + \gamma).$$
Устремляя $z \downarrow z_0$ и пользуясь $z_0 \le z_*$, получаем (2.14). $\blacksquare$


## Шаг 3. Сборка полного доказательства и явный порог $N_1$

В этом шаге мы собираем полностью самодостаточное, элементарное доказательство того, что при $n = 4k + 1 \ge N_1 := 10^{4 \cdot 10^{19}}$ нарушителей не существует. Ни одна внешняя недоказанная лемма не используется; все числовые неравенства пересчитывает `src/porog/porog_konstanty.py`.

### Уточнение леммы 2.3(а)
В доказательстве леммы 2.3(а) применим к $x = \bar f(u)$, $y = \bar g(u)$, $\tilde x = \tilde f(u) := \frac{1}{h}\sum_{j=0}^{h-1} f(u - h + j)$ элементарное неравенство $\min(x, y) \le \min(\tilde x, y) + (x - \tilde x)_+$ (если $x \le \tilde x$, правая часть равна $\min(\tilde x, y)$; если $x > \tilde x$, то $\min(x, y) \le \min(\tilde x, y) + (x - \tilde x)$). Поскольку $\tilde f(u) + \bar g(u) = \bar e(u - h) + \bar\Delta(u - h)$ и $\sum_{u \in I_{\mathrm{вн}}} (\bar f(u) - \tilde f(u))_+ \le |U \setminus (U + h)| = \frac{1}{2}\Delta_h(U)$, оценка (2.5) усиливается до
$$\sum_{s=a+c}^{b+c} \bigl|1_U(s) - \psi_B(s)\bigr| \le \mathcal{A}_h(U) + \mathcal{D}_h(U) + \tfrac{1}{2}\mathcal{D}_h(E) + \tfrac{1}{2}\Delta_h(U) + 3 L_B + (b - a + 1)\frac{L_B}{h} + 2h. \tag{2.5'}$$
Аналогично, используя $\min(\bar f(u), \bar g(u)) \le \min(\bar f(u), \tilde g(u)) + (\bar g(u) - \tilde g(u))_+$ и $f(x)g_{\mathrm{b}}(y) \le (1 - g_{\mathrm{b}}(x))g_{\mathrm{b}}(y) + \Delta(x)$, получаем усиление (2.6):
$$\sum_{d=c-b}^{c-a} \bigl|1_V(d) - \psi_{B,V}(d)\bigr| \le \mathcal{A}^+_h(V) + \mathcal{D}_h(V) + \tfrac{1}{2}\mathcal{D}_h(E) + \tfrac{1}{2}\Delta_h(V) + 3 L_B + (b - a + 1)\frac{L_B}{h} + 2h. \tag{2.6'}$$

---

### Лемма 3.1 (Элементарная оценка $\operatorname{lcm}(1, \dots, m)$)
Для всякого целого $m \ge 1$ выполняется
$$\operatorname{lcm}(1, 2, \dots, m) \le 4^{m + \sqrt{m}\log_2 m}. \tag{3.1}$$
В частности, при $m \ge 10^{10}$ имеем $2\operatorname{lcm}(1, 2, \dots, m) \le 2 \cdot 4^{1{,}0001\, m}$.

**Доказательство.** Сначала индукцией по $x \ge 1$ покажем $\theta(x) := \prod_{p \le x} p \le 4^x$ (произведение по простым $p \le x$). База $x = 1, 2, 3$: $1 \le 4$, $2 \le 16$, $6 \le 64$. Переход: для чётного $x = 2r \ge 4$ число $2r$ составное, так что $\theta(2r) = \theta(2r - 1) \le 4^{2r - 1} < 4^{2r}$. Для нечётного $x = 2r + 1$ ($r \ge 2$) всякое простое $p \in (r + 1, 2r + 1]$ делит $\binom{2r+1}{r} = \frac{(2r+1)!}{r!(r+1)!}$, а так как $\binom{2r+1}{r} = \binom{2r+1}{r+1}$ входят в сумму $\sum_{j=0}^{2r+1}\binom{2r+1}{j} = 2^{2r+1}$, то $\binom{2r+1}{r} \le 2^{2r} = 4^r$. По предположению индукции
$$\theta(2r + 1) = \theta(r + 1) \prod_{r+1 < p \le 2r+1} p \le 4^{r+1} \cdot 4^r = 4^{2r+1}.$$
Далее, каждое простое $p \le m$ входит в $\operatorname{lcm}(1, \dots, m)$ в степени $\lfloor \log_p m \rfloor = |\{j \ge 1 : p \le m^{1/j}\}|$, откуда
$$\operatorname{lcm}(1, \dots, m) = \prod_{j=1}^{\lfloor \log_2 m \rfloor} \theta\bigl(\lfloor m^{1/j} \rfloor\bigr) \le \prod_{j=1}^{\lfloor \log_2 m \rfloor} 4^{m^{1/j}} \le 4^{m + (\log_2 m - 1)\sqrt{m}} \le 4^{m + \sqrt{m}\log_2 m}.$$
При $m \ge 10^{10}$ имеем $\sqrt{m}\log_2 m / m = \log_2(m)/\sqrt{m} \le 34 / 10^5 < 10^{-3}$ (и при $m = 5 \cdot 10^{19}$ меньше $10^{-8} < 10^{-4}$). $\blacksquare$

---

### Лемма 3.2 (Количественная равномерность классов вычетов по модулю $m$)
Пусть на доске $n = 4k + 1 \ge 10^{10}$ задан нарушитель ($q = 2k + 1$, $T \le 4$). Для любого целого $m \in [2, 0{,}002 n]$ и всех $i, j, k', l' \in \mathbb{Z}/m\mathbb{Z}$ положим
$$\tilde a_i := \frac{2m}{n}|A_i|, \quad \tilde b_j := \frac{2m}{n}|B_j|, \quad \tilde s_{k'} := \frac{2m}{n}|S_{k'}|, \quad \tilde d_{l'} := \frac{2m}{n}|D_{l'}|, \quad w_i := \frac{m}{n}|A_i| = \frac{\tilde a_i}{2}.$$
Тогда:
1. Доли пустых классов вычетов $h_A := \frac{1}{m}|\{i : A_i = \emptyset\}|$ и $h_B := \frac{1}{m}|\{j : B_j = \emptyset\}|$ удовлетворяют
   $$h_A, \, h_B \le \frac{4{,}31(m + 1)}{n}. \tag{3.2}$$
2. Для всех $i \in \mathbb{Z}/m\mathbb{Z}$ выполнено $w_i \le \frac{1}{2} + \frac{4{,}20 m + 3{,}7}{n}$, а для любого $u \in \mathbb{Z}$ с $m \nmid u$:
   $$\left|\frac{1}{n}\sum_{x \in A} e\Bigl(-\frac{xu}{m}\Bigr)\right| \le \frac{4{,}25 m + 5}{n}, \qquad \left|\frac{1}{n}\sum_{y \in B} e\Bigl(-\frac{yu}{m}\Bigr)\right| \le \frac{4{,}25 m + 5}{n}. \tag{3.3}$$
3. Если $m \in [2, 0{,}002 n]$ чётно, то средние отклонения по $\mathbb{Z}/m\mathbb{Z}$ удовлетворяют
   $$\mathbb{E}\bigl[|\tilde a_I - 1|\bigr], \, \mathbb{E}\bigl[|\tilde b_J - 1|\bigr] \le \frac{17m + 16}{n}, \qquad \mathbb{E}\bigl[|\tilde s_K - 1|\bigr], \, \mathbb{E}\bigl[|\tilde d_L - 1|\bigr] \le \frac{60m + 67}{n}, \tag{3.4}$$
   а для избытка $g_{i, j} := |S_{i+j}| + |D_{j-i}| + 2 - |A_i| - |B_j|$ выполнено $\mathbb{E}\bigl[(g_{I, J})_+\bigr] \le 3 + 4{,}40\bigl(1 + \frac{1}{m}\bigr)$ (в частности, $< 7{,}5$ при $m \ge 100$).

**Доказательство.** (Адаптация леммы G.1 из Babichev–Babicheva с охватом обоих чётностей $m$ и точными константами для $T \le 4$.)
Обозначим $\kappa := \frac{2m}{n} \le 0{,}004$, $M_q := \frac{2q}{n} = 1 + \frac{1}{n}$, $q^S_{k'} := \frac{2m}{n}\#\{\text{ферзей с } s \equiv k' \pmod m\}$ и аналогично $q^D_{l'}, q^C_i$. Тогда $\mathbb{E}[q^S] = \mathbb{E}[q^D] = \mathbb{E}[q^C] = M_q$, $\tilde s_{k'} \le q^S_{k'}$, $\tilde d_{l'} \le q^D_{l'}$, а средние $\bar a = \frac{2|A|}{n}, \bar b = \frac{2|B|}{n} \in [1 - \frac{1}{n}, 1 + \frac{7}{n}]$, $\bar s, \bar d \in [1 - \frac{7}{n}, 1 + \frac{1}{n}]$.

Пусть $P := \{i : A_i \ne \emptyset\}$, $Q := \{j : B_j \ne \emptyset\}$, $l = |P|/m = 1 - h_A$, $r = |Q|/m = 1 - h_B$. Положим $\alpha_s := \frac{1}{m}|P \triangle (s - Q)|$ и $\beta_d := \frac{1}{m}|P \triangle (Q - d)|$. Число пар $(i, j) \in P \times Q$ с $i + j \equiv s$ равно $\frac{m}{2}(l + r - \alpha_s)$, а с $j - i \equiv d$ — $\frac{m}{2}(l + r - \beta_d)$. Суммируя неравенство факта 2 ($\tilde a_i + \tilde b_j \le \tilde s_{i+j} + \tilde d_{j-i} + 2\kappa \le q^S_{i+j} + q^D_{j-i} + 2\kappa$) по $(i, j) \in P \times Q$, деля на $m^2$ и умножая на $2$, получаем
$$\frac{2}{n}\sum_{\text{ферзь } q_0} \bigl(\alpha_{s(q_0)} + \beta_{d(q_0)}\bigr) \le 2r(M_q - \bar a) + 2l(M_q - \bar b) + 4\kappa l r \le \frac{8}{n} + \frac{8m}{n} =: \varepsilon_1 \le 0{,}016001.$$
Для каждого ферзя на $(x, y)$ с $x \equiv i, y \equiv j, s \equiv i+j, d \equiv j-i \pmod m$ отражение $t \mapsto 2i - t$ переводит $Q - d = Q - j + i$ в $i + j - Q = s - Q$, поэтому
$$\delta(i) := \frac{1}{m}\bigl|P \triangle (2i - P)\bigr| \le \alpha_s + \beta_d.$$
Положим $r_0(u) := 1_{u \notin P}$, $h := h_A = \mathbb{E}[r_0]$, $D(k') := \mathbb{E}_u|r_0(u) - r_0(u - 2k')|$, а также $v_i := \min\bigl(\frac{2m}{n}|C_i|, 2\bigr) \in [0, 2]$. Поскольку $v_i \le q^C_i$, имеем $\mathbb{E}[v_i \delta(i)] \le \varepsilon_1$. Так как $|C_i| \le \lceil n/m \rceil < \frac{n}{m} + 1$, то $\frac{2m}{n}|C_i| - v_i \le \kappa$, откуда $\bar v := \mathbb{E}[v] \ge \frac{2|C|}{n} - \kappa \ge 1 - \frac{7}{n} - \kappa > 0{,}995$ и $\bar v \le 1 + \frac{1}{n} < 1{,}00001$.

Положим $f := v - \bar v$, $A(k') := \mathbb{E}_u[f(u) f(u - k')]$, $B(k') := \mathbb{E}_u[f(u) f(k' - u)]$. Имеем $\mathbb{E}[f] = \mathbb{E}[A] = \mathbb{E}[B] = 0$, $\mathbb{E}[f^2] = \mathbb{E}[v^2] - \bar v^2 \le 2\bar v - \bar v^2 \le 1$ и $\mathbb{E}[A^2] = \mathbb{E}[B^2]$ (перестановкой $x - y = x' - y' \iff x + y' = x' + y$). Разберём две чётности $m$:
- **Если $m$ чётно:** пусть $\chi(i) = (-1)^i$. По факту 3 имеем $||C_{\text{чёт}}| - |C_{\text{неч}}|| \le 7$, откуда $|\mathbb{E}[\chi f]| = |\mathbb{E}[\chi v]| \le \frac{14}{n} + \kappa \le 0{,}004001$. Для независимых равномерных $x, y \in \mathbb{Z}/m\mathbb{Z}$ пара $(x - y, x + y)$ равномерна на парах одинаковой чётности, поэтому $\mathbb{E}[A(x-y)B(x+y)] = \mathbb{E}[\chi A]\mathbb{E}[\chi B] = (\mathbb{E}[\chi f])^4$. Раскрывая $0 \le \mathbb{E}[(f(x)f(y) - A(x-y) - B(x+y))^2]$, получаем $2\mathbb{E}[A^2] \le (\mathbb{E}[f^2])^2 + 2(\mathbb{E}[\chi f])^4 < 1{,}000001$, то есть $\sqrt{\mathbb{E}[A^2]} < 0{,}7072$. Доли пустых классов $h_0, h_1$ в чётных и нечётных вычетах удовлетворяют $(1 - h_p)\frac{m}{2}(\frac{n}{m} + 1) \ge k - 3 = \frac{n - 13}{4}$, откуда $h + |\mathbb{E}[\chi r_0]| = \max(h_0, h_1) \le \frac{1}{2} + \frac{m + 13}{2n}$ и
  $$\mathbb{E}[D] = h_0(1 - h_0) + h_1(1 - h_1) = 2h - 2\bigl(h^2 + (\mathbb{E}[\chi r_0])^2\bigr) \ge h\Bigl(1 - \frac{m + 13}{n}\Bigr) \ge 0{,}9979 h.$$
- **Если $m$ нечётно:** отображение $(x, y) \mapsto (x - y, x + y)$ биективно на $(\mathbb{Z}/m\mathbb{Z})^2$, поэтому $\mathbb{E}[A(x-y)B(x+y)] = \mathbb{E}[A]\mathbb{E}[B] = 0$ и $2\mathbb{E}[A^2] \le 1$, $\sqrt{\mathbb{E}[A^2]} < 0{,}7072$. Из $(1 - h)m(\frac{n}{m} + 1) \ge |A| \ge \frac{n - 1}{2}$ следует $h \le \frac{1}{2} + \frac{m + 1}{2n}$, и поскольку $2k'$ пробегает всю группу $\mathbb{Z}/m\mathbb{Z}$, имеем $\mathbb{E}[D] = 2h(1 - h) \ge h(1 - \frac{m + 1}{n}) \ge 0{,}9979 h$.

В обоих случаях $0 \le D \le 2h$, откуда $|D - h| \le h$ и по Коши–Буняковскому $\mathbb{E}[AD] = \mathbb{E}[A(D - h)] \ge -0{,}7072 h$. Из неравенства треугольника $D(i - j) \le \delta(i) + \delta(j)$ после умножения на $v_i v_j$ и усреднения следует
$$(0{,}995^2 \cdot 0{,}9979 - 0{,}7072) h \le \bar v^2 \mathbb{E}[D] + \mathbb{E}[AD] = \mathbb{E}[v_i v_j D(i - j)] \le 2\bar v \mathbb{E}[v\delta] \le 2{,}0001 \varepsilon_1.$$
Так как $0{,}995^2 \cdot 0{,}9979 - 0{,}7072 > 0{,}28$, получаем $h \le \frac{2{,}0001}{0{,}28} \varepsilon_1 < 0{,}115$. Теперь бутстрап:
$$\mathbb{E}[v_i \delta(i)] = 2h\bar v - 2\mathbb{E}_{i,u}[v_i r_0(u) r_0(2i - u)] \ge 2h\bar v - 4\mathbb{E}_{i,u}[r_0(u) r_0(2i - u)].$$
При чётном $m$ имеем $\mathbb{E}_{i,u}[r_0(u) r_0(2i - u)] = \frac{1}{2}(h_0^2 + h_1^2) \le 2h^2$, а при нечётном $m$ — ровно $h^2 \le 2h^2$. В обоих случаях $h(2\bar v - 8h) \le \varepsilon_1$. При $h < 0{,}115$ имеем $2\bar v - 8h > 1{,}99 - 0{,}92 = 1{,}07 > 1$, откуда $h \le \varepsilon_1 \le 0{,}0161$. Подставляя $h \le 0{,}0161$ ещё раз, получаем $2\bar v - 8h > 1{,}99 - 0{,}129 = 1{,}861 > 1{,}86$, следовательно $h \le \frac{\varepsilon_1}{1{,}86} \le \frac{4{,}31(m + 1)}{n}$. Замена $A \leftrightarrow B$ даёт (3.2) для $h_B$.

Для доказательства (3.3): для любого $i \in P$ суммирование $\tilde a_i + \tilde b_j \le \tilde s_{i+j} + \tilde d_{j-i} + 2\kappa$ по $j \in Q$ и деление на $m$ даёт $r \tilde a_i + \bar b \le \bar s + \bar d + 2\kappa$. Поскольку $\bar s + \bar d - \bar b = 1 + \frac{3 - 2r_S - 2r_D - 2r_R}{n} \le 1 + \frac{3}{n}$ и $r \ge 1 - \frac{4{,}31(m + 1)}{n} \ge 0{,}9913$, для всех $i \in \mathbb{Z}/m\mathbb{Z}$ имеем
$$\tilde a_i \le 1 + \frac{(8{,}31 m + 7{,}31)/n}{0{,}9913} \le 1 + \frac{8{,}39 m + 7{,}4}{n} \implies w_i \le U := \frac{1}{2} + \frac{4{,}20 m + 3{,}7}{n}.$$
При $m \nmid u$ сумма $\sum_{i=0}^{m-1} U e(-iu/m) = 0$, откуда
$$\left|\frac{1}{n}\sum_{x \in A} e\Bigl(-\frac{xu}{m}\Bigr)\right| = \left|\frac{1}{m}\sum_{i=0}^{m-1} (U - w_i) e\Bigl(-\frac{iu}{m}\Bigr)\right| \le \frac{1}{m}\sum_{i=0}^{m-1}(U - w_i) = U - \frac{|A|}{n} \le \frac{4{,}25 m + 5}{n},$$
и аналогично для $B$.

Для доказательства (3.4): из доказанной оценки $\tilde a_i \le 1 + \frac{8{,}39 m + 7{,}4}{n}$ для всех $i$ и $\bar a \ge 1 - \frac{1}{n}$ следует
$$\mathbb{E}\bigl[|\tilde a_I - 1|\bigr] = 2\mathbb{E}\bigl[(\tilde a_I - 1)_+\bigr] - (\bar a - 1) \le \frac{16{,}78 m + 15{,}8}{n} \le \frac{17 m + 16}{n},$$
и аналогично для $\tilde b_J$. Положим $Z(I, J) := \tilde s_{I+J} + \tilde d_{J-I} - \tilde a_I - \tilde b_J + 2\kappa$. Для $(I, J) \in P \times Q$ по факту 2 имеем $Z(I, J) \ge 0$; для $(I, J) \notin P \times Q$ хотя бы одна из величин $\tilde a_I, \tilde b_J$ равна $0$, а другая не превосходит $1 + \frac{8{,}39 m + 7{,}4}{n} < 1{,}02$, откуда $Z(I, J)_- \le 1{,}02 \cdot \mathbf{1}_{(I, J) \notin P \times Q}$ и
$$\mathbb{E}[Z_-] \le 1{,}02(h_A + h_B) \le \frac{8{,}80(m + 1)}{n}.$$
Поскольку $\mathbb{E}[Z] = \bar s + \bar d - \bar a - \bar b + 2\kappa = \frac{4m + 4 - 2T}{n} \le \frac{4m + 4}{n}$, получаем $\mathbb{E}[|Z|] = \mathbb{E}[Z] + 2\mathbb{E}[Z_-] \le \frac{22 m + 22}{n}$. По неравенству треугольника $\mathbb{E}[|\tilde s_{I+J} + \tilde d_{J-I} - 2|] \le \frac{22 m + 22}{n} + \frac{34 m + 32}{n} + \frac{4m}{n} = \frac{60 m + 54}{n}$. Для чётного $m$ при фиксированной общей чётности $C = (I + J) \bmod 2$ величины $K = I + J$ и $L = J - I$ условно независимы и равномерны на классе чётности $C$, причём по факту 3 имеем $|\mathbb{E}[\tilde d_L \mid C] - 1| = \left|\frac{4|D_C|}{n} - 1\right| \le \frac{13}{n}$. По неравенству Йенсена
$$\mathbb{E}\bigl[|\tilde s_K - 1|\bigr] \le \mathbb{E}\bigl[|\tilde s_K + \mathbb{E}[\tilde d_L \mid C] - 2|\bigr] + \frac{13}{n} \le \mathbb{E}\bigl[|\tilde s_K + \tilde d_L - 2|\bigr] + \frac{13}{n} \le \frac{60 m + 67}{n},$$
и аналогично для $\tilde d_L$. Наконец, так как $g_{i, j} = \frac{n}{2m}(Z(i, j) - 2\kappa) + 2$, имеем $\mathbb{E}[g_{I, J}] = 2 + \frac{2 - T}{m} \le 3$, на $P \times Q$ выполнено $g_{i, j} \ge 0$, а вне $P \times Q$ выполнено $(g_{i, j})_- \le 1{,}02\frac{n}{2m}$, откуда $\mathbb{E}[(g_{I, J})_+] = \mathbb{E}[g_{I, J}] + \mathbb{E}[(g_{I, J})_-] \le 3 + 1{,}02\frac{n}{2m}(h_A + h_B) \le 3 + 4{,}40\bigl(1 + \frac{1}{m}\bigr)$. $\blacksquare$

---

### Лемма 3.3 (Явная гладкость сдвигов осей и диагоналей)
Зафиксируем $k_{\mathrm{fact}} := 5 \cdot 10^{19}$, $m_0 := \operatorname{lcm}(1, 2, \dots, k_{\mathrm{fact}})$, $M := 2 m_0$ и $\rho := 5 \cdot 10^{-16}$. Пусть $n = 4k + 1 \ge N_1 := 10^{4 \cdot 10^{19}}$. Тогда:
1. Для любого целого $h$ с $m_0 \mid h$ и $1 \le h \le \frac{\rho n}{2}$:
   $$\frac{\Delta_h(A)}{n} \le \delta_A, \qquad \frac{\Delta_h(B)}{n} \le \delta_A, \qquad \text{где } \delta_A := 4{,}43 \cdot 10^{-6}. \tag{3.5}$$
2. Для любого целого $H$ с $M \mid H$ и $1 \le H \le \rho n$:
   $$\Delta_H(S) \le 2\delta_A n + 8, \qquad \Delta_H(D) \le 2\delta_A n + 8. \tag{3.6}$$

**Доказательство.**
*Часть 1.* Работаем на циклической группе $\mathbb{Z}/N\mathbb{Z}$ с $N := 3n$ (со скалярным произведением $\langle f, g \rangle = N^{-1}\sum_{x} f(x)\overline{g(x)}$ и преобразованием Фурье $\hat f(\theta) = N^{-1}\sum_x f(x) e(-x\theta)$, $\theta \in \{0, 1/N, \dots, (N-1)/N\}$). Поскольку $A, B \subset [-2k, 2k]$, $S, D \subset [-4k, 4k]$ и $h \le \rho n / 2 < 0{,}01 n$, для всех $x \in [-2k-h, 2k+h]$, $y \in [-2k, 2k]$, $s \in [-4k, 4k]$ имеем $|(x+y) - s| \le 8k + h < 2{,}01 n < 3n = N$, поэтому наложения по модулю $N$ не происходит.

Положим $\epsilon_{\mathrm{opt}} := 1{,}474 \cdot 10^{-6}$, $m_Y := \lfloor \epsilon_{\mathrm{opt}} n / 2 \rfloor$, и пусть $Y := Y_B \cup Y_T \subset B$ — объединение $m_Y$ наименьших и $m_Y$ наибольших элементов $B$ (так что $|Y| = 2 m_Y$). Определим $w := 1_A$, $J := [\min A, \max A] \cap \mathbb{Z}$ и
$$F(x) := \frac{1}{|Y|} \sum_{y \in Y} \bigl(1_S(x + y) + 1_D(y - x)\bigr).$$
Для $j$-го снизу элемента $y_j \in Y_B$ ($0 \le j < m_Y$) прямоугольник $A \times (B \cap [y_j, \max B])$ имеет запас $(4 - T) + j \le 4 + j$, поэтому по лемме 2.1 $\sum_{x \in J} (1_S(x + y_j) + 1_D(y_j - x) - 1_A(x)) \le 2(4 + j) = 8 + 2j$; аналогично для $j$-го сверху элемента $t_j \in Y_T$ на верхнем крае. Усредняя по $Y$, получаем
$$\sum_{x \in J} \bigl(F(x) - w(x)\bigr) \le \frac{1}{2 m_Y} \cdot 2 \sum_{j=0}^{m_Y - 1} (8 + 2j) = m_Y + 7 = \frac{|Y|}{2} + 7.$$
Пусть $L_h f(x) = 2f(x) - f(x + h) - f(x - h)$. Тогда $\frac{\Delta_h(A)}{n} = 3\langle w, L_h w \rangle = 3\langle w, L_h F \rangle + 3\langle L_h w, w - F \rangle$. Оценим второй член: на $J$ имеем $w(x) - F(x) \le 0$; при $w(x) = 1$ выполнено $L_h w(x) \ge 0$ (вклад $\le 0$), при $w(x) = 0$ выполнено $L_h w(x) \ge -2$ (вклад $\le 2(F(x) - w(x))$). Вне $J$ имеем $w(x) = 0$, $F(x) \le 2$ и $\sum_{x \notin J}(w(x+h) + w(x-h)) \le 2h$, что даёт вклад $\le 4h$. Итого
$$3\langle L_h w, w - F \rangle = \frac{1}{n}\sum_{x} L_h w(x)(w(x) - F(x)) \le \frac{|Y| + 14 + 4h}{n} \le \epsilon_{\mathrm{opt}} + 2\rho + \frac{14}{n}.$$

Оценим первый член. По равенству Парсеваля
$$3\bigl|\langle w, L_h F \rangle\bigr| = \left|\sum_{\theta} \overline{W(\theta)} \hat F(\theta) |1 - e(h\theta)|^2\right| \le \Bigl(\max_\theta |W(\theta)| |1 - e(h\theta)|^2\Bigr) \sum_\theta |\hat F(\theta)|,$$
где $W(\theta) := 3\hat w(\theta) = \frac{1}{n}\sum_{x \in A} e(-x\theta)$. Прямой подсчёт даёт $|\hat F(\theta)| \le \frac{N}{|Y|}|\widehat{1_Y}(\theta)|(|\widehat{1_S}(\theta)| + |\widehat{1_D}(-\theta)|)$, откуда по Коши–Буняковскому и Парсевалю
$$\sum_\theta |\hat F(\theta)| \le \frac{N}{|Y|}\sqrt{\frac{|Y|}{N}}\left(\sqrt{\frac{|S|}{N}} + \sqrt{\frac{|D|}{N}}\right) \le \sqrt{\frac{2(n + 1)}{|Y|}} \le \sqrt{\frac{2}{\epsilon_{\mathrm{opt}}}}\left(1 + \frac{2}{\epsilon_{\mathrm{opt}} n}\right).$$

Положим $Q := \left\lfloor n \sqrt{\frac{3\pi}{34 k_{\mathrm{fact}}}} \right\rfloor \approx 7{,}446 \cdot 10^{-11} n$ (в частности $Q \le 0{,}002 n$). Для любого $\theta \in [0, 1)$ по теореме Дирихле существует несократимая дробь $u/v$ с $1 \le v \le Q$ и $|\theta - u/v| \le \frac{1}{vQ}$.
- **Случай 1 ($1 \le v \le k_{\mathrm{fact}}$):** тогда $v \mid m_0 \mid h$, поэтому $e(hu/v) = 1$, $|1 - e(h\theta)| \le \frac{2\pi h}{Q}$, а $|W(\theta)| \le \frac{|A|}{n} \le \frac{1}{2} + \frac{4}{n}$. Отсюда
  $$|W(\theta)| |1 - e(h\theta)|^2 \le 2\pi^2\Bigl(1 + \frac{8}{n}\Bigr)\Bigl(\frac{h}{Q}\Bigr)^2 \le 2\pi^2 \cdot 1{,}0001 \cdot \Bigl(\frac{0{,}5\rho}{0{,}999 \cdot 7{,}446 \cdot 10^{-11}}\Bigr)^2 < 2{,}24 \cdot 10^{-10}.$$
- **Случай 2 ($k_{\mathrm{fact}} < v \le Q$):** дробь $u/v$ нецелая. Так как $A \subset [-2k, 2k]$ и $|A| \le 2k + 4$, имеем $\sum_{x \in A} |x| \le 2\sum_{j=k-1}^{2k} j = 3k^2 + 5k - 2 < \frac{3}{16} n^2 + n$, откуда
  $$|W(\theta) - W(u/v)| \le \frac{2\pi}{n v Q}\Bigl(\frac{3}{16} n^2 + n\Bigr) = \frac{3\pi n}{8 v Q} + \frac{2\pi}{v Q}.$$
  В сочетании с (3.3) из леммы 3.2 и $|1 - e(h\theta)|^2 \le 4$:
  $$|W(\theta)| |1 - e(h\theta)|^2 \le \frac{3\pi n}{2 v Q} + \frac{17 v}{n} + \frac{8\pi}{v Q} + \frac{20}{n}.$$
  Функция $v \mapsto \frac{3\pi n}{2 Q} v^{-1} + \frac{17}{n} v$ выпукла на $[k_{\mathrm{fact}}, Q]$, поэтому достигает максимума на концах $v = k_{\mathrm{fact}}$ и $v = Q$. При $n \ge N_1 = 10^{4 \cdot 10^{19}}$ оба конца не превосходят $\sqrt{\frac{102\pi}{k_{\mathrm{fact}}}} + 10^{-15} < 2{,}532 \cdot 10^{-9}$ (что больше границы случая 1).

Складывая оба члена, при $\epsilon_{\mathrm{opt}} = 1{,}474 \cdot 10^{-6}$ получаем
$$\frac{\Delta_h(A)}{n} \le 1{,}474 \cdot 10^{-6} + 10^{-15} + \sqrt{\frac{2}{1{,}474 \cdot 10^{-6}}} \cdot 2{,}532 \cdot 10^{-9} + 10^{-12} < 4{,}423 \cdot 10^{-6} < 4{,}43 \cdot 10^{-6} = \delta_A.$$
Симметрия $(x, y) \mapsto (y, x)$ (при которой $D \mapsto -D$) даёт ту же оценку для $\Delta_h(B)/n$.

*Часть 2.* Для $M \mid H$ и $1 \le H \le \rho n$ положим $h := H/2$; тогда $m_0 \mid h$ и $1 \le h \le \rho n / 2$. Пусть $A'' := A \cap (A - h)$ и $B'' := B \cap (B - h)$. Тогда $|A''| = |A| - \frac{1}{2}\Delta_h(A) \ge 2k - \frac{1}{2}\delta_A n > 1$, и аналогично $|B''| > 1$.
- Для всякой пары $(x, y) \in A'' \times B''$ обе клетки $(x, y)$ и $(x + h, y + h)$ лежат в $A \times B$ и имеют одну разность $y - x$. Если $y - x \notin D$, то обе суммы $x + y$ и $x + y + 2h$ лежат в $S$, т.е. $x + y \in S \cap (S - 2h)$. Значит, пара $(S \cap (S - 2h), D)$ покрывает $A'' \times B''$. По подсчёту на границе $|A''| + |B''| \le |S| - \frac{1}{2}\Delta_{2h}(S) + |D| + 2$, откуда
  $$\Delta_{2h}(S) \le \Delta_h(A) + \Delta_h(B) + 2(4 - T) \le 2\delta_A n + 8.$$
- Аналогично обе клетки $(x + h, y)$ и $(x, y + h)$ лежат в $A \times B$ и имеют одну сумму $x + y + h$. Если $x + y \notin S - h$, то обе разности $(y - x) - h$ и $(y - x) + h$ лежат в $D$, т.е. $y - x \in (D + h) \cap (D - h)$. По подсчёту на границе $|A''| + |B''| \le |S| + |D| - \frac{1}{2}\Delta_{2h}(D) + 2$, откуда $\Delta_{2h}(D) \le \Delta_h(A) + \Delta_h(B) + 8 \le 2\delta_A n + 8$. $\blacksquare$


---

### Теорема 3.4 (Явный порог отсутствия нарушителей)
При всяком $n = 4k + 1 \ge N_1 := 10^{4 \cdot 10^{19}}$ на доске $n \times n$ не существует нарушителей: всякая накрывающая расстановка $2k + 1$ ферзей удовлетворяет условию (О). В сочетании с результатом `granica.md` ($n > 2345$) или теоремой Kong ($n \ge 400001$), при всех $n = 4k + 1 \ge 10^{4 \cdot 10^{19}}$ доску $n \times n$ невозможно накрыть $(n + 1)/2$ ферзями.

**Доказательство.** Предположим противное: существует нарушитель при $n = 4k + 1 \ge N_1 = 10^{4 \cdot 10^{19}}$. Выберем параметры:
$$k_{\mathrm{fact}} = 5 \cdot 10^{19}, \quad m_0 = \operatorname{lcm}(1, \dots, k_{\mathrm{fact}}), \quad M = 2 m_0, \quad \rho = 5 \cdot 10^{-16},$$
$$G = 150\,000, \quad \epsilon_{\mathrm{mon}} = 10^{-5}, \quad \tau_s = 10^{-6}, \quad \eta_{\max} = 0{,}031.$$
По лемме 3.1 имеем $M \le 2 \cdot 4^{1{,}0001\, k_{\mathrm{fact}}} < 10^{3{,}011 \cdot 10^{19}}$. Положим $N_0 := \frac{n}{2M}$; тогда $N_0 > 10^{0{,}98 \cdot 10^{19}}$ и $\frac{M}{n} < 10^{-0{,}98 \cdot 10^{19}} \ll 0{,}002$. Значит, к чётному $M$ применима лемма 3.2(3) (без требования $M^2 < n$), дающая оценки (3.4) и $\mathbb{E}[(g_{I, J})_+] < 7{,}5$.

#### Шаг А. Тождество параллелограмма и нижняя граница для осей
Пусть $(X, Y)$ — координаты случайно (равномерно) выбранного ферзя, делённые на $n$. По факту 4 (закон параллелограмма)
$$2\operatorname{Var}(X) + 2\operatorname{Var}(Y) = \operatorname{Var}(X + Y) + \operatorname{Var}(Y - X). \tag{3.7}$$
Оставляя по одному ферзю в каждом из $|C| = 2k + 1 - r_C \ge 2k - 3$ занятых столбцов $x_1 < \dots < x_{|C|}$ и используя $x_b - x_a \ge b - a$, получаем
$$\operatorname{Var}(X) \ge \frac{1}{q n^2 |C|} \sum_{1 \le a < b \le |C|} (b - a)^2 = \frac{|C|(|C|^2 - 1)}{12 q n^2} \ge \frac{1}{48} - \frac{1}{2n},$$
и аналогично для $\operatorname{Var}(Y)$, откуда
$$2\operatorname{Var}(X) + 2\operatorname{Var}(Y) \ge \frac{1}{12} - \frac{2}{n} > 0{,}083332. \tag{3.8}$$

#### Шаг Б. Разложение дисперсии диагоналей по классам вычетов $\bmod M$
Для $i, j, k', l' \in \{0, \dots, M-1\}$ введём целочисленные фактор-множества $\widetilde W_r := \{u \in \mathbb{Z} : M u + r \in W\}$ и масштабированные множества $\hat W_r := \frac{1}{n} W_r$ с их средними $e_i := \mu(\hat A_i)$, $f_j := \mu(\hat B_j)$, $s_{k'} := \mu(\hat S_{k'})$, $d_{l'} := \mu(\hat D_{l'})$ (если какой-то класс пуст, положим его среднее и дисперсию равными $0$). Пусть $\bar s := \frac{1}{M}\sum_{k'} s_{k'}$. Учитывая не более $r_S \le 4$ повторов сумм (каждый с $(X + Y - \bar s)^2 \le 4$), имеем
$$\operatorname{Var}(X + Y) \le \mathbb{E}[(X + Y - \bar s)^2] \le \frac{16}{q} + \sum_{k'=0}^{M-1} \frac{|S_{k'}|}{q}\Bigl(\operatorname{Var}(\hat S_{k'}) + (s_{k'} - \bar s)^2\Bigr).$$
Так как $\operatorname{Var}(\hat S_{k'}) \le 1$, $(s_{k'} - \bar s)^2 \le 4$ и $\sum_{k'} \left|\frac{|S_{k'}|}{q} - \frac{1}{M}\right| \le \mathbb{E}[|\tilde s_K - 1|] + \frac{1}{n} \le \frac{60M + 68}{n}$, получаем
$$\operatorname{Var}(X + Y) \le \mathbb{E}_K\bigl[\operatorname{Var}(\hat S_K)\bigr] + \operatorname{Var}_K(s_K) + \frac{300M + 372}{n}.$$
Аналогично для $Y - X$. Пусть $I, J$ независимы и равномерны на $\mathbb{Z}/M\mathbb{Z}$, $K = (I + J) \bmod M$, $L = (J - I) \bmod M$. Поскольку тройки $(I, J, K)$ и $(I, J, L)$ попарно независимы, по теореме Пифагора
$$\operatorname{Var}(s_K) + \operatorname{Var}(e_I) + \operatorname{Var}(f_J) = \operatorname{Var}(s_K - e_I - f_J) \le \mathbb{E}\bigl[(s_K - e_I - f_J)^2\bigr],$$
$$\operatorname{Var}(d_L) + \operatorname{Var}(e_I) + \operatorname{Var}(f_J) = \operatorname{Var}(d_L - f_J + e_I) \le \mathbb{E}\bigl[(d_L - f_J + e_I)^2\bigr].$$
Складывая для $S$ и $D$ (и пользуясь $\frac{600M + 744}{n} < 10^{-100}$):
$$\operatorname{Var}(X + Y) + \operatorname{Var}(Y - X) \le \mathbb{E}_{I,J}\Bigl[\operatorname{Var}(\hat S_K) + \operatorname{Var}(\hat D_L) + (s_K - e_I - f_J)^2 + (d_L - f_J + e_I)^2\Bigr] + 10^{-100}. \tag{3.9}$$

#### Шаг В. Применение конечной леммы 3.2 к паре классов $(i, j)$
Для каждой пары $(i, j) \in \{0, \dots, M-1\}^2$ положим $\alpha_{i,j} = \lfloor (i + j)/M \rfloor$, $\beta_{i,j} = \lfloor (j - i)/M \rfloor$,
$$E = \widetilde A_i, \quad F = \widetilde B_j, \quad U = \widetilde S_{(i+j)\bmod M} - \alpha_{i,j}, \quad V = \widetilde D_{(j-i)\bmod M} - \beta_{i,j}.$$
Тогда $(U, V)$ покрывает $E \times F$ в смысле (2.1) без переносов, $E, F \subset [-\lfloor N_0 \rfloor - 1, \lfloor N_0 \rfloor]$ (диапазон $D_0 \le 2 N_0 + 1$, $D_E, D_F \le 2 N_0 + 2$), $U, V \subset [-\lfloor 2 N_0 \rfloor - 2, \lfloor 2 N_0 \rfloor + 1]$, а масштабированные средние связаны точно:
$$s_K - (e_I + f_J) = \frac{M}{n}\bigl(\mu(U) - \mu(E) - \mu(F)\bigr), \qquad d_L - (f_J - e_I) = \frac{M}{n}\bigl(\mu(V) - \mu(F) + \mu(E)\bigr).$$

Определим событие сбалансированности размеров $\mathcal{E}_{\mathrm{size}} := \bigl\{|A_I|, |B_J|, |S_K|, |D_L| \in [(1 - \tau_s)N_0, (1 + \tau_s)N_0]\bigr\}$ (на $\mathcal{E}_{\mathrm{size}}$ все четыре класса автоматически непусты). По (3.4) и неравенству Маркова $\mathbb{P}(\neg \mathcal{E}_{\mathrm{size}}) \le \frac{154M + 166}{\tau_s n} < 10^{-100}$.

Для каждого $j$ с $|B_j| \ge (1 - \tau_s)N_0$ применим лемму 2.3(в) к $F = \widetilde B_j$: проверим условие обрезки $H_0 C_{\mathrm{trim}}^m \le \rho N_0$. Имеем $H_0 = \lceil 4G/\epsilon_{\mathrm{mon}} \rceil = 6 \cdot 10^{10}$, $C_{\mathrm{trim}} = 1 + \lceil 4/\epsilon_{\mathrm{mon}} \rceil = 400\,001$, $m = \lceil D_0 / (\rho N_0) \rceil \le \lceil 2{,}001 / \rho \rceil = 4{,}002 \cdot 10^{15}$, откуда
$$\log_{10}\bigl(H_0 C_{\mathrm{trim}}^m\bigr) < 2{,}25 \cdot 10^{16} \ll 0{,}98 \cdot 10^{19} - 16 < \log_{10}(\rho N_0).$$
Условие выполнено с колоссальным запасом! Получаем зависящие **только от $j$** шаги $h_B(j), h_T(j) \in [H_0, \rho N_0]$ и обрезки $r_B(j), r_T(j) < \frac{\epsilon_{\mathrm{mon}}\rho}{4} N_0$ (для остальных $j$ положим $h_B(j) = h_T(j) = 1$, $r_B(j) = r_T(j) = 0$). Аналогично для каждого $i$ получаем зависящие **только от $i$** шаги $h_L(i), h_R(i) \in [H_0, \rho N_0]$ и $r_L(i), r_R(i) < \frac{\epsilon_{\mathrm{mon}}\rho}{4} N_0$.

Введём глобальную неотрицательную случайную величину $\widetilde\eta_{i,j}$ (определённую для всех $(i, j)$) как сумму четырёх краевых вкладов из (2.5')–(2.6') плюс $4g'$, делённую на $N_0$, в которой $L_{\mathrm{край}}/h$ заменено на $\epsilon_{\mathrm{mon}}$, $3 L_{\mathrm{край}}$ — на $6(G + r_{\mathrm{край}})$, а $b - a + 1$ и $t - c + 1$ — на $2 N_0 + 2$. Для фиксированного $j$ при усреднении по равномерному $I$ величины $I, I + j, j - I$ равномерны на $\mathbb{Z}/M\mathbb{Z}$, а для всякого $1 \le r \le h_B(j) \le \rho N_0$ имеем $r M \le \rho n / 2$, так что по лемме 3.3:
$$\mathbb{E}_I\bigl[\Delta_r(\widetilde A_I)\bigr] = \frac{\Delta_{rM}(A)}{M} \le 2\delta_A N_0, \qquad \mathbb{E}_I\bigl[\Delta_r(\widetilde S_{I+j})\bigr], \, \mathbb{E}_I\bigl[\Delta_r(\widetilde D_{j-I})\bigr] \le 4\delta_A N_0 + \frac{8}{M}.$$
Значит, вклад гладкости на нижней стороне в $\mathbb{E}[\mathcal{E}_B^U + \mathcal{E}_B^V]/N_0$ не превосходит $(4 + 4 + 1 + 2) \cdot 2 \delta_A = 22 \delta_A$ (плюс $\frac{80}{M N_0}$). То же для остальных трёх сторон (верхняя — усреднение по $I$ при фиксированном $j$; левая и правая — по $J$ при фиксированном $i$). Суммируя по всем четырём сторонам и добавляя вклады монотонности ($16\epsilon_{\mathrm{mon}}$), буферов ($16\rho$) и $O(G/N_0)$:
$$\mathbb{E}_{I,J}\bigl[\widetilde\eta_{I,J}\bigr] \le 88\delta_A + 16\epsilon_{\mathrm{mon}} + 16\rho + 16\epsilon_{\mathrm{mon}}\rho + \frac{52G + 16\epsilon_{\mathrm{mon}}}{N_0} + \frac{320}{M N_0} \le 5{,}499 \cdot 10^{-4}. \tag{3.10}$$

#### Шаг Г. Поточечная оценка под знаком математического ожидания в (3.9)
Обозначим подынтегральное выражение в (3.9) через $\Phi(i, j)$. Разберём три случая:
1. **$(i, j) \notin \mathcal{E}_{\mathrm{size}}$:** тривиально $\Phi(i, j) \le 1 + 1 + 4 + 4 = 10$. Вклад в $\mathbb{E}[\Phi]$ не превосходит $10 \cdot 10^{-100} < 10^{-99}$.
2. **$(i, j) \in \mathcal{E}_{\mathrm{size}}$ и $g_{i,j} > G$:** при сбалансированных размерах крайняя упаковка $|A_i| \ge (1 - \tau_s)N_0$ точек с шагом $\frac{1}{2N_0}$ в $[-\frac{1}{2}, \frac{1}{2}]$ даёт $|e_i|, |f_j| \le \frac{1}{4} + \frac{\tau_s}{4} + \frac{1}{4N_0} < 0{,}250001$, а аналогичная упаковка в $[-1, 1]$ даёт $|s_K|, |d_L| < 0{,}750001$. Максимум выпуклой функции $(s - e - f)^2 + (d - f + e)^2$ на этом брусе достигается в вершине (где одно из слагаемых $\le 1{,}250003^2$, а другое $\le 0{,}750001^2$) и меньше $2{,}13$. Добавляя $\operatorname{Var}(\hat S_K) + \operatorname{Var}(\hat D_L) \le 2$, получаем $\Phi(i, j) \le 4{,}13$. Поскольку по лемме 3.2(3) имеем $\mathbb{E}[(g_{I,J})_+] < 7{,}5$, по неравенству Маркова $\mathbb{P}(g_{I,J} > G) \le \frac{7{,}5}{G} = 5 \cdot 10^{-5}$, и вклад этого случая не превосходит $4{,}13 \cdot 5 \cdot 10^{-5} < 2{,}07 \cdot 10^{-4}$.
3. **$(i, j) \in \mathcal{G}_0 := \mathcal{E}_{\mathrm{size}} \cap \{g_{i,j} \le G\}$:** применима лемма 2.3(г), дающая целочисленные отрезки $I'_U, I'_V$ точных размеров $|U|, |V|$ с $(|U \setminus I'_U| + |V \setminus I'_V|)/N_0 \le \widetilde\eta_{i,j}$.
   - *Внутриклассовая дисперсия:* центр $\hat s_0$ отрезка $\hat I'_U$ удовлетворяет $|\hat s_0| \le 0{,}75001$, поэтому для всякого $\hat s \in \hat S_K \subset [-1, 1]$ имеем $(\hat s - \hat s_0)^2 \le 1{,}75001^2 < 3{,}08$. Следовательно,
     $$\operatorname{Var}(\hat S_K) + \operatorname{Var}(\hat D_L) \le \frac{1}{48}(\tilde s_K^2 + \tilde d_L^2) + \frac{3{,}08}{1 - \tau_s}\widetilde\eta_{i,j} \le \frac{1}{48}(\tilde s_K^2 + \tilde d_L^2) + 3{,}09\,\widetilde\eta_{i,j}.$$
   - *Рассогласование средних:* для $u := |s_K - \hat s_0|$ и $v := |d_L - \hat d_0|$ имеем $u + v \le \frac{1{,}75001 + 0{,}25001}{1 - \tau_s}\widetilde\eta_{i,j} \le 2{,}002\,\widetilde\eta_{i,j}$.
     - Если $\widetilde\eta_{i,j} \le \eta_{\max} = 0{,}031$: в масштабе $\frac{1}{2N_0}$ имеем $z := \frac{z_*}{2N_0} \le \sqrt{0{,}500001\,\widetilde\eta_{i,j}} \le 0{,}1245$ и $g_{\mathrm{sc}} := \frac{\gamma}{2N_0} \le \tau_s + \frac{1}{2N_0} \le 1{,}01 \cdot 10^{-6}$. Условие леммы 2.4 выполнено: $4z + 2g_{\mathrm{sc}} < 0{,}4981 < 0{,}499999 \le \min(|E|, |F|)/(2N_0)$. Из (2.14) после деления на $\frac{1 - \tau_s}{2} \ge 0{,}4999995$:
       $$|e_I - \hat x_0| + |f_J - \hat y_0| \le \underbrace{(5{,}00001 + 20{,}0001 \cdot 0{,}1245) z}_{\le 5{,}2964\sqrt{\widetilde\eta_{i,j}} =: A_1} + \underbrace{5{,}3 \cdot 10^{-6}}_{=: A_2}.$$
       Поскольку $u + v \le 2{,}002\sqrt{0{,}031}\sqrt{\widetilde\eta_{i,j}} < 0{,}3525\sqrt{\widetilde\eta_{i,j}}$, получаем $(u + A_1)^2 + (v + A_1)^2 \le (2 A_1^2 + 2 A_1(u+v) + (u+v)^2) < 60{,}02\,\widetilde\eta_{i,j}$. Учитывая $A_2$ через $(X + A_2)^2 \le 1{,}001 X^2 + 1001 A_2^2$:
       $$(s_K - e_I - f_J)^2 + (d_L - f_J + e_I)^2 \le 1{,}001 \cdot 60{,}02\,\widetilde\eta_{i,j} + 2002(5{,}3 \cdot 10^{-6})^2 < 60{,}1\,\widetilde\eta_{i,j} + 10^{-7}.$$
     - Если $\widetilde\eta_{i,j} > \eta_{\max} = 0{,}031$: тривиальная оценка случая 2 даёт $(s_K - e_I - f_J)^2 + (d_L - f_J + e_I)^2 < 2{,}13 < \frac{2{,}13}{0{,}031}\widetilde\eta_{i,j} < 68{,}72\,\widetilde\eta_{i,j}$.

Объединяя оба подслучая, на $\mathcal{G}_0$ имеем $\Phi(i, j) \le \frac{1}{48}(\tilde s_K^2 + \tilde d_L^2) + 71{,}81\,\widetilde\eta_{i,j} + 10^{-7}$.

#### Шаг Д. Итоговое противоречие
Поскольку $\mathbb{E}[\tilde s_K^2] \le 1 + 6\mathbb{E}[|\tilde s_K - 1|] \le 1 + \frac{360M + 402}{n}$ (так как $\tilde s_K \le 4 + \frac{2M}{n}$), имеем $\frac{1}{48}\mathbb{E}[\tilde s_K^2 + \tilde d_L^2] \le \frac{1}{24} + 10^{-100}$. Подставляя оценки всех трёх случаев и (3.10) в (3.9), получаем
$$\operatorname{Var}(X + Y) + \operatorname{Var}(Y - X) \le \frac{1}{24} + 71{,}81 \cdot 5{,}499 \cdot 10^{-4} + 2{,}07 \cdot 10^{-4} + 10^{-6} < 0{,}08137.$$
С другой стороны, по (3.7) и (3.8),
$$\operatorname{Var}(X + Y) + \operatorname{Var}(Y - X) = 2\operatorname{Var}(X) + 2\operatorname{Var}(Y) > 0{,}08333.$$
Противоречие ($0{,}08137 < 0{,}08333$, запас $> 0{,}0019$) завершает доказательство теоремы 3.4. $\blacksquare$

### 4.1. Шесть аналитических улучшений и уменьшенный порог $N_1 = 10^{6 \cdot 10^{15}}$

#### Лемма 4.1 (Элементарная оценка Хэнсона для $\operatorname{lcm}(1, \dots, m)$)
Пусть $a_1 = 2$, $a_{r+1} = a_r^2 - a_r + 1$ — последовательность Сильвестра:
$$a_1 = 2, \; a_2 = 3, \; a_3 = 7, \; a_4 = 43, \; a_5 = 1807, \; a_6 = 3\,263\,443, \; a_7 = 10\,650\,056\,950\,807,$$
$$a_8 = 113\,423\,713\,055\,421\,844\,361\,000\,443 > 10^{26}.$$
Для любого целого $m \in [2 a_7, a_8 - 1]$ выполняется
$$\operatorname{lcm}(1, 2, \dots, m) \le m^8 \prod_{i=1}^7 a_i^{m/a_i} < m^8 \cdot 2{,}952^m. \tag{4.1}$$

**Доказательство.** Индукцией по $r \ge 2$ имеем $\sum_{i=1}^{r-1} \frac{1}{a_i} = 1 - \frac{1}{a_r - 1}$ (база $\frac{1}{2} = 1 - \frac{1}{3-1}$; переход: $1 - \frac{1}{a_r - 1} + \frac{1}{a_r} = 1 - \frac{1}{a_r(a_r - 1)} = 1 - \frac{1}{a_{r+1} - 1}$). Для всякого целого $x \in [1, a_8 - 1]$ выберем наименьшее $r \in \{1, \dots, 8\}$ с $a_r > x$; тогда $\lfloor x / a_i \rfloor = 0$ при $i \ge r$, и
$$\sum_{i=1}^7 \left\lfloor \frac{x}{a_i} \right\rfloor = \sum_{i=1}^{r-1} \left\lfloor \frac{x}{a_i} \right\rfloor \le x\Bigl(1 - \frac{1}{a_r - 1}\Bigr) < x.$$
Поскольку левая часть целая, $\sum_{i=1}^7 \lfloor x/a_i \rfloor \le x - 1$, т.е. $x - \sum_{i=1}^7 \lfloor x/a_i \rfloor \ge 1$.

Положим $n_i := \lfloor m/a_i \rfloor \ge 2$ ($1 \le i \le 7$) и $r := m - \sum_{i=1}^7 n_i$. Из доказанного выше $r \ge 1$, а также $\sum_{i=1}^7 n_i > m\bigl(1 - \frac{1}{a_8 - 1}\bigr) - 7 > m - 8$, так что $1 \le r \le 7$. Число $C(m) := \frac{m!}{\prod_{i=1}^7 n_i!}$ является целым (мультиномиальный коэффициент, умноженный на $r!$). По формуле Лежандра для любого простого $p \le m$:
$$v_p(C(m)) = \sum_{j=1}^{\lfloor \log_p m \rfloor} \left(\left\lfloor \frac{m}{p^j} \right\rfloor - \sum_{i=1}^7 \left\lfloor \frac{\lfloor m/p^j \rfloor}{a_i} \right\rfloor\right) \ge \lfloor \log_p m \rfloor = v_p\bigl(\operatorname{lcm}(1, \dots, m)\bigr),$$
следовательно $\operatorname{lcm}(1, \dots, m) \mid C(m)$ и $\operatorname{lcm}(1, \dots, m) \le C(m)$. Из интегральной оценки $n\ln n - n + 1 = \int_1^n \ln x\, dx \le \sum_{j=2}^n \ln j \le \int_1^n \ln x\, dx + \ln n$ следует $e(n/e)^n \le n! \le e n (n/e)^n$ для всех $n \ge 1$. Кроме того, $0 \le \frac{m}{a_i} - n_i < 1$ влечёт $\frac{(m/a_i)^{n_i}}{n_i^{n_i}} < \bigl(1 + \frac{1}{n_i}\bigr)^{n_i} < e$, т.е. $n_i^{n_i} > e^{-1}(m/a_i)^{n_i}$. Подставляя в $C(m)$:
$$C(m) \le \frac{e m (m/e)^m}{\prod_{i=1}^7 e(n_i/e)^{n_i}} = e^{-6 - r} m \frac{m^m}{\prod_{i=1}^7 n_i^{n_i}} < e^{1 - r} m^{r+1} \prod_{i=1}^7 a_i^{n_i} \le m^8 \prod_{i=1}^7 a_i^{m/a_i}.$$
Прямой подсчёт даёт $\prod_{i=1}^7 a_i^{1/a_i} = 2{,}951724\ldots < 2{,}952$ ($\log_{10} 2{,}952 < 0{,}47012$). $\blacksquare$

---

#### Лемма 4.2 (Двухстрочное усиление леммы 2.3(а))
В обозначениях леммы 2.3(а) для произвольных $h \ge 1$ выполняются безусловные неравенства (без слагаемых $\mathcal{D}_h(U), \mathcal{D}_h(V), \mathcal{D}_h(E), \Delta_h(U)$ и с односторонним буфером $+h$):
$$\sum_{s=a+c}^{b+c} \bigl|1_U(s) - \psi_B(s)\bigr| \le \mathcal{A}_h(U) + \frac{1}{2}\mathcal{A}^+_h(U) + L_B + (b - a + 1)\frac{L_B}{h} + h, \tag{4.2}$$
$$\sum_{d=c-b}^{c-a} \bigl|1_V(d) - \psi_{B,V}(d)\bigr| \le \mathcal{A}^+_h(V) + \frac{1}{2}\mathcal{A}_h(V) + L_B + (b - a + 1)\frac{L_B}{h} + h. \tag{4.3}$$

**Доказательство.** Для любых $f \in \{0, 1\}$ и $\bar f, \bar g \in [0, 1]$ верно элементарное неравенство
$$\bigl|f - (\bar f - \bar g)_+\bigr| \le |f - \bar f| + f\bar g \tag{4.4}$$
(при $f = 0$: $(\bar f - \bar g)_+ \le \bar f$; при $f = 1$: $1 - (\bar f - \bar g)_+ = \min(1, 1 - \bar f + \bar g) \le (1 - \bar f) + \bar g$).
Для $U$: на левом буфере $u \in [a, \min(b, a + h - 1)]$ вклад не превосходит $h$. Для $u \in [a + h, b]$ имеем $|f(u) - \psi_B(u + c)| \le |f(u) - \bar f(u)| + f(u)\bar g(u) + \frac{L_B}{h}$. Сумма $\sum_{u=a+h}^b |f(u) - \bar f(u)| \le \frac{1}{h}\sum_{i=1}^{h-1} \sum_{u \in \mathbb{Z}} |f(u) - f(u + i)| = \mathcal{A}_h(U)$. Далее, $f(u)\bar g(u) = \frac{1}{h}\sum_{r=1}^h f(u) g(u - r)$; при $u \in [a + h, b]$ и $r \in [1, h]$ точка $x = u - r$ лежит в $[a, b]$, где $g(x) \le 1 - f(x) + \Delta(x)$, поэтому $f(x + r) g(x) \le f(x + r)(1 - f(x)) + \Delta(x)$. Суммируя по $u \in [a + h, b]$ и усредняя по $r = 1, \dots, h$, получаем $\sum_{u=a+h}^b f(u)\bar g(u) \le \frac{1}{2}\mathcal{A}^+_h(U) + L_B$, что даёт (4.2).
Для $V$: аналогично $|g - (\bar g - \bar f)_+| \le |g - \bar g| + g\bar f$. Правый буфер $u \in [\max(a, b - h + 1), b]$ даёт $\le h$. Для $u \in [a, b - h]$ имеем $\sum |g(u) - \bar g(u)| \le \mathcal{A}^+_h(V)$ и $g(u)\bar f(u) = \frac{1}{h}\sum_{i=0}^{h-1} g(u) f(u + i)$ с $x = u + i \in [a, b]$: при $i = 0$ верно $g(x)f(x) \le \Delta(x)$, при $i \ge 1$ верно $g(x - i) f(x) \le g(x - i)(1 - g(x)) + \Delta(x)$, что после суммирования и усреднения даёт $\le \frac{1}{2}\mathcal{A}_h(V) + L_B$ и (4.3). $\blacksquare$


---

#### Лемма 4.3 (Асимметричная лемма 2.4 с $\alpha = 3/4$, Случаем Б и совместной хвостовой оценкой $\frac{113}{48}$)
Пусть в условиях леммы 2.4 выполнено $B_{\mathrm{sc}} := \frac{B}{(2N_0)^2} \le \frac{1 + \tau_s}{4}\eta$, $\tau_s = 10^{-6}$, $\gamma_{\mathrm{sc}} := \frac{\gamma}{2N_0} \le 1{,}01 \cdot 10^{-6}$, $a, b \in [a_{\min}, a_{\max}] = [\frac{1 - \tau_s}{2}, \frac{1 + \tau_s}{2}]$, $D_E, D_F \le D := 1 + 10^{-12}$, $\widehat R_{\mathrm{sc}} \le \frac{1 + \tau_s}{4} + 10^{-12}$ и $u + v \le \frac{2{,}002}{1 - \tau_s}\eta$ (в нормировке $\frac{1}{2N_0}$). Тогда для всех $\eta \ge 0$ подынтегральное выражение $\Phi(i, j) = \operatorname{Var}(\hat S_K) + \operatorname{Var}(\hat D_L) + (s_K - e_I - f_J)^2 + (d_L - f_J + e_I)^2$ на $\mathcal{G}_0$ удовлетворяет
$$\Phi(i, j) \le \frac{1}{48}(\tilde s_K^2 + \tilde d_L^2) + 18{,}35\,\eta + 10^{-7}, \tag{4.5}$$
а на всём событии $\mathcal{E}_{\mathrm{size}}$ (независимо от $g_{i, j}$ и $\eta$) выполняется совместная верхняя граница
$$\Phi(i, j) \le \frac{113}{48} + 10\tau_s < 2{,}355. \tag{4.6}$$

**Доказательство.**
*Часть 1. Совместная оценка (4.6) и хвост $\eta > \eta_{\max} := 0{,}142$.*
На $\mathcal{E}_{\mathrm{size}}$ точки $\hat S_K \subset [-1, 1]$ разделены шагом не менее $\frac{1}{2N_0}$, поэтому их окрестности радиуса $\frac{1}{4N_0}$ образуют множество $\mathcal{I}_S \subset [-L, L]$ ($L := 1 + \frac{1}{4N_0}$) меры $\ell = \frac{|S_K|}{2N_0} \ge \ell_0 := \frac{1 - \tau_s}{2}$. Так как $\frac{1}{h}\int_{s - h/2}^{s + h/2} (x - u)^2\, dx = (s - u)^2 + \frac{h^2}{12} \ge (s - u)^2$, для любого $u \in \mathbb{R}$ имеем
$$\operatorname{Var}(\hat S_K) + (s_K - u)^2 = \frac{1}{|S_K|}\sum_{\hat s \in \hat S_K} (\hat s - u)^2 \le \frac{1}{\ell}\int_{\mathcal{I}_S} (x - u)^2\, dx \le \max_{\substack{E \subset [-L, L] \\ |E| = \ell_0}} \frac{1}{\ell_0}\int_E (x - u)^2\, dx =: F(|u|)$$
(уменьшение $\ell$ до $\ell_0$ отбрасыванием точек с наименьшим $(x - u)^2$ лишь увеличивает среднее). Явное интегрирование экстремального множества (наиболее удалённого от $|u|$ в $[-L, L]$) даёт гладкую выпуклую функцию $F(t)$:
$$F(t) = \begin{cases} \frac{2 L^3 - 2(L - \ell_0/2)^3}{3\ell_0} + \frac{2L}{\ell_0} t^2, & 0 \le t \le \ell_0/2, \\ \frac{\ell_0^2}{12} + \bigl(L - \frac{\ell_0}{2} + t\bigr)^2, & t \ge \ell_0/2. \end{cases}$$
Для $u = e_I + f_J$ и $v = f_J - e_I$ крайняя упаковка $A_I, B_J$ в $[-\frac{1}{2}, \frac{1}{2}]$ даёт $|e_I|, |f_J| \le \frac{1 + \tau_s}{4} + \frac{1}{4N_0}$, откуда $|u| + |v| = 2\max(|e_I|, |f_J|) \le U_{\max} := \frac{1 + \tau_s}{2} + \frac{1}{2N_0}$. По выпуклости максимум $F(|u|) + F(|v|)$ на ромбе $|u| + |v| \le U_{\max}$ достигается в вершине $(U_{\max}, 0)$:
$$\Phi(i, j) \le F(U_{\max}) + F(0) \le \frac{113}{48} + 10\tau_s + \frac{5}{N_0} < 2{,}3542 < 2{,}355,$$
что доказывает (4.6). При $\eta > \eta_{\max} = 0{,}142$ вычитание $\frac{1}{48}(\tilde s_K^2 + \tilde d_L^2) \ge \frac{(1 - \tau_s)^2}{24}$ даёт $\Phi(i, j) - \frac{1}{48}(\tilde s_K^2 + \tilde d_L^2) < 2{,}313 < \frac{2{,}313}{0{,}142}\eta < 16{,}29\,\eta < 18{,}35\,\eta$.

*Часть 2. Раздельные квантили $(z_1, z_2)$ при $\eta \le \eta_{\max} = 0{,}142$.*
Перейдём к нормированным множествам $\widehat E, \widehat F$ (в масштабе $\frac{1}{2N_0}$) с мерами $a, b \in [a_{\min}, a_{\max}]$, $c_0 = \min(a, b)/2$, и функциями $\lambda_1(z), \lambda_2(z)$ из леммы 2.4. Зафиксируем наклон $\alpha := \frac{3}{4}$ и определим
$$z_1 := \inf\bigl\{z \in (0, c_0) : \lambda_1(z) \le \tfrac{3}{4} z\bigr\}, \qquad z_2 := \inf\bigl\{z \in (0, c_0) : \lambda_2(z) \le \tfrac{3}{4} z\bigr\}.$$
Для всякого $z \in (0, z_1)$ и $(\xi, \eta') \in T_{3/4}(z) := \{(\xi, \eta') \in (0, z)^2 : \xi + \eta' < \frac{3}{2} z\}$ монотонность $\phi_E, \phi_F$ даёт $r_E(a - \xi) - r_F(\eta') - \widehat R_{\mathrm{sc}} \ge \lambda_1(z) - \frac{\xi + \eta'}{2} > 0$. Площадь $T_{3/4}(z)$ равна $z^2 - \frac{1}{2}(z/2)^2 = \frac{7}{8} z^2$. Устремляя $z \uparrow z_1$ (и аналогично $z \uparrow z_2$), получаем две **непересекающиеся** области плохих пар $\Omega_1 \subset (a - z_1, a) \times (0, z_1)$ и $\Omega_2 \subset (0, z_2) \times (b - z_2, b)$ (так как $z_1, z_2 \le c_0 \le \min(a, b)/2$), откуда
$$\frac{7}{8}(z_1^2 + z_2^2) \le B_{\mathrm{sc}} \le \frac{1 + \tau_s}{4}\eta \implies R^2 := z_1^2 + z_2^2 \le \frac{1 + \tau_s}{3{,}5}\eta \le R_{\max}^2 := \frac{1 + \tau_s}{3{,}5} \cdot 0{,}142 < 0{,}2015^2.$$
В частности, $z_1 + z_2 \le \sqrt{2}\, R < 0{,}2849 < a_{\min}$ и $3{,}5(z_1 + z_2) + 2\gamma_{\mathrm{sc}} < 0{,}997 < 2 a_{\min} \le a + b$.

Беря произвольные $z'_1 \in (z_1, c_0), z'_2 \in (z_2, c_0)$ и устремляя их в конце к $z_1, z_2$ (опускаем штрихи), имеем $\lambda_1(z_1) \le \frac{3}{4} z_1$ и $\lambda_2(z_2) \le \frac{3}{4} z_2$, т.е. для $r_1 := r_E(z_2)$, $r_2 := r_E(a - z_1)$, $\rho_1 := r_F(z_1)$, $\rho_2 := r_F(b - z_2)$, $\Delta_E := \phi_E(a - z_1) - \phi_E(z_2) \ge 0$, $\Delta_F := \phi_F(b - z_2) - \phi_F(z_1) \ge 0$:
$$r_2 \le \rho_1 + \widehat R_{\mathrm{sc}} - \frac{1}{4} z_1, \qquad \rho_2 \le r_1 + \widehat R_{\mathrm{sc}} - \frac{1}{4} z_2, \qquad \Delta_E + \Delta_F \le \frac{3}{4}(z_1 + z_2) + \gamma_{\mathrm{sc}}. \tag{4.7}$$

Назовём ось $E$ *хорошей*, если $r_1 \le D_E/2 - \delta_E$ (иначе — *плохой*), и аналогично для $F$. Если $E$ плохая, то на $[r_1, r_2]$ имеем $u'(r) \le 1$, откуда $a - z_1 - z_2 = \int_{r_1}^{r_2} u' \le 2\Delta_E$, т.е. $\Delta_E \ge \frac{a - z_1 - z_2}{2}$. Обе оси не могут быть плохими одновременно, иначе $\Delta_E + \Delta_F \ge \frac{a + b}{2} - (z_1 + z_2) > \frac{3}{4}(z_1 + z_2) + \gamma_{\mathrm{sc}}$, что противоречит $3{,}5(z_1 + z_2) + 2\gamma_{\mathrm{sc}} < a + b$.

*Оценка хорошей оси $E$ (и аналогично $F$ с обменом $z_1 \leftrightarrow z_2$):*
1. Поскольку $[-r_1, r_1]$ содержится в объемлющем отрезке $I_E$ длины $D_E$, имеем $a - z_2 = |\widehat E \setminus (-r_1, r_1)| \le D_E - 2r_1$, откуда $r_1 \le \frac{D_E - a + z_2}{2}$.
2. Усредняя $r_2 \le \frac{D_E}{2} + \delta_E$ и $r_2 \le \frac{D_E}{2} - \delta_E + 2\Delta_E$, получаем $r_2 \le \frac{D_E}{2} + \Delta_E$; если $F$ тоже хорошая, то $\rho_1 \le \frac{D_F - b + z_1}{2}$ и (4.7) дают $r_2 \le \frac{D_F - b}{2} + \widehat R_{\mathrm{sc}} + \frac{1}{4} z_1 \le 0{,}500002 + \frac{1}{4} z_1$.
3. Из тождества $\Delta_E = r_2 - r_1 - \frac{a - z_1 - z_2}{2}$ и $r_2 \le \frac{D_E}{2} - \delta_E + 2\Delta_E$ получаем $r_1 + M_E \le D_E - \frac{a - z_1 - z_2}{2} + \Delta_E$, а так как $0 \in I_E$, то $M_E \le D_E$.
4. Поскольку $u'(r) \le 2$ на $[0, r_1]$ (масса $z_2$) и на $[r_2, M_E]$ (масса $z_1$), крайняя упаковка даёт
   $$\int_0^{r_1} r u' + \int_{r_2}^{M_E} r u' \le z_2\Bigl(r_1 - \frac{z_2}{4}\Bigr) + z_1\Bigl(M_E - \frac{z_1}{4}\Bigr) \le \max\Bigl(\frac{1}{2} z_1 + \frac{1}{4} z_2, \; z_1 - \frac{1}{4} z_2\Bigr) + \frac{R^2}{4} + 10^{-6} R + \min(z_1, z_2)\Delta_E$$
   (проверка обоих случаев $z_1 \le z_2$ и $z_1 > z_2$ использует $D_E \le 1 + 10^{-12}$, $a \ge a_{\min} = \frac{1 - \tau_s}{2}$, $\frac{\tau_s}{4}(z_1 + z_2) < 10^{-6} R$ и $2z_1 z_2 + z_2^2 - z_1^2 \le z_1^2 + z_2^2$).
5. На $[r_1, r_2]$ для $w = |p_+ - p_-| \in [0, 1]$ с $W = \int_{r_1}^{r_2} w \le \min(2\Delta_E, a - z_1 - z_2)$ упаковка у правого края $r_2$ даёт $\int_{r_1}^{r_2} r w \le W(r_2 - W/2)$. В частности:
   - если $F$ тоже хорошая (Случай А): $\int_{r_1}^{r_2} r w \le 2\Delta_E r_2 \le (1{,}000004 + \frac{1}{2} z_1)\Delta_E$;
   - в общем случае (Случай Б): по тождеству $D_E \Delta_E - W(\frac{D_E}{2} + \Delta_E - \frac{W}{2}) = \frac{1}{2}(2\Delta_E - W)(D_E - W) \ge 0$ имеем $\int_{r_1}^{r_2} r w \le D_E \Delta_E$.

*Оценка плохой оси $E$ (Случай Б, когда $F$ хорошая):*
На $[r_1, M_E]$ имеем $u'(r) \le 1$, откуда $r_1 \le r_2 - m$ ($m := a - z_1 - z_2$) и $\int_{r_1}^{r_2} r u' \le m(r_2 - m/2)$, $\int_{r_2}^{M_E} r u' \le z_1(M_E - z_1/2)$. Без ограничения общности $m_E - x_0 > 0$, тогда левый край $I_E = [U'_E - D_E, U'_E]$ удовлетворяет $U'_E - D_E > -r_1 \ge -r_2$, поэтому (и при $U'_E \ge r_2$, и при $U'_E < r_2$) имеем $M_E = U'_E \le r_2 + D_E - (a - z_1)$. Складывая три куска интеграла, замечаем полное сокращение $a z_1$ и $z_1^2$:
$$\left|\int_{\widehat E} u\, du\right| \le z_2\Bigl(r_2 - m - \frac{z_2}{4}\Bigr) + m\Bigl(r_2 - \frac{m}{2}\Bigr) + z_1\Bigl(r_2 + D_E - a + \frac{z_1}{2}\Bigr) = a r_2 - \frac{a^2}{2} + D_E z_1 + \frac{z_2^2}{4}.$$
Подставляя $r_2 \le \frac{D_F - b}{2} + \widehat R_{\mathrm{sc}} + \frac{1}{4} z_1$ и деля на $a \ge a_{\min}$ (все члены монотонно убывают по $a, b$):
$$X_{\mathrm{bad}} := \frac{1}{a}\left|\int_{\widehat E} u\, du\right| \le 0{,}250002 + 2{,}25001\, z_1 + 0{,}50001\, z_2^2.$$

*Часть 3. Чисто алгебраические $2\times 2$-оценки в Случаях А и Б.*
- **Случай А (обе оси хорошие):** записываем $z_1 = R c$, $z_2 = R s$ ($c, s \ge 0$, $c^2 + s^2 = 1$), отделяем $\gamma_{\mathrm{sc}} \le 1{,}01 \cdot 10^{-6}$ в аддитивную константу $A_2 \le 2{,}6 \cdot 10^{-6}$ (обрабатываемую через $(U + 2 A_2)^2 \le 1{,}001 U^2 + 4004 A_2^2$, дающую $< 10^{-7}$ для всех $\eta \ge 0$). Коэффициент при $\Delta_E$ равен $1{,}000004 + (0{,}5 c + \min(c, s)) R \le 1{,}000004 + \sqrt{1{,}25}\, R_{\max} < 1{,}226$, откуда $k_S := 0{,}75 \cdot 1{,}226 = 0{,}9195$. По выпуклости максимум $(X')^2 + (Y')^2$ на $\Delta'_E + \Delta'_F = 0{,}75(c + s)R$ достигается в вершине $\Delta'_E = 0{,}75(c + s)R, \Delta'_F = 0$ (с точностью до симметрии $c \leftrightarrow s$). В обеих ветвях ($c \le s$ и $c > s$) квадратичная форма $a_{1}^2 + b_{1}^2$ на $c^2 + s^2 = 1$ ограничивается наибольшим собственным значением $2\times 2$-матрицы (максимум $\lambda_{A2} = 4{,}2992$ при $c > s$). Учитывая $+0{,}25 R_{\max}$ по неравенству Минковского и добавляя перекрёстный член $2(u+v)(X'+Y') + (u+v)^2$ (с $u + v \le 2{,}002\sqrt{0{,}142}\sqrt{\eta}$), получаем
  $$(s_K - e_I - f_J)^2 + (d_L - f_J + e_I)^2 \le 15{,}236\,\eta + 10^{-7},$$
  а с внутриклассовой дисперсией $+3{,}09\,\eta$ — не более **$18{,}326\,\eta + 10^{-7}$**.
- **Случай Б (без ограничения общности $E$ плохая, $F$ хорошая):** положим $s := z_1 + z_2$, $t := z_1 - z_2$; тогда $s^2 + t^2 = 2 R^2 \le \frac{4}{7}(1 + \tau_s)\eta$ и $|t| \le s$. Из $\Delta_F \le \frac{5}{4} s + \gamma_{\mathrm{sc}} - \frac{a_{\min}}{2} \ge 0$ следует $s \in [0{,}19999, 0{,}2849]$ (в частности $\eta > 0{,}0699$). Пользуясь $z_2^2 \le R_{\max} z_2$, имеем $X_{\mathrm{bad}} \le 0{,}250002 + 1{,}1755 s + 1{,}0747 t$ и $Y_{\mathrm{good}} \le \frac{1}{a_{\min}}\bigl(0{,}375 s - c_t t + 0{,}25 R_{\max}^2 + (D + 0{,}5 s_{\mathrm{hi}})(\frac{5}{4} s + \gamma_{\mathrm{sc}} - \frac{a_{\min}}{2})\bigr)$, где $c_t = 0{,}125$ при $t \ge 0$ и $c_t = 0{,}625$ при $t < 0$. Разбивая отрезок $[0{,}19999, 0{,}2849]$ на две полосы $[0{,}19999, 0{,}24]$ и $[0{,}24, 0{,}2849]$, на каждой полосе гомогенизируем свободные члены ($0{,}250002 \le \frac{0{,}250002}{s_{\mathrm{lo}}} s$ и отрицательный свободный член $Y_{\mathrm{good}}$ оцениваем сверху через $\frac{\text{const}_Y}{s_{\mathrm{hi}}} s$). Для каждой из 4 получившихся однородных пар $(t \ge 0$ и $t \le 0$ на двух полосах$)$ наибольшее собственное значение $2\times 2$-матрицы даёт $(s_K - e_I - f_J)^2 + (d_L - f_J + e_I)^2 \le 14{,}545\,\eta$, а с внутриклассовой дисперсией $+3{,}09\,\eta$ — не более **$17{,}635\,\eta$**.

Объединяя Случай А ($18{,}326$), Случай Б ($17{,}635$) и хвост ($16{,}29$), получаем (4.5) с константой $18{,}35$. $\blacksquare$

---

#### Лемма 4.4 (Усреднённая гладкость сдвигов: ядро Гиббса $\le 2{,}44$, линейные веса, $N \approx 2n$ без $\theta = 0$)
Зафиксируем $k_{\mathrm{fact}} := 1{,}2 \cdot 10^{16}$, $m_0 := \operatorname{lcm}(1, \dots, k_{\mathrm{fact}})$, $M := 2 m_0$, $\rho := 2 \cdot 10^{-13}$. Пусть $n = 4k + 1 \ge N_1 := 10^{6 \cdot 10^{15}}$. Тогда для любого целого $H \ge 10^8$ с $H M \le \rho n$ выполняются
$$\frac{1}{H}\sum_{r=1}^H \frac{\Delta_{r m_0}(A)}{n} \le \delta_A^{\mathrm{avg}} := 4{,}40 \cdot 10^{-5}, \qquad \frac{1}{H}\sum_{r=1}^H \frac{\Delta_{r m_0}(B)}{n} \le \delta_A^{\mathrm{avg}}, \tag{4.8}$$
$$\frac{1}{H}\sum_{r=1}^H \frac{\Delta_{r M}(S)}{n} \le 2\delta_A^{\mathrm{avg}} + \frac{8}{n}, \qquad \frac{1}{H}\sum_{r=1}^H \frac{\Delta_{r M}(D)}{n} \le 2\delta_A^{\mathrm{avg}} + \frac{8}{n}. \tag{4.9}$$

**Доказательство.** Второе утверждение (4.9) получается мгновенным усреднением $\Delta_{2 r m_0}(S), \Delta_{2 r m_0}(D) \le \Delta_{r m_0}(A) + \Delta_{r m_0}(B) + 8$ (часть 2 леммы 3.3) по $r = 1, \dots, H$. Докажем (4.8) для $A$ (для $B$ симметрично), усиливая часть 1 леммы 3.3 четырьмя элементарными шагами:

1. **Однострочная оценка Гиббса для усреднённого множителя Фурье:** для любых $H \ge 10^8$ и $\phi \in \mathbb{R}$ покажем, что
   $$K_H(\phi) := \frac{1}{H}\sum_{r=1}^H |1 - e(r\phi)|^2 = 2 - 2 g_H(2\pi\phi) \le 2{,}44, \qquad g_H(t) := \frac{1}{H}\sum_{r=1}^H \cos(r t) = \frac{\sin\bigl((H + \frac{1}{2})t\bigr)}{2H \sin(t/2)} - \frac{1}{2H}.$$
   По чётности и $2\pi$-периодичности достаточно $t \in (0, \pi]$. При $t \in [0{,}1, \pi]$ имеем $\sin(t/2) \ge \sin(0{,}05) > 0{,}049$, откуда $|g_H(t)| < 10^{-6}$. При $t \in (0, 0{,}1)$ имеем $\sin(t/2) \ge 0{,}499 t$, и для $u := (H + \frac{1}{2})t > 0$ выполнено $2H\sin(t/2) > 0{,}997 u$. По вогнутости $\sin x$ на $[0, \pi]$ касательная в точке $x_0 = 1{,}35$ даёт $\sin x \le \sin(1{,}35) + \cos(1{,}35)(x - 1{,}35) < 0{,}68006 + 0{,}21901 x$. Так как $0{,}21901 \pi = 0{,}68803 > 0{,}68006$, при $u = \pi + x \in [\pi, 2\pi]$ получаем $\frac{\sin(u - \pi)}{u} \le 0{,}21901$; при $u \in (0, \pi]$ имеем $\sin u \ge 0$, а при $u \ge 2\pi$ имеем $\frac{|\sin u|}{u} \le \frac{1}{2\pi} < 0{,}16$. Следовательно, $\frac{\sin u}{u} \ge -0{,}21901$ для всех $u > 0$, откуда $g_H(t) \ge -\frac{0{,}21901}{0{,}997} - \frac{1}{2H} > -0{,}220$ и $K_H(\phi) \le 2{,}44$.

2. **Тесный модуль $N := 2n + 2\lceil \rho n \rceil + 10$ и исключение $\theta = 0$:** для $h = r m_0 \le \frac{\rho n}{2}$ имеем $|(x + y) - s| \le 8k + h = 2n - 2 + h < N$, так что наложения по модулю $N$ нет. Положим $\epsilon_L := 2{,}19 \cdot 10^{-5}$, $m_Y := \lfloor \epsilon_L n / 2 \rfloor$, и зададим на $Y = Y_B \cup Y_T$ **линейные веса** $\mu(y_j) = \mu(t_j) := \frac{m_Y - j}{m_Y(m_Y + 1)}$ ($0 \le j < m_Y$). Тогда $\sum_{y \in Y} \mu(y) = 1$,
   $$\|\mu\|_2^2 = 2\sum_{j=0}^{m_Y-1} \mu(y_j)^2 = \frac{2m_Y + 1}{3 m_Y(m_Y + 1)} < \frac{2}{3 m_Y} \le \frac{4}{3\epsilon_L n}(1 + 10^{-10}).$$
   Для $F(x) := \sum_{y \in Y} \mu(y)(1_S(x + y) + 1_D(y - x))$ имеем $\hat F(\theta) = N\hat\mu(-\theta)\widehat{1_S}(\theta) + N\hat\mu(\theta)\widehat{1_D}(-\theta)$. В равенстве Парсеваля член $\theta = 0$ обнуляется (так как $1 - e(0) = 0$), а по Коши–Буняковскому на $\theta \ne 0$:
   $$\sum_{\theta \ne 0} |\hat F(\theta)| \le \|\mu\|_2\left(\sqrt{|S|\Bigl(1 - \frac{|S|}{N}\Bigr)} + \sqrt{|D|\Bigl(1 - \frac{|D|}{N}\Bigr)}\right) \le \sqrt{1{,}5001\, n}\,\|\mu\|_2 \le \sqrt{\frac{2{,}0002}{\epsilon_L}}.$$
   В неглавном члене на $J$ сумма $\sum_{x \in J}(F(x) - w(x)) \le \sum_{j=0}^{m_Y - 1} 2\mu(y_j)(8 + 2j) = 8 + \frac{2(m_Y - 1)}{3}$, откуда после умножения на $2/n$ и усреднения краевого вклада $\frac{4 r m_0}{n}$ по $r = 1, \dots, H$:
   $$\frac{1}{H}\sum_{r=1}^H \frac{N}{n}\langle L_{r m_0} w, w - F \rangle \le \frac{2}{3}\epsilon_L + \rho + 10^{-12}.$$

3. **Уточнённая лемма 3.2 на малых $v \le Q < 10^{-7} n$:** в доказательстве леммы 3.2 при $v \le 10^{-7} n$ имеем $\varepsilon_1 = \frac{8v + 8}{n} < 10^{-6}$, $\bar v \ge 1 - 10^{-6}$, $h < 10^{-5}$, откуда $2\bar v - 8h > 1{,}9999$, $h \le \frac{4{,}0003 v + 4{,}001}{n}$, $\tilde a_i \le 1 + \frac{8{,}0004 v + 7{,}1}{n}$ и $|W(u/v)| \le \frac{4{,}001 v + 5}{n}$.

4. **Приближение Дирихле с $Q := \left\lfloor n \sqrt{\frac{0{,}915\pi}{9{,}7625 k_{\mathrm{fact}}}} \right\rfloor \approx 4{,}9535 \cdot 10^{-9} n$:**
   - *Случай 1 ($1 \le v \le k_{\mathrm{fact}}$, $v \mid m_0$):* $K_H(m_0\theta) \le \frac{(H+1)(2H+1)}{6}\bigl(\frac{2\pi m_0}{Q}\bigr)^2 \le \frac{\pi^2}{3} \cdot 1{,}0001 \bigl(\frac{\rho n}{Q}\bigr)^2$, откуда $|W(\theta)| K_H(m_0\theta) \le 1{,}646 \bigl(\frac{\rho n}{Q}\bigr)^2 < 2{,}69 \cdot 10^{-9}$.
   - *Случай 2 ($k_{\mathrm{fact}} < v \le Q$):* используя $K_H(m_0\theta) \le 2{,}44$ и $|W(\theta)| \le \frac{3\pi n}{8 v Q} + \frac{4{,}001 v}{n} + \frac{2\pi}{v Q} + \frac{5}{n}$:
     $$|W(\theta)| K_H(m_0\theta) \le \frac{0{,}915\pi n}{v Q} + \frac{9{,}7625 v}{n} + \frac{4{,}88\pi}{v Q} + \frac{12{,}2}{n} \le 2\sqrt{\frac{0{,}915\pi \cdot 9{,}7625}{k_{\mathrm{fact}}}} + 10^{-14} < 9{,}672 \cdot 10^{-8}.$$
   Складывая оба слагаемых при $\epsilon_L = 2{,}19 \cdot 10^{-5}$:
   $$\frac{1}{H}\sum_{r=1}^H \frac{\Delta_{r m_0}(A)}{n} \le \frac{2}{3} \cdot 2{,}19 \cdot 10^{-5} + 2 \cdot 10^{-13} + \sqrt{\frac{2{,}0002}{2{,}19 \cdot 10^{-5}}} \cdot 9{,}672 \cdot 10^{-8} + 10^{-11} < 4{,}383 \cdot 10^{-5} < 4{,}40 \cdot 10^{-5}. \quad \blacksquare$$

---

#### Теорема 4.5 (Уменьшенный явный порог отсутствия нарушителей)
При всяком $n = 4k + 1 \ge N_1 := 10^{6 \cdot 10^{15}}$ на доске $n \times n$ **не существует нарушителей**: всякая накрывающая расстановка $2k + 1$ ферзей удовлетворяет условию (О). В сочетании с `granica.md` ($n > 2345$) или теоремой Kong ($n \ge 400001$), при всех $n = 4k + 1 \ge 10^{6 \cdot 10^{15}}$ доску $n \times n$ невозможно накрыть $(n + 1)/2$ ферзями.

**Доказательство.** Предположим существование нарушителя при $n = 4k + 1 \ge N_1 = 10^{6 \cdot 10^{15}}$. Выберем:
$$k_{\mathrm{fact}} = 1{,}2 \cdot 10^{16}, \quad m_0 = \operatorname{lcm}(1, \dots, k_{\mathrm{fact}}), \quad M = 2 m_0, \quad \rho = 2 \cdot 10^{-13},$$
$$G = 250\,000, \quad \epsilon_{\mathrm{mon}} = 5 \cdot 10^{-6}, \quad \tau_s = 10^{-6}, \quad \eta_{\max} = 0{,}142.$$
По лемме 4.1 имеем $M < 2 \cdot k_{\mathrm{fact}}^8 \cdot 2{,}952^{k_{\mathrm{fact}}} < 10^{5{,}65 \cdot 10^{15}}$, поэтому $N_0 = \frac{n}{2M} > 10^{3{,}5 \cdot 10^{14}}$ и $M \le 0{,}002 n$ с колоссальным запасом (применима лемма 3.2(3), дающая $\mathbb{P}(\neg \mathcal{E}_{\mathrm{size}}) < 10^{-100}$ и $\mathbb{E}[(g_{I, J})_+] < 7{,}5$).

Проверяем условие односторонней обрезки (лемма 2.3(в)): $H_0 = \lceil 4G/\epsilon_{\mathrm{mon}} \rceil = 2 \cdot 10^{11} > 10^8 + 1$, $C_{\mathrm{trim}} = 1 + \lceil 4/\epsilon_{\mathrm{mon}} \rceil = 800\,001$, $m_{\mathrm{trim}} \le \lceil 2{,}001 / \rho \rceil = 1{,}0005 \cdot 10^{13}$, откуда
$$\log_{10}\bigl(H_0 C_{\mathrm{trim}}^{m_{\mathrm{trim}}}\bigr) < 5{,}91 \cdot 10^{13} \ll 3{,}5 \cdot 10^{14} - 13 < \log_{10}(\rho N_0).$$
Условие выполнено; к тому же все выбранные шаги $h \in [H_0, \rho N_0]$ удовлетворяют $h - 1 \ge 10^8$, поэтому к обеим суммам $\mathcal{A}_h$ и $\mathcal{A}^+_h$ в (4.2)–(4.3) применима усреднённая оценка (4.9) леммы 4.4. При усреднении по $I$ (для нижней и верхней сторон при фиксированном $j$) и по $J$ (для левой и правой сторон при фиксированном $i$) каждая из 4 сторон даёт вклад гладкости не более $(1 + \frac{1}{2}) \cdot 4 \delta_A^{\mathrm{avg}} \cdot 2 = 12 \delta_A^{\mathrm{avg}}$; итого по 4 сторонам:
$$\mathbb{E}_{I, J}[\widetilde\eta_{I, J}] \le 48 \delta_A^{\mathrm{avg}} + 16\epsilon_{\mathrm{mon}} + 8\rho + 10^{-9} < 2{,}192 \cdot 10^{-3}.$$
Оцениваем $\Phi(i, j)$ в (3.9) по трём случаям:
1. $(i, j) \notin \mathcal{E}_{\mathrm{size}}$: вклад $\le 10 \cdot 10^{-100} < 10^{-99}$.
2. $(i, j) \in \mathcal{E}_{\mathrm{size}}, \, g_{i, j} > G$: по (4.6) и лемме 3.2(3) вклад не превосходит $2{,}355 \cdot \frac{7{,}5}{G} < 7{,}07 \cdot 10^{-5}$.
3. $(i, j) \in \mathcal{G}_0$: по (4.5) леммы 4.3 имеем $\Phi(i, j) \le \frac{1}{48}(\tilde s_K^2 + \tilde d_L^2) + 18{,}35\,\widetilde\eta_{i, j} + 10^{-7}$.

Суммируя в (3.9):
$$\operatorname{Var}(X + Y) + \operatorname{Var}(Y - X) \le \frac{1}{24} + 18{,}35 \cdot 2{,}192 \cdot 10^{-3} + 7{,}07 \cdot 10^{-5} + 10^{-6} < 0{,}08197 < 0{,}08333 < 2\operatorname{Var}(X) + 2\operatorname{Var}(Y).$$
Противоречие (запас $> 0{,}00136$) завершает доказательство теоремы 4.5. $\blacksquare$

| Этап | $k_{\mathrm{fact}}$ | Множитель гладкости в $\mathbb{E}[\widetilde\eta]$ | $C_{\mathrm{tot}}$ | Оценка $\operatorname{lcm}$ | Явный порог $N_1$ |
|---|---:|---:|---:|---|---:|
| Шаг 3 (теорема 3.4) | $5 \cdot 10^{19}$ | $88\,\delta_A$ | $71{,}81$ | $4^{1{,}0001 m}$ | $10^{4 \cdot 10^{19}}$ |
| **Шаг 4 (теорема 4.5)** | **$1{,}2 \cdot 10^{16}$** | **$48\,\delta_A^{\mathrm{avg}}$** | **$18{,}35$** | **$m^8 \cdot 2{,}952^m$** | **$10^{6 \cdot 10^{15}}$** |
