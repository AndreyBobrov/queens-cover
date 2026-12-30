import Granica.Porog.Osnova4
import Granica.Porog.Polovina

/-!
# Лемма 16', пункты 1 и 2: запас пары классов по модулю m и пустые классы

`summa_zapasov`: двойная сумма запасов. `lemma_zapas_klassov`: запас неотрицателен и для пустых
классов. `lemma_pustye_klassy`: пустых классов мало, а при m² < k-1 их нет.
Середина доказательства говорит только о размерах классов (`Razmery`), без самих множеств.
-/

namespace Granica.Porog

open Finset

/-! ## Остатки и суммы по классам -/

private lemma ost_mem (x : ℤ) {m : ℤ} (hm : 1 ≤ m) : x % m ∈ Ico 0 m :=
  mem_Ico.2 ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩

private lemma ost_svoy {x m : ℤ} (h : x ∈ Ico 0 m) : x % m = x :=
  Int.emod_eq_of_lt (mem_Ico.1 h).1 (mem_Ico.1 h).2

private lemma ost_ravny {x y m : ℤ} (h : m ∣ x - y) : x % m = y % m :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)

private lemma ost_minus (c i m : ℤ) : (c - 2 * i) % m = (c + 2 * ((0 - i) % m)) % m := by
  refine ost_ravny ⟨2 * ((0 - i) / m), ?_⟩
  rw [Int.emod_def]; ring

/-- Сумма размеров классов равна размеру множества. -/
lemma summa_klassov (A : Finset ℤ) {m : ℤ} (hm : 1 ≤ m) :
    ∑ r ∈ Ico 0 m, ((klass A m r).card : ℤ) = A.card := by
  rw [card_eq_sum_card_fiberwise (s := A) (f := (· % m)) (t := Ico 0 m)]
  · push_cast; rfl
  · intro x _
    exact ost_mem x hm

/-- Сдвиг остатков переставляет их. -/
lemma ostatki_sdvig (f : ℤ → ℤ) (c : ℤ) {m : ℤ} (hm : 1 ≤ m) :
    ∑ t ∈ Ico 0 m, f ((c + t) % m) = ∑ t ∈ Ico 0 m, f t := by
  refine sum_nbij' (fun t => (c + t) % m) (fun t => (t - c) % m) (fun t _ => ost_mem _ hm)
    (fun t _ => ost_mem _ hm) ?_ ?_ (fun t _ => rfl)
  · intro t ht
    simp [ost_svoy ht]
  · intro t ht
    simp [ost_svoy ht]

/-- Отражение остатков тоже. -/
lemma ostatki_otrazh (f : ℤ → ℤ) (c : ℤ) {m : ℤ} (hm : 1 ≤ m) :
    ∑ t ∈ Ico 0 m, f ((c - t) % m) = ∑ t ∈ Ico 0 m, f t := by
  refine sum_nbij' (fun t => (c - t) % m) (fun t => (c - t) % m) (fun t _ => ost_mem _ hm)
    (fun t _ => ost_mem _ hm) ?_ ?_ (fun t _ => rfl)
  · intro t ht
    simp [ost_svoy ht]
  · intro t ht
    simp [ost_svoy ht]

private lemma summa_edinits (c : ℤ) {m : ℤ} (hm : 1 ≤ m) : ∑ _t ∈ Ico 0 m, c = m * c := by
  rw [sum_const, Int.card_Ico, nsmul_eq_mul, sub_zero, Int.toNat_of_nonneg (by omega)]

/-- Сумма запасов по `t` при постоянном `r`. -/
lemma summa_zapasov_stroka (A B S D : Finset ℤ) (r : ℤ) {m : ℤ} (hm : 1 ≤ m) :
    ∑ t ∈ Ico 0 m, zapasKlassov A B S D m r t
      = S.card + D.card + 2 * m - m * (klass A m r).card - B.card := by
  unfold zapasKlassov
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [ostatki_sdvig (fun x => ((klass S m x).card : ℤ)) r hm,
    show ∑ t ∈ Ico 0 m, ((klass D m ((t - r) % m)).card : ℤ) = D.card by
      rw [← summa_klassov D hm, ← ostatki_sdvig (fun x => ((klass D m x).card : ℤ)) (-r) hm]
      exact sum_congr rfl fun t _ => by rw [show t - r = -r + t by ring],
    summa_klassov S hm, summa_klassov B hm, summa_edinits _ hm, summa_edinits _ hm]
  ring

/-- Сумма запасов по `r` при постоянном `t`. -/
lemma summa_zapasov_stolbets (A B S D : Finset ℤ) (t : ℤ) {m : ℤ} (hm : 1 ≤ m) :
    ∑ r ∈ Ico 0 m, zapasKlassov A B S D m r t
      = S.card + D.card + 2 * m - m * (klass B m t).card - A.card := by
  unfold zapasKlassov
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [ostatki_otrazh (fun x => ((klass D m x).card : ℤ)) t hm,
    show ∑ r ∈ Ico 0 m, ((klass S m ((r + t) % m)).card : ℤ) = S.card by
      rw [← summa_klassov S hm, ← ostatki_sdvig (fun x => ((klass S m x).card : ℤ)) t hm]
      exact sum_congr rfl fun r _ => by rw [add_comm],
    summa_klassov D hm, summa_klassov A hm, summa_edinits _ hm, summa_edinits _ hm]
  ring

/-- Сумма запасов по всем парам классов. -/
theorem summa_zapasov : SummaZapasov := by
  intro A B S D m hm
  simp only [summa_zapasov_stroka A B S D _ hm]
  rw [sum_sub_distrib, sum_sub_distrib, summa_edinits _ hm, summa_edinits _ hm, ← mul_sum,
    summa_klassov A hm]
  unfold zapas
  ring

/-! ## Накрытие классов -/

/-- Классы накрыты классами. -/
lemma nakryto_klassy {A B S D : Finset ℤ} (h : Nakryto A B S D) (m r t : ℤ) :
    Nakryto (klass A m r) (klass B m t) (klass S m ((r + t) % m)) (klass D m ((t - r) % m)) := by
  intro x hx y hy
  obtain ⟨hx', rfl⟩ := mem_filter.1 hx
  obtain ⟨hy', rfl⟩ := mem_filter.1 hy
  rcases h x hx' y hy' with h | h
  · exact Or.inl (mem_filter.2 ⟨h, by simp⟩)
  · exact Or.inr (mem_filter.2 ⟨h, by simp⟩)

/-- У непустого множества есть края. -/
lemma kraya_est {A : Finset ℤ} (h : A.Nonempty) : Kraya A (A.min' h) (A.max' h) :=
  ⟨A.min'_mem h, A.max'_mem h, fun x hx => ⟨A.min'_le x hx, A.le_max' x hx⟩⟩

/-- Запас непустых классов неотрицателен. -/
lemma zapas_nepustyh {A B S D : Finset ℤ} (h : Nakryto A B S D) {m r t : ℤ}
    (ha : (klass A m r).Nonempty) (hb : (klass B m t).Nonempty) :
    0 ≤ zapasKlassov A B S D m r t := by
  have h1 := zapas_neotr (nakryto_klassy h m r t) (kraya_est ha) (kraya_est hb)
  unfold zapasKlassov
  omega

/-! ## Каждый второй класс -/

/-- Сумма классов через один: сколько раз встречается каждое число. -/
private lemma summa_cherez_schet (S : Finset ℤ) (l m : ℤ) :
    ∑ i ∈ Ico 0 m, (klass S m ((l + 2 * i) % m)).card
      = ∑ s ∈ S, ((Ico 0 m).filter fun i => s % m = (l + 2 * i) % m).card := by
  simp only [klass, card_filter]
  exact sum_comm

/-- При чётном модуле число встречается не больше двух раз, и только если чётность та. -/
private lemma vstrechi_chet (s l h : ℤ) :
    ((Ico 0 (2 * h)).filter fun i => s % (2 * h) = (l + 2 * i) % (2 * h)).card
      ≤ if s % 2 = l % 2 then 2 else 0 := by
  have hd : ∀ i, s % (2 * h) = (l + 2 * i) % (2 * h) → ∃ q, s - l = 2 * i + 2 * (h * q) := by
    intro i hi
    obtain ⟨q, hq⟩ := Int.ModEq.dvd (show l + 2 * i ≡ s [ZMOD 2 * h] from hi.symm)
    exact ⟨q, by linarith [mul_assoc 2 h q]⟩
  split_ifs with hp
  · refine (card_le_card (t := {((s - l) / 2) % h, ((s - l) / 2) % h + h}) ?_).trans card_le_two
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.1 hi
    obtain ⟨q, hq⟩ := hd i he
    have h0 := mem_Ico.1 hi
    have h1 : (s - l) / 2 = i + h * q := by omega
    rw [h1, Int.add_mul_emod_self_left]
    simp only [mem_insert, mem_singleton]
    by_cases h2 : i < h
    · left; rw [Int.emod_eq_of_lt h0.1 h2]
    · right
      rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; ring
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro i _ he
    obtain ⟨q, hq⟩ := hd i he
    omega

/-- При нечётном модуле число встречается не больше раза. -/
private lemma vstrechi_nechet (s l h : ℤ) :
    ((Ico 0 (2 * h + 1)).filter fun i => s % (2 * h + 1) = (l + 2 * i) % (2 * h + 1)).card ≤ 1 := by
  refine card_le_one.2 fun i hi j hj => ?_
  obtain ⟨hi, he⟩ := mem_filter.1 hi
  obtain ⟨hj, hf⟩ := mem_filter.1 hj
  obtain ⟨q, hq⟩ := Int.ModEq.dvd (he.symm.trans hf : (l + 2 * i) ≡ (l + 2 * j) [ZMOD _])
  have h0 : (2 * h + 1) * q = 2 * (h * q) + q := by ring
  obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p := ⟨q / 2, by omega⟩
  have h1 : (2 * h + 1) ∣ i - j := ⟨-p, by linarith⟩
  rw [← ost_svoy hi, ← ost_svoy hj, ost_ravny h1]

/-- Если в каждой чётности не больше `c` чисел, то сумма классов через один не больше `2c`. -/
private lemma summa_cherez (S : Finset ℤ) (c : ℕ) (hS : ∀ r : ℤ, (S.filter (· % 2 = r)).card ≤ c)
    (l : ℤ) {m : ℤ} (hm : 1 ≤ m) :
    ∑ i ∈ Ico 0 m, ((klass S m ((l + 2 * i) % m)).card : ℤ) ≤ 2 * c := by
  have key : ∑ i ∈ Ico 0 m, (klass S m ((l + 2 * i) % m)).card ≤ 2 * c := by
    rw [summa_cherez_schet]
    rcases Int.even_or_odd' m with ⟨h, rfl | rfl⟩
    · refine (sum_le_sum fun s _ => vstrechi_chet s l h).trans ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      have := hS (l % 2)
      omega
    · refine (sum_le_sum fun s _ => vstrechi_nechet s l h).trans ?_
      have h0 := hS 0
      have h1 := hS 1
      have h2 : S ⊆ S.filter (· % 2 = 0) ∪ S.filter (· % 2 = 1) := by
        intro x hx
        rcases Int.emod_two_eq_zero_or_one x with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      rw [sum_const, smul_eq_mul]
      omega
  exact_mod_cast key

/-! ## Размеры классов без самих множеств -/

/-- Единица, если класс пуст. -/
private def pust (f : ℤ → ℤ) (r : ℤ) : ℤ := if f r = 0 then 1 else 0

/-- Всё, что нужно знать о размерах классов `a`, `b`, `s`, `d` по модулю `m`. -/
private structure Razmery (m k : ℤ) (a b s d : ℤ → ℤ) : Prop where
  hm : 1 ≤ m
  a0 : ∀ r, 0 ≤ a r
  b0 : ∀ r, 0 ≤ b r
  s0 : ∀ r, 0 ≤ s r
  d0 : ∀ r, 0 ≤ d r
  para : ∀ r ∈ Ico 0 m, ∀ t ∈ Ico 0 m, a r ≠ 0 → b t ≠ 0 →
    a r + b t ≤ s ((r + t) % m) + d ((t - r) % m) + 2
  sa : 2 * k ≤ ∑ r ∈ Ico 0 m, a r
  sb : 2 * k ≤ ∑ r ∈ Ico 0 m, b r
  ss : ∑ r ∈ Ico 0 m, s r ≤ 2 * k + 1
  sd : ∑ r ∈ Ico 0 m, d r ≤ 2 * k + 1
  ea : 8 * ∑ r ∈ Ico 0 m, pust a r ≤ m
  eb : 8 * ∑ r ∈ Ico 0 m, pust b r ≤ m
  cs : ∀ l, ∑ i ∈ Ico 0 m, s ((l + 2 * i) % m) ≤ 2 * k + 4
  cd : ∀ l, ∑ i ∈ Ico 0 m, d ((l + 2 * i) % m) ≤ 2 * k + 4

section Schet

variable {m k : ℤ} {a b s d : ℤ → ℤ}

/-- Столбцы и строки можно поменять местами: суммы те же, разности меняют знак. -/
private lemma Razmery.obmen (h : Razmery m k a b s d) :
    Razmery m k b a s (fun l => d ((0 - l) % m)) where
  hm := h.hm
  a0 := h.b0
  b0 := h.a0
  s0 := h.s0
  d0 := fun _ => h.d0 _
  para := by
    intro r hr t ht h1 h2
    have h3 := h.para t ht r hr h2 h1
    have h4 : (0 - (t - r) % m) % m = (r - t) % m := by
      rw [Int.sub_emod_emod]; congr 1; ring
    rw [add_comm t r] at h3
    show _ ≤ s _ + d _ + 2
    rw [h4]
    linarith
  sa := h.sb
  sb := h.sa
  ss := h.ss
  sd := by rw [ostatki_otrazh d 0 h.hm]; exact h.sd
  ea := h.eb
  eb := h.ea
  cs := h.cs
  cd := by
    intro l
    have h1 : ∀ i, (0 - (l + 2 * i) % m) % m = (-l + 2 * ((0 - i) % m)) % m := by
      intro i
      rw [← ost_minus, Int.sub_emod_emod]
      congr 1; ring
    simp only [h1]
    rw [ostatki_otrazh (fun x => d ((-l + 2 * x) % m)) 0 h.hm]
    exact h.cd _

/-- Верхняя оценка непустой строки: `7m·b ≤ 16k + 16 + 14m`. -/
private lemma Razmery.verh (h : Razmery m k a b s d) {t : ℤ} (ht : t ∈ Ico 0 m) :
    7 * m * b t ≤ 16 * k + 16 + 14 * m := by
  have hm := h.hm
  have hk : 0 ≤ 2 * k + 1 := (sum_nonneg fun r _ => h.s0 r).trans h.ss
  by_cases hb : b t = 0
  · rw [hb]; linarith
  have h1 : ∀ i ∈ Ico 0 m, (b t - 2) * (1 - pust a i) + a i
      ≤ s ((t + i) % m) + d ((t - i) % m) := by
    intro i hi
    by_cases ha : a i = 0
    · have := h.s0 ((t + i) % m)
      have := h.d0 ((t - i) % m)
      simp only [pust, ha, ite_true]
      linarith
    · have := h.para i hi t ht ha hb
      rw [add_comm i t] at this
      simp only [pust, ha, ite_false]
      linarith
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, summa_edinits _ hm,
    ostatki_sdvig s t hm, ostatki_otrazh d t hm] at h2
  have h3 := h.sa
  have h4 := h.ss
  have h5 := h.sd
  have h6 := h.ea
  have h7 := h.b0 t
  generalize ∑ r ∈ Ico 0 m, pust a r = e at *
  have h8 : (b t - 2) * (m * 1 - e) ≤ 2 * k + 2 := by linarith
  clear h2 h1 h3 h4 h5
  by_cases h9 : b t ≤ 2
  · nlinarith
  · nlinarith

/-- Сумма по парам `(i, f i)`: чужие `a`, `b` там, где класс пуст, стоят не больше `M`. -/
private lemma summa_par (hm : 1 ≤ m) (a0 : ∀ r, 0 ≤ a r) (b0 : ∀ r, 0 ≤ b r)
    {M c : ℤ} (hc : 0 ≤ c) (haM : ∀ r ∈ Ico 0 m, a r ≤ M) (hbM : ∀ r ∈ Ico 0 m, b r ≤ M)
    (f : ℤ → ℤ) (hf : ∀ i, f i ∈ Ico 0 m) (g : ℤ → ℤ) (g0 : ∀ i, 0 ≤ g i)
    (hp : ∀ i ∈ Ico 0 m, a i ≠ 0 → b (f i) ≠ 0 → a i + b (f i) ≤ g i + c + 2) :
    ∑ i ∈ Ico 0 m, a i + ∑ i ∈ Ico 0 m, b (f i) ≤ ∑ i ∈ Ico 0 m, g i + m * (c + 2)
      + (∑ i ∈ Ico 0 m, pust a i + ∑ i ∈ Ico 0 m, pust b (f i)) * M := by
  rw [← sum_add_distrib, ← sum_add_distrib, sum_mul, ← summa_edinits (c + 2) hm,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h1 := haM i hi
  have h2 := hbM _ (hf i)
  have h3 := g0 i
  have h4 := a0 i
  have h5 := b0 (f i)
  by_cases ha : a i = 0 <;> by_cases hb : b (f i) = 0
  · simp only [pust, ha, hb, ite_true]; linarith
  · simp only [pust, ha, hb, ite_true, ite_false]; linarith
  · simp only [pust, ha, hb, ite_true, ite_false]; linarith
  · have := hp i hi ha hb
    simp only [pust, ha, hb, ite_false]; linarith

/-- Нижняя оценка любого класса разностей. -/
private lemma Razmery.niz_d (h : Razmery m k a b s d) {M : ℤ} (haM : ∀ r ∈ Ico 0 m, a r ≤ M)
    (hbM : ∀ r ∈ Ico 0 m, b r ≤ M) {l : ℤ} (hl : l ∈ Ico 0 m) :
    4 * k ≤ 2 * k + 4 + m * (d l + 2)
      + (∑ i ∈ Ico 0 m, pust a i + ∑ i ∈ Ico 0 m, pust b i) * M := by
  have h1 := summa_par h.hm h.a0 h.b0 (h.d0 l) haM hbM (fun i => (l + i) % m)
    (fun i => ost_mem _ h.hm) (fun i => s ((l + 2 * i) % m)) (fun i => h.s0 _) (by
      intro i hi ha hb
      have h2 := h.para i hi _ (ost_mem _ h.hm) ha hb
      have h3 : (i + (l + i) % m) % m = (l + 2 * i) % m := by
        rw [Int.add_emod_emod]; congr 1; ring
      have h4 : ((l + i) % m - i) % m = l := by simp [ost_svoy hl]
      rwa [h3, h4] at h2)
  rw [ostatki_sdvig b l h.hm, ostatki_sdvig (pust b) l h.hm] at h1
  have h2 := h.sa
  have h3 := h.sb
  have h4 := h.cs l
  linarith

/-- Нижняя оценка любого класса сумм. -/
private lemma Razmery.niz_s (h : Razmery m k a b s d) {M : ℤ} (haM : ∀ r ∈ Ico 0 m, a r ≤ M)
    (hbM : ∀ r ∈ Ico 0 m, b r ≤ M) {l : ℤ} (hl : l ∈ Ico 0 m) :
    4 * k ≤ 2 * k + 4 + m * (s l + 2)
      + (∑ i ∈ Ico 0 m, pust a i + ∑ i ∈ Ico 0 m, pust b i) * M := by
  have h1 := summa_par h.hm h.a0 h.b0 (h.s0 l) haM hbM (fun i => (l - i) % m)
    (fun i => ost_mem _ h.hm) (fun i => d ((l + 2 * ((0 - i) % m)) % m)) (fun i => h.d0 _) (by
      intro i hi ha hb
      have h2 := h.para i hi _ (ost_mem _ h.hm) ha hb
      have h3 : ((l - i) % m - i) % m = (l + 2 * ((0 - i) % m)) % m := by
        rw [← ost_minus, Int.emod_sub_emod]; congr 1; ring
      have h4 : (i + (l - i) % m) % m = l := by simp [ost_svoy hl]
      rw [h3, h4] at h2
      linarith)
  rw [ostatki_otrazh b l h.hm, ostatki_otrazh (pust b) l h.hm,
    ostatki_otrazh (fun x => d ((l + 2 * x) % m)) 0 h.hm] at h1
  have h2 := h.sa
  have h3 := h.sb
  have h4 := h.cd l
  linarith

/-- Нижняя оценка в числах: `28m·s ≥ 40k - 128 - 70m`, так же для `d`. -/
private lemma Razmery.niz (h : Razmery m k a b s d) {l : ℤ} (hl : l ∈ Ico 0 m) :
    40 * k ≤ 28 * m * s l + 128 + 70 * m ∧ 40 * k ≤ 28 * m * d l + 128 + 70 * m := by
  have hm := h.hm
  have hM : 7 * m * ((16 * k + 16 + 14 * m) / (7 * m)) ≤ 16 * k + 16 + 14 * m :=
    Int.mul_ediv_self_le (by omega)
  have hbM : ∀ r ∈ Ico 0 m, b r ≤ (16 * k + 16 + 14 * m) / (7 * m) := fun r hr =>
    (Int.le_ediv_iff_mul_le (by omega)).2 (by linarith [h.verh hr])
  have haM : ∀ r ∈ Ico 0 m, a r ≤ (16 * k + 16 + 14 * m) / (7 * m) := fun r hr =>
    (Int.le_ediv_iff_mul_le (by omega)).2 (by linarith [h.obmen.verh hr])
  have h0 : 0 ≤ (16 * k + 16 + 14 * m) / (7 * m) := (h.b0 l).trans (hbM l hl)
  have h1 := h.niz_s haM hbM hl
  have h2 := h.niz_d haM hbM hl
  have h4 := h.ea
  have h5 := h.eb
  generalize (16 * k + 16 + 14 * m) / (7 * m) = M at *
  generalize ∑ i ∈ Ico 0 m, pust a i = e at *
  generalize ∑ i ∈ Ico 0 m, pust b i = e' at *
  have h6 : 4 * (e + e') * M ≤ m * M := mul_le_mul_of_nonneg_right (by linarith) h0
  constructor <;> linarith

/-- Из `k ≥ 15000` и `500m ≤ 4k+1`: класс строк не больше суммы любых двух классов диагоналей. -/
private lemma Razmery.dve (h : Razmery m k a b s d) (hk : 15000 ≤ k) (hmk : 500 * m ≤ 4 * k + 1)
    {t l l' : ℤ} (ht : t ∈ Ico 0 m) (hl : l ∈ Ico 0 m) (hl' : l' ∈ Ico 0 m) :
    b t ≤ s l + d l' + 2 := by
  have hm := h.hm
  have h1 := (h.niz hl).1
  have h2 := (h.niz hl').2
  have h3 := h.verh ht
  have h7 : 0 < m * (s l + d l' + 2 - b t + 1) := by linarith
  have h8 := (mul_pos_iff_of_pos_left (by omega : 0 < m)).1 h7
  omega

/-- Запас неотрицателен для любой пары классов. -/
private lemma Razmery.zapas (h : Razmery m k a b s d) (hk : 15000 ≤ k) (hmk : 500 * m ≤ 4 * k + 1)
    {r t : ℤ} (hr : r ∈ Ico 0 m) (ht : t ∈ Ico 0 m) :
    a r + b t ≤ s ((r + t) % m) + d ((t - r) % m) + 2 := by
  by_cases ha : a r = 0
  · rw [ha, zero_add]
    exact h.dve hk hmk ht (ost_mem _ h.hm) (ost_mem _ h.hm)
  by_cases hb : b t = 0
  · have h1 := h.obmen.dve hk hmk hr (ost_mem (r + t) h.hm) (ost_mem (r - t) h.hm)
    have h2 : (0 - (r - t) % m) % m = (t - r) % m := by
      rw [Int.sub_emod_emod]; congr 1; ring
    rw [h2] at h1
    linarith
  · exact h.para r hr t ht ha hb

end Schet

/-! ## Нарушитель -/

private lemma pustyh_summa (A : Finset ℤ) (m : ℤ) :
    (pustyhKlassov A m : ℤ) = ∑ r ∈ Ico 0 m, pust (fun r => ((klass A m r).card : ℤ)) r := by
  unfold pustyhKlassov pust
  rw [natCast_card_filter]
  exact sum_congr rfl fun r _ => by simp

/-- Размеры классов нарушителя подходят под `Razmery`. -/
private lemma razmery_linii {k : ℕ} {A B S D : Finset ℤ} (h : Linii k A B S D) {m : ℤ} (hm : 1 ≤ m)
    (ha : 8 * (pustyhKlassov A m : ℤ) ≤ m) (hb : 8 * (pustyhKlassov B m : ℤ) ≤ m) :
    Razmery m k (fun r => (klass A m r).card) (fun r => (klass B m r).card)
      (fun r => (klass S m r).card) (fun r => (klass D m r).card) where
  hm := hm
  a0 := fun _ => Int.natCast_nonneg _
  b0 := fun _ => Int.natCast_nonneg _
  s0 := fun _ => Int.natCast_nonneg _
  d0 := fun _ => Int.natCast_nonneg _
  para := by
    intro r _ t _ h1 h2
    have h3 := zapas_nepustyh h.nakryto (m := m) (r := r) (t := t)
      (card_pos.1 (by omega)) (card_pos.1 (by omega))
    unfold zapasKlassov at h3
    linarith
  sa := by rw [summa_klassov A hm]; exact_mod_cast h.razA
  sb := by rw [summa_klassov B hm]; exact_mod_cast h.razB
  ss := by rw [summa_klassov S hm]; exact_mod_cast h.razS
  sd := by rw [summa_klassov D hm]; exact_mod_cast h.razD
  ea := by rw [← pustyh_summa]; exact ha
  eb := by rw [← pustyh_summa]; exact hb
  cs := by
    intro l
    have := summa_cherez S (k + 2) h.chetS l hm
    push_cast at this
    linarith
  cd := by
    intro l
    have := summa_cherez D (k + 2) h.chetD l hm
    push_cast at this
    linarith

/-- Верхние оценки классов: `|A_r|, |B_r| ≤ (16k+16)/(7m) + 2`, если пустых не больше `m/8`. -/
lemma klassy_verh {k : ℕ} {A B S D : Finset ℤ} (h : Linii k A B S D) {m r : ℤ} (hm : 1 ≤ m)
    (ha : 8 * (pustyhKlassov A m : ℤ) ≤ m) (hb : 8 * (pustyhKlassov B m : ℤ) ≤ m)
    (hr : r ∈ Ico 0 m) :
    7 * m * (klass A m r).card ≤ 16 * k + 16 + 14 * m ∧
    7 * m * (klass B m r).card ≤ 16 * k + 16 + 14 * m :=
  ⟨(razmery_linii h hm ha hb).obmen.verh hr, (razmery_linii h hm ha hb).verh hr⟩

/-- Нижние оценки классов: `|S_l|, |D_l| ≥ (10k-32)/(7m) - 5/2`, если пустых не больше `m/8`. -/
lemma klassy_niz {k : ℕ} {A B S D : Finset ℤ} (h : Linii k A B S D) {m l : ℤ} (hm : 1 ≤ m)
    (ha : 8 * (pustyhKlassov A m : ℤ) ≤ m) (hb : 8 * (pustyhKlassov B m : ℤ) ≤ m)
    (hl : l ∈ Ico 0 m) :
    40 * k ≤ 28 * m * (klass S m l).card + 128 + 70 * m ∧
    40 * k ≤ 28 * m * (klass D m l).card + 128 + 70 * m :=
  (razmery_linii h hm ha hb).niz hl

/-- Лемма 16', пункт 1. -/
theorem lemma_zapas_klassov (h1 : Svedenie2) (h2 : LemmaRavnomernost) : LemmaZapasKlassov := by
  intro k C m r t hk hC hm hmk hr hr' ht ht'
  have hL := h1 k C (by omega) hC.1 hC.2.1 hC.2.2
  obtain ⟨ha, hb⟩ := h2 k C m hk hC hm hmk
  have h3 := (razmery_linii hL hm ha hb).zapas (by exact_mod_cast hk) hmk
    (mem_Ico.2 ⟨hr, hr'⟩) (mem_Ico.2 ⟨ht, ht'⟩)
  unfold zapasKlassov
  linarith

/-! ## Пустых классов мало -/

/-- Если `e` строк таблицы с неотрицательными числами дают хотя бы `c` каждая, то `e·c` не больше
суммы всей таблицы. -/
private lemma pustye_schet (A : Finset ℤ) (m c : ℤ) (f : ℤ → ℤ) (h0 : ∀ r ∈ Ico 0 m, 0 ≤ f r)
    (h1 : ∀ r ∈ Ico 0 m, klass A m r = ∅ → c ≤ f r) :
    (pustyhKlassov A m : ℤ) * c ≤ ∑ r ∈ Ico 0 m, f r := by
  unfold pustyhKlassov
  rw [natCast_card_filter, sum_mul]
  refine sum_le_sum fun r hr => ?_
  split_ifs with h
  · rw [one_mul]; exact h1 r hr h
  · rw [zero_mul]; exact h0 r hr

/-- Оценка числа пустых классов даёт ноль при `m² < k-1`. -/
private lemma pustyh_net {e : ℕ} {k m : ℤ} (hm : 1 ≤ m) (h : (e : ℤ) * (2 * k - 2 + 2 * m)
    ≤ 2 * m ^ 2 + 2 * m) (hk : m ^ 2 < k - 1) : e = 0 := by
  by_contra he
  have h1 : (1 : ℤ) ≤ e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 he
  have h2 : 0 ≤ 2 * k - 2 + 2 * m := by linarith [sq_nonneg m]
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  linarith

/-- Запас нарушителя от 0 до 4. -/
lemma zapas_linii {k : ℕ} {A B S D : Finset ℤ} (h : Linii k A B S D) (hk : 1 ≤ k) :
    0 ≤ zapas A B S D ∧ zapas A B S D ≤ 4 := by
  have h1 := h.razA
  have h2 := h.razB
  have h3 := h.razS
  have h4 := h.razD
  have h5 := zapas_neotr h.nakryto (kraya_est (card_pos.1 (by omega : 0 < A.card)))
    (kraya_est (card_pos.1 (by omega : 0 < B.card)))
  unfold zapas
  omega

/-- Лемма 16', пункт 2. -/
theorem lemma_pustye_klassy (h1 : Svedenie2) (h2 : LemmaZapasKlassov) : LemmaPustyeKlassy := by
  intro k C m hk hC hm hmk
  have hL := h1 k C (by omega) hC.1 hC.2.1 hC.2.2
  have h3 := fun r t => h2 k C m r t hk hC hm hmk
  generalize svobStolbtsy k C = A at *
  generalize svobStroki k C = B at *
  generalize zanSummy k C = S at *
  generalize zanRaznosti C = D at *
  obtain ⟨hz, hz'⟩ := zapas_linii hL (by omega)
  have hA : (2 * k : ℤ) ≤ A.card := by exact_mod_cast hL.razA
  have hB : (2 * k : ℤ) ≤ B.card := by exact_mod_cast hL.razB
  have h4 := summa_zapasov A B S D m hm
  have h5 : m * (zapas A B S D - 2) ≤ m * 2 := mul_le_mul_of_nonneg_left (by linarith) (by omega)
  have hr : ∀ r ∈ Ico 0 m, ∀ t ∈ Ico 0 m, 0 ≤ zapasKlassov A B S D m r t := fun r hr t ht =>
    h3 r t (mem_Ico.1 hr).1 (mem_Ico.1 hr).2 (mem_Ico.1 ht).1 (mem_Ico.1 ht).2
  have h6 : (pustyhKlassov A m : ℤ) * (2 * k - 2 + 2 * m) ≤ 2 * m ^ 2 + 2 * m := by
    refine (pustye_schet A m _ (fun r => ∑ t ∈ Ico 0 m, zapasKlassov A B S D m r t)
      (fun r h => sum_nonneg (hr r h)) ?_).trans (by linarith)
    intro r _ h
    simp only [summa_zapasov_stroka A B S D r hm, h, card_empty]
    unfold zapas at hz
    push_cast
    linarith
  have h7 : (pustyhKlassov B m : ℤ) * (2 * k - 2 + 2 * m) ≤ 2 * m ^ 2 + 2 * m := by
    rw [sum_comm] at h4
    refine (pustye_schet B m _ (fun t => ∑ r ∈ Ico 0 m, zapasKlassov A B S D m r t)
      (fun t h => sum_nonneg fun r h' => hr r h' t h) ?_).trans (by linarith)
    intro t _ h
    simp only [summa_zapasov_stolbets A B S D t hm, h, card_empty]
    unfold zapas at hz
    push_cast
    linarith
  exact ⟨h6, h7, fun h => ⟨pustyh_net hm h6 h, pustyh_net hm h7 h⟩⟩

end Granica.Porog

#print axioms Granica.Porog.summa_zapasov
#print axioms Granica.Porog.lemma_zapas_klassov
#print axioms Granica.Porog.lemma_pustye_klassy
