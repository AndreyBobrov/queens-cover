import Granica.Porog.KrajBez5

/-!
# Три леммы о крайней строке (`poisk16-usileniya/ugol/ITOG3.md`, раздел 1, леммы 10-12)

Всё в отступах от угла, как в `UgolReshetka.lean`: `S`, `T` отступы свободных столбцов и строк, `P`, `Q` отступы занятых сумм
и разностей, W, H ширина и высота. На крайней строке у столбца x занята разность, если -x ∈ Q, и сумма, если x ∈ P.
Верхние строки нужны только как условия, их потери не считаются.

* `lemma10`: точное равенство: разности левее x минус суммы правее x почти не растут слева направо;
* `lemma11`, `ryad_raznostej`: длинный ряд разностей, перед которым пропуск, стоит столько потерь, сколько строк на первой
  половине его длины;
* `dve_summy`, `tsepochka`, `progressiya` (лемма 12): две чистые суммы порождают общую прогрессию свободных столбцов и строк;
  `gryaznyh_malo`: нечистых сумм у угла не больше восьми.
-/

namespace Granica.Porog

open Finset

/-- Накрытие с углом в (0, 0) и запасом не больше 4. -/
structure Ugol0 (S T P Q : Finset ℤ) (W H : ℤ) : Prop where
  nak : Nakryto S T P Q
  kS : Kraya S 0 W
  kT : Kraya T 0 H
  w0 : 0 < W
  h0 : 0 < H
  zap : zapas S T P Q ≤ 4

/-- Потери крайней строки не больше восьми. -/
private lemma str0 {S T P Q : Finset ℤ} {W H : ℤ} (h : Ugol0 S T P Q W H) : potStr S P Q 0 W 0 ≤ 8 := by
  have h1 := potStr_niz lemma_poteri_kraya h.nak h.kS h.kT h.w0 h.h0
  have h2 := h.zap
  omega

/-! ## Лемма 10 -/

/-- Ф_y(x) = (число разностей на местах [x-y, x)) - (число сумм на местах [x, x+y)) крайней строки. -/
def fi (P Q : Finset ℤ) (y x : ℤ) : ℤ := ∑ z ∈ Ico (x - y) x, ind Q (-z) - ∑ z ∈ Ico x (x + y), ind P z

/-- Окно, сдвинутое на один. -/
private lemma okno_sdvig (g : ℤ → ℤ) {u v : ℤ} (h : u ≤ v) : ∑ z ∈ Ico (u + 1) (v + 1), g z = ∑ z ∈ Ico u v, g z + g v - g u := by
  have h1 : Ico u (v + 1) = insert v (Ico u v) := by ext z; simp only [mem_insert, mem_Ico]; omega
  have h2 : Ico u (v + 1) = insert u (Ico (u + 1) (v + 1)) := by ext z; simp only [mem_insert, mem_Ico]; omega
  have h3 : ∑ z ∈ insert v (Ico u v), g z = ∑ z ∈ insert u (Ico (u + 1) (v + 1)), g z := by rw [← h1, h2]
  rw [sum_insert (by simp), sum_insert (by simp)] at h3
  linarith

/-- **Лемма 10.** Ф_y(v) - Ф_y(u) = (потери крайней строки на [u, v)) - (потери строки y на [u, v)). Верно для любых множеств. -/
theorem lemma10 (S P Q : Finset ℤ) {y u v : ℤ} (hy : 0 ≤ y) (huv : u ≤ v) :
    fi P Q y v - fi P Q y u = ∑ x ∈ Ico u v, otkl S P Q 0 x - ∑ x ∈ Ico u v, otkl S P Q y x := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, v = u + n := ⟨(v - u).toNat, by omega⟩
  clear huv
  induction n with
  | zero => simp
  | succ n ih =>
    have huv : u ≤ u + n := by omega
    rw [show u + ((n + 1 : ℕ) : ℤ) = u + n + 1 by push_cast; ring]
    generalize u + (n : ℤ) = v at *
    have e1 : ∀ g : ℤ → ℤ, ∑ x ∈ Ico u (v + 1), g x = ∑ x ∈ Ico u v, g x + g v := fun g => by
      have : Ico u (v + 1) = insert v (Ico u v) := by ext z; simp only [mem_insert, mem_Ico]; omega
      rw [this, sum_insert (by simp), add_comm]
    rw [e1, e1]
    have s : fi P Q y (v + 1) - fi P Q y v = otkl S P Q 0 v - otkl S P Q y v := by
      unfold fi otkl
      rw [show v + 1 - y = v - y + 1 by ring, show v + 1 + y = v + y + 1 by ring, okno_sdvig _ (by omega), okno_sdvig _ (by omega),
        add_zero, zero_sub, neg_sub]
      ring
    linarith

/-- Если строка y свободна, то слева направо Ф_y растёт не больше чем на 8. -/
theorem fi_ne_rastet {S T P Q : Finset ℤ} {W H : ℤ} (h : Ugol0 S T P Q W H) {y u v : ℤ} (hy : y ∈ T) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ W + 1) : fi P Q y v ≤ fi P Q y u + 8 := by
  have h1 := lemma10 S P Q (h.kT.mezhdu y hy).1 huv
  have h2 : 0 ≤ ∑ x ∈ Ico u v, otkl S P Q y x := sum_nonneg fun x _ => otkl_ge h.nak hy x
  have h3 : ∑ x ∈ Ico u v, otkl S P Q 0 x ≤ potStr S P Q 0 W 0 :=
    sum_le_sum_of_subset_of_nonneg (fun x hx => by have := mem_Ico.1 hx; exact mem_Icc.2 (by omega)) fun x _ _ =>
      otkl_ge h.nak h.kT.levyj x
  have := str0 h
  omega

/-! ## Лемма 11 -/

/-- **Лемма 11.** Если разность на месте z не занята, то свободных строк y, у которых разность на месте z+y занята, а сумма
на месте z+2y нет, не больше восьми. -/
theorem lemma11 {S T P Q : Finset ℤ} {W H z : ℤ} (h : Ugol0 S T P Q W H) (hz : -z ∉ Q) :
    (T.filter fun y => (0 ≤ z + y ∧ z + y ≤ W) ∧ -(z + y) ∈ Q ∧ z + 2 * y ∉ P).card ≤ 8 := by
  have h1 := mesta_potK (a := 0) (b := W) (m := 1) (r := 0) (y := 0)
    (X := (T.filter fun y => (0 ≤ z + y ∧ z + y ≤ W) ∧ -(z + y) ∈ Q ∧ z + 2 * y ∉ P).image fun y => z + y) h.nak h.kT.levyj
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨_, h2, _⟩ := mem_filter.1 hy
      exact ⟨h2.1, h2.2, one_dvd _⟩) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hy
      refine ⟨fun hE => ?_, Or.inr (by rwa [zero_sub])⟩
      rcases h.nak _ hE y h1 with r | r
      · exact h4 (by rwa [show z + 2 * y = z + y + y by ring])
      · exact hz (by rwa [show -z = y - (z + y) by ring])
  have h2 := potK_le h.nak h.kT.levyj 0 W 1 0
  have h3 := str0 h
  rw [card_image_of_injective _ (add_right_injective z)] at h1
  omega

/-- **Цена ряда разностей.** Разность на месте z не занята, а на местах z+m, z+2m, ..., z+Nm занята, все они на доске. Тогда
свободных строк с отступами, кратными m, от m до Nm/2 не больше восьми: каждая стоит потери крайней строки. Поэтому длинные
ряды разностей начинаются только у левого края. -/
theorem ryad_raznostej {S T P Q : Finset ℤ} {W H z m N : ℤ} (h : Ugol0 S T P Q W H) (hm : 1 ≤ m) (hz : -z ∉ Q) (h0 : 0 ≤ z + m)
    (hW : z + m * N ≤ W) (hr : ∀ i, 1 ≤ i → i ≤ N → -(z + m * i) ∈ Q) :
    (T.filter fun y => 0 < y ∧ m ∣ y ∧ 2 * y ≤ m * N).card ≤ 8 := by
  set A := T.filter fun y => 0 < y ∧ m ∣ y ∧ 2 * y ≤ m * N with hA
  have mA : ∀ y ∈ A, y ∈ T ∧ ∃ i, 1 ≤ i ∧ 2 * i ≤ N ∧ y = m * i := fun y hy => by
    obtain ⟨h1, h2, ⟨i, rfl⟩, h3⟩ := mem_filter.1 hy
    refine ⟨h1, i, ?_, ?_, rfl⟩
    · exact (mul_pos_iff_of_pos_left (show 0 < m by omega)).1 h2
    · exact le_of_mul_le_mul_left (show m * (2 * i) ≤ m * N by linarith) (by omega)
  have mono : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ z + m * i ∧ z + m * i ≤ W := fun i i1 i2 => by
    have h1 : m * 1 ≤ m * i := mul_le_mul_of_nonneg_left i1 (by omega)
    have h2 : m * i ≤ m * N := mul_le_mul_of_nonneg_left i2 (by omega)
    constructor <;> omega
  have s := card_filter_add_card_filter_not (s := A) fun y => z + y ∉ S
  have e := dve_edinitsy h.nak (S := Icc 0 W) (X := (A.filter fun y => z + y ∉ S).image fun y => z + y)
    (Y := (A.filter fun y => ¬ z + y ∉ S).image fun y => z + 2 * y) h.kT.levyj
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨_, i, i1, i2, rfl⟩ := mA y (mem_filter.1 hy).1
      exact mem_Icc.2 (mono i i1 (by omega))) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨_, i, i1, i2, rfl⟩ := mA y (mem_filter.1 hy).1
      have := mono (2 * i) (by omega) i2
      rw [show z + 2 * (m * i) = z + m * (2 * i) by ring]
      exact mem_Icc.2 this) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      obtain ⟨_, i, i1, i2, rfl⟩ := mA y h1
      exact ⟨h2, by rw [zero_sub]; exact hr i i1 (by omega)⟩) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      obtain ⟨h3, i, i1, i2, rfl⟩ := mA y h1
      refine ⟨?_, by rw [zero_sub, show z + 2 * (m * i) = z + m * (2 * i) by ring]; exact hr _ (by omega) i2⟩
      rcases h.nak _ (not_not.1 h2) _ h3 with r | r
      · rwa [show z + 2 * (m * i) + 0 = z + m * i + m * i by ring]
      · exact absurd (by rwa [show -z = m * i - (z + m * i) by ring]) hz
  rw [card_image_of_injective _ (add_right_injective z), card_image_of_injective _ fun x y h => by omega] at e
  have h3 := str0 h
  have : potStr S P Q 0 W 0 = ∑ x ∈ Icc 0 W, otkl S P Q 0 x := rfl
  omega

/-! ## Лемма 12 -/

/-- *Чистая* сумма с отступом s: она занята, столбец s и строка s свободны, разности s и -s не заняты. -/
structure Chistaya (S T P Q : Finset ℤ) (s : ℤ) : Prop where
  summa : s ∈ P
  stolb : s ∈ S
  str : s ∈ T
  rplus : s ∉ Q
  rminus : -s ∉ Q

instance (S T P Q : Finset ℤ) (s : ℤ) : Decidable (Chistaya S T P Q s) :=
  decidable_of_iff (s ∈ P ∧ s ∈ S ∧ s ∈ T ∧ s ∉ Q ∧ -s ∉ Q)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- **Две чистые суммы.** Или p+p' тоже занята, или заняты обе разности p-p' и p'-p. -/
theorem dve_summy {S T P Q : Finset ℤ} {p p' : ℤ} (h : Nakryto S T P Q) (h1 : Chistaya S T P Q p') (h2 : Chistaya S T P Q p) :
    p + p' ∈ P ∨ (p - p' ∈ Q ∧ p' - p ∈ Q) := by
  by_cases hp : p + p' ∈ P
  · exact Or.inl hp
  · exact Or.inr ⟨(h p' h1.stolb p h2.str).resolve_left (by rwa [add_comm]), (h p h2.stolb p' h1.str).resolve_left hp⟩

/-- **Цепочка.** Свободен столбец u или строка u, суммы s и s+u чистые. Тогда занята и сумма s+2u. -/
theorem tsepochka {S T P Q : Finset ℤ} {s u : ℤ} (h : Nakryto S T P Q) (hu : u ∈ S ∨ u ∈ T) (h1 : Chistaya S T P Q s)
    (h2 : Chistaya S T P Q (s + u)) : s + 2 * u ∈ P := by
  rcases hu with hu | hu
  · rcases h u hu _ h2.str with r | r
    · rwa [show s + 2 * u = u + (s + u) by ring]
    · exact absurd (by rwa [show s = s + u - u by ring]) h1.rplus
  · rcases h _ h2.stolb u hu with r | r
    · rwa [show s + 2 * u = s + u + u by ring]
    · exact absurd (by rwa [show -s = u - (s + u) by ring]) h1.rminus

/-- **Лемма 12: общая прогрессия.** p' < p две чистые суммы, p' > 0, и свободен столбец p-p' или строка p-p'. Тогда есть шаг
u = p' или u = p-p', для которого суммы p+u, p+2u, ... заняты одна за другой, пока все предыдущие p, p+u, ... чистые. То есть
прогрессия свободных столбцов и строк p, p+u, p+2u, ..., общая для `S` и `T`, обрывается только на нечистой сумме. -/
theorem progressiya {S T P Q : Finset ℤ} {p p' : ℤ} (h : Nakryto S T P Q) (h0 : 0 < p') (hpp : p' < p) (h1 : Chistaya S T P Q p')
    (h2 : Chistaya S T P Q p) (hu : p - p' ∈ S ∨ p - p' ∈ T) : ∃ u, 0 < u ∧ (u = p' ∨ u = p - p') ∧
      ∀ n : ℕ, (∀ j : ℕ, j ≤ n → Chistaya S T P Q (p + j * u)) → p + (n + 1) * u ∈ P := by
  have dal : ∀ u, (u ∈ S ∨ u ∈ T) → p + u ∈ P → ∀ n : ℕ, (∀ j : ℕ, j ≤ n → Chistaya S T P Q (p + j * u)) → p + (n + 1) * u ∈ P :=
    fun u hu hp n hn => by
      rcases n with _ | n
      · simpa using hp
      · have h3 := hn n (by omega)
        have h4 := hn (n + 1) le_rfl
        push_cast at h4 ⊢
        have := tsepochka h hu h3 (by rwa [show p + n * u + u = p + (n + 1) * u by ring])
        rwa [show p + (n + 1 + 1) * u = p + n * u + 2 * u by ring]
  rcases dve_summy h h1 h2 with r | _
  · exact ⟨p', h0, Or.inl rfl, dal p' (Or.inl h1.stolb) r⟩
  · refine ⟨p - p', by omega, Or.inr rfl, dal _ hu ?_⟩
    have := tsepochka h hu h1 (by rwa [add_sub_cancel])
    rwa [show p + (p - p') = p' + 2 * (p - p') by ring]

/-- **Нечистых сумм мало.** Среди занятых сумм с отступами от 1 до l-1, где l ≤ min(W, H), нечистых не больше восьми, а если занята и
сумма 0, то не больше семи. Каждая стоит потери крайней строки или крайнего столбца. -/
theorem gryaznyh_malo {S T P Q : Finset ℤ} {W H l : ℤ} (h : Ugol0 S T P Q W H) (hl : 0 < l) (hW : l ≤ W) (hH : l ≤ H) :
    (((P.filter fun s => 0 < s ∧ s < l).filter fun s => ¬ Chistaya S T P Q s).card : ℤ) + ind P 0 ≤ 8 := by
  have hp := poteri_ugla_le h.nak h.kS h.kT hl hW hH
  have hz := h.zap
  set A := (P.filter fun s => 0 < s ∧ s < l).filter fun s => ¬ Chistaya S T P Q s with hA
  have mA : ∀ s ∈ A, s ∈ P ∧ 0 < s ∧ s < l ∧ ¬ Chistaya S T P Q s := fun s hs => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hs
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    exact ⟨h3, h4.1, h4.2, h2⟩
  have t0 := h.kT.levyj
  have s0 := h.kS.levyj
  have gS : ∀ x, 0 ≤ potS S P Q x := fun x => by
    have := otkl_ge h.nak t0 x
    unfold otkl at this; unfold potS
    rwa [add_zero, zero_sub] at this
  have gT : ∀ y, 0 ≤ potT T P Q y := fun y => by
    have := fun hy => h.nak 0 s0 y hy
    rw [zero_add, sub_zero] at this
    unfold potT ind
    by_cases e1 : y ∈ P <;> by_cases e2 : y ∈ Q <;> by_cases e3 : y ∈ T <;> simp_all
  -- нечистая сумма стоит потери строки или столбца
  have ed : ∀ s ∈ A, 1 ≤ potS S P Q s + potT T P Q s := fun s hs => by
    obtain ⟨h1, _, _, h4⟩ := mA s hs
    have h5 : ¬ (s ∈ S ∧ s ∈ T ∧ s ∉ Q ∧ -s ∉ Q) := fun h => h4 ⟨h1, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    unfold potS potT ind
    by_cases e1 : s ∈ S <;> by_cases e2 : s ∈ T <;> by_cases e3 : s ∈ Q <;> by_cases e4 : -s ∈ Q <;> simp_all
  have h1 : (A.card : ℤ) ≤ ∑ s ∈ Ico 1 l, (potS S P Q s + potT T P Q s) := by
    have h2 := sum_le_sum ed
    rw [sum_const, nsmul_eq_mul, mul_one] at h2
    refine h2.trans (sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => add_nonneg (gS s) (gT s))
    obtain ⟨_, h3, h4, _⟩ := mA s hs
    exact mem_Ico.2 (by omega)
  have h2 : ∑ s ∈ Ico 1 l, potS S P Q s + potS S P Q 0 ≤ ∑ x ∈ Icc 0 l, potS S P Q x := by
    rw [add_comm, ← sum_insert (by simp)]
    refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => gS s
    rcases mem_insert.1 hs with r | r
    · exact mem_Icc.2 (by omega)
    · have := mem_Ico.1 r; exact mem_Icc.2 (by omega)
  have h3 : ∑ y ∈ Ico 0 l, potT T P Q y = potT T P Q 0 + ∑ y ∈ Ico 1 l, potT T P Q y := by
    have : Ico 0 l = insert 0 (Ico 1 l) := by ext x; simp only [mem_Ico, mem_insert]; omega
    rw [this, sum_insert (by simp)]
  have h4 : potT T P Q 0 = ind P 0 + ind Q 0 - 1 := by
    have : ind T 0 = 1 := ite_eq_left t0
    rw [potT, this]
  have h5 := gS 0
  rw [sum_add_distrib] at h1
  unfold poteriUgla at hp
  omega

/-- **Две чистые суммы есть**, если у угла на [0, l) не меньше десяти занятых сумм. -/
theorem dve_chistye {S T P Q : Finset ℤ} {W H l : ℤ} (h : Ugol0 S T P Q W H) (hl : 0 < l) (hW : l ≤ W) (hH : l ≤ H)
    (h10 : 10 ≤ summ P 0 l) : ∃ p' p, 0 < p' ∧ p' < p ∧ p < l ∧ Chistaya S T P Q p' ∧ Chistaya S T P Q p := by
  have h1 := gryaznyh_malo h hl hW hH
  have h2 := card_filter_add_card_filter_not (s := P.filter fun s => 0 < s ∧ s < l) fun s => Chistaya S T P Q s
  have h3 : summ P 0 l ≤ (P.filter fun s => 0 < s ∧ s < l).card + ind P 0 := by
    unfold summ ind
    split_ifs with h0
    · have : (P.filter fun u => 0 ≤ u ∧ u < 0 + l) ⊆ insert 0 (P.filter fun s => 0 < s ∧ s < l) := fun u hu => by
        obtain ⟨h4, h5⟩ := mem_filter.1 hu
        rcases eq_or_ne u 0 with r | r
        · exact mem_insert.2 (Or.inl r)
        · exact mem_insert_of_mem (mem_filter.2 ⟨h4, by omega⟩)
      have := (card_le_card this).trans (card_insert_le _ _)
      omega
    · have : (P.filter fun u => 0 ≤ u ∧ u < 0 + l) ⊆ P.filter fun s => 0 < s ∧ s < l := fun u hu => by
        obtain ⟨h4, h5⟩ := mem_filter.1 hu
        have r : u ≠ 0 := fun h => h0 (h ▸ h4)
        exact mem_filter.2 ⟨h4, by omega⟩
      have := card_le_card this
      omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1
    (show 1 < ((P.filter fun s => 0 < s ∧ s < l).filter fun s => Chistaya S T P Q s).card by omega)
  obtain ⟨x1, x2⟩ := mem_filter.1 hx
  obtain ⟨y1, y2⟩ := mem_filter.1 hy
  have x1 := (mem_filter.1 x1).2
  have y1 := (mem_filter.1 y1).2
  rcases lt_or_gt_of_ne hxy with r | r
  · exact ⟨x, y, x1.1, r, y1.2, x2, y2⟩
  · exact ⟨y, x, y1.1, r, x1.2, y2, x2⟩

end Granica.Porog
