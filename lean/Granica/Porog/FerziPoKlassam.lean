import Granica.Porog.Osnova4
import Granica.Porog.Polovina
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.ZMod.Basic

/-!
# Ферзи и классы линий по модулю m: общий счёт

Здесь то, что нужно двум теоремам о равномерности: `TeoremaF.lean` (большие модули, пустых классов мало) и
`NetPustyh.lean` (малые модули, пустых классов нет совсем).

Главное в файле `asimmetriya`. Назовём класс столбцов непустым, если в нём есть свободный столбец. Для ферзя в столбце
x посмотрим, насколько набор непустых классов меняется при отражении относительно x. В сумме по всем ферзям это
мало, не больше 2m + 2mP, где P число непустых классов: каждая пара непустых классов требует почти
полного набора диагоналей (`fakt2_klass`), а диагоналей всего 4k + 2.
-/

namespace Granica.Porog.FerziPoKlassam

open Finset

/-- Сколько чисел множества в классе `i`. -/
noncomputable def chislo (X : Finset ℤ) (m : ℕ) (i : ZMod m) : ℝ :=
  ∑ x ∈ X, if (x : ZMod m) = i then 1 else 0

lemma chislo_card (X : Finset ℤ) (m : ℕ) (i : ZMod m) :
    chislo X m i = ((X.filter fun x : ℤ => (x : ZMod m) = i).card : ℝ) := by
  rw [chislo, sum_boole]

lemma chislo_neotr (X : Finset ℤ) (m : ℕ) (i : ZMod m) : 0 ≤ chislo X m i := by
  rw [chislo_card]; exact Nat.cast_nonneg _

/-- Сумма с весом `chislo` это сумма по самому множеству. -/
lemma chislo_summa (X : Finset ℤ) (m : ℕ) [NeZero m] (g : ZMod m → ℝ) :
    ∑ i, chislo X m i * g i = ∑ x ∈ X, g x := by
  simp only [chislo, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- В классе не больше n/m + 1 чисел доски. -/
lemma chislo_le (k m : ℕ) [NeZero m] (X : Finset ℤ) (i : ZMod m)
    (hX : ∀ x ∈ X, -(2 * k : ℤ) ≤ x ∧ x ≤ 2 * k) : (m : ℝ) * chislo X m i ≤ 4 * k + 1 + m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : X.filter (fun x : ℤ => (x : ZMod m) = i)
      ⊆ (Ico (-(2 * k : ℤ)) (2 * k + 1)).filter (· ≡ (i.val : ℤ) [ZMOD (m : ℤ)]) := by
    intro x hx
    obtain ⟨hx, hi⟩ := mem_filter.1 hx
    have := hX x hx
    refine mem_filter.2 ⟨mem_Ico.2 ⟨this.1, by omega⟩, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff, hi, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h2 := card_le_card h1
  have h3 := Int.Ico_filter_modEq_card (-(2 * k : ℤ)) (2 * k + 1) (r := (m : ℤ))
    (by exact_mod_cast hm) (i.val : ℤ)
  have hq : (0 : ℚ) < m := by exact_mod_cast hm
  have h4 : ((X.filter fun x : ℤ => (x : ZMod m) = i).card : ℚ) ≤ (4 * k + 1) / m + 1 := by
    have h5 : ((X.filter fun x : ℤ => (x : ZMod m) = i).card : ℤ)
        ≤ max (⌈(((2 * k + 1 : ℤ) : ℚ) - ((i.val : ℤ) : ℚ)) / ((m : ℤ) : ℚ)⌉
          - ⌈(((-(2 * k : ℤ) : ℤ) : ℚ) - ((i.val : ℤ) : ℚ)) / ((m : ℤ) : ℚ)⌉) 0 := by
      rw [← h3]; exact_mod_cast h2
    rcases le_max_iff.1 h5 with h | h
    · have h6 := Int.ceil_lt_add_one ((((2 * k + 1 : ℤ) : ℚ) - ((i.val : ℤ) : ℚ)) / ((m : ℤ) : ℚ))
      have h7 := Int.le_ceil ((((-(2 * k : ℤ) : ℤ) : ℚ) - ((i.val : ℤ) : ℚ)) / ((m : ℤ) : ℚ))
      have h8 : (((X.filter fun x : ℤ => (x : ZMod m) = i).card : ℤ) : ℚ)
          ≤ (⌈(((2 * k + 1 : ℤ) : ℚ) - ((i.val : ℤ) : ℚ)) / ((m : ℤ) : ℚ)⌉ : ℚ)
          - (⌈(((-(2 * k : ℤ) : ℤ) : ℚ) - ((i.val : ℤ) : ℚ)) / ((m : ℤ) : ℚ)⌉ : ℚ) := by
        exact_mod_cast h
      have h9 : (((2 * k + 1 : ℤ) : ℚ) - ((i.val : ℤ) : ℚ)) / ((m : ℤ) : ℚ)
          - (((-(2 * k : ℤ) : ℤ) : ℚ) - ((i.val : ℤ) : ℚ)) / ((m : ℤ) : ℚ) = (4 * k + 1) / m := by
        push_cast; field_simp; ring
      rw [Int.cast_natCast] at h8
      linarith
    · have h6 : ((X.filter fun x : ℤ => (x : ZMod m) = i).card : ℚ) ≤ 0 := by exact_mod_cast h
      have : (0 : ℚ) ≤ (4 * k + 1) / m := by positivity
      linarith
  have h5 : (m : ℚ) * (X.filter fun x : ℤ => (x : ZMod m) = i).card ≤ 4 * k + 1 + m := by
    have := mul_le_mul_of_nonneg_left h4 hq.le
    have h6 : (m : ℚ) * ((4 * k + 1) / m + 1) = 4 * k + 1 + m := by field_simp
    linarith
  rw [chislo_card]
  exact_mod_cast h5

/-! ## Факт 2 по всем парам классов -/

section Pary

variable {G κ : Type*} [AddCommGroup G] [Fintype G]

/-- Один ферзь: пары непустых классов на его диагоналях и отражение относительно его столбца. -/
lemma odin_ferz (p q : G → ℝ) (p0 : ∀ i, 0 ≤ p i) (p1 : ∀ i, p i ≤ 1)
    (q0 : ∀ i, 0 ≤ q i) (q1 : ∀ i, q i ≤ 1) (I J : G) :
    ∑ i, p i * q (I + J - i) + ∑ i, p i * q (J - I + i)
      ≤ ∑ j, q j + ∑ i, p i * p (I + I - i) := by
  have h1 : ∑ i, p i * q (J - I + i) = ∑ i, p (I + I - i) * q (I + J - i) := by
    rw [← Equiv.sum_comp (Equiv.subLeft (I + I)) fun i => p i * q (J - I + i)]
    refine sum_congr rfl fun i _ => ?_
    simp only [Equiv.subLeft_apply]
    rw [show J - I + (I + I - i) = I + J - i by abel]
  have h2 : ∑ j, q j = ∑ i, q (I + J - i) := (Equiv.sum_comp (Equiv.subLeft (I + J)) q).symm
  rw [h1, h2, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h3 := mul_nonneg (mul_nonneg (q0 (I + J - i)) (sub_nonneg.2 (p1 i)))
    (sub_nonneg.2 (p1 (I + I - i)))
  have h4 := mul_nonneg (mul_nonneg (p0 i) (p0 (I + I - i))) (sub_nonneg.2 (q1 (I + J - i)))
  linarith

omit [AddCommGroup G] in
/-- Перестановка суммы по парам классов и по ферзям. -/
lemma po_ferzyam [DecidableEq G] (C : Finset κ) (p q : G → ℝ) (T : κ → G → G → Prop)
    [∀ c i j, Decidable (T c i j)] (g : κ → G → G) (hT : ∀ c i j, T c i j ↔ j = g c i) :
    ∑ i, ∑ j, p i * q j * ∑ c ∈ C, (if T c i j then (1 : ℝ) else 0)
      = ∑ c ∈ C, ∑ i, p i * q (g c i) := by
  have h : ∀ i, ∑ j, p i * q j * ∑ c ∈ C, (if T c i j then (1 : ℝ) else 0)
      = ∑ c ∈ C, p i * q (g c i) := by
    intro i
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    simp only [hT, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [h]
  exact sum_comm

/-- Сумма факта 2 по всем парам непустых классов. -/
lemma summa_par [DecidableEq G] (C : Finset κ) (I J : κ → G) (p q a b s d : G → ℝ)
    (p0 : ∀ i, 0 ≤ p i) (p1 : ∀ i, p i ≤ 1) (q0 : ∀ i, 0 ≤ q i) (q1 : ∀ i, q i ≤ 1)
    (hpa : ∀ i, p i * a i = a i) (hqb : ∀ j, q j * b j = b j)
    (hs : ∀ z, s z ≤ ∑ c ∈ C, if I c + J c = z then 1 else 0)
    (hd : ∀ z, d z ≤ ∑ c ∈ C, if J c - I c = z then 1 else 0)
    (hF : ∀ i j, p i * q j * (a i + b j) ≤ p i * q j * (s (i + j) + d (j - i) + 2)) :
    (∑ i, a i) * ∑ j, q j + (∑ i, p i) * ∑ j, b j
      ≤ ∑ c ∈ C, (∑ j, q j + ∑ i, p i * p (I c + I c - i)) + 2 * ((∑ i, p i) * ∑ j, q j) := by
  have h1 : (∑ i, a i) * ∑ j, q j + (∑ i, p i) * ∑ j, b j
      = ∑ i, ∑ j, p i * q j * (a i + b j) := by
    rw [sum_mul_sum, sum_mul_sum]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    linear_combination (-q j) * hpa i - p i * hqb j
  have h2 := po_ferzyam C p q (fun c i j => I c + J c = i + j) (fun c i => I c + J c - i)
    fun c i j => by rw [eq_sub_iff_add_eq', eq_comm]
  have h3 := po_ferzyam C p q (fun c i j => J c - I c = j - i) (fun c i => J c - I c + i)
    fun c i j => by rw [eq_sub_iff_add_eq, eq_comm]
  have h4 : ∑ i, ∑ j, p i * q j * (a i + b j)
      ≤ ∑ i, ∑ j, (p i * q j * (∑ c ∈ C, if I c + J c = i + j then (1 : ℝ) else 0)
        + p i * q j * (∑ c ∈ C, if J c - I c = j - i then (1 : ℝ) else 0) + 2 * (p i * q j)) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => (hF i j).trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add (hs (i + j)) (hd (j - i)))
      (mul_nonneg (p0 i) (q0 j))
    linarith
  rw [h1]
  refine h4.trans ?_
  have h5 : ∑ c ∈ C, ∑ i, p i * q (I c + J c - i) + ∑ c ∈ C, ∑ i, p i * q (J c - I c + i)
      ≤ ∑ c ∈ C, (∑ j, q j + ∑ i, p i * p (I c + I c - i)) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun c _ => odin_ferz p q p0 p1 q0 q1 (I c) (J c)
  have h6 : ∑ i, ∑ j, 2 * (p i * q j) = 2 * ((∑ i, p i) * ∑ j, q j) := by
    rw [sum_mul_sum]
    simp only [mul_sum]
  simp only [sum_add_distrib] at h5 ⊢
  linarith

end Pary

lemma est_kraya {E : Finset ℤ} (h : E.Nonempty) : ∃ a b, Kraya E a b :=
  ⟨E.min' h, E.max' h, E.min'_mem h, E.max'_mem h, fun x hx => ⟨E.min'_le x hx, E.le_max' x hx⟩⟩

/-- Факт 2 для пары непустых классов по модулю `m`. -/
lemma fakt2_klass {A B S D : Finset ℤ} (h : Nakryto A B S D) (m : ℕ) (i j : ZMod m)
    (hA : (A.filter fun x : ℤ => (x : ZMod m) = i).Nonempty)
    (hB : (B.filter fun x : ℤ => (x : ZMod m) = j).Nonempty) :
    chislo A m i + chislo B m j ≤ chislo S m (i + j) + chislo D m (j - i) + 2 := by
  obtain ⟨a, b, hE⟩ := est_kraya hA
  obtain ⟨c, t, hF⟩ := est_kraya hB
  simp only [chislo_card]
  have := zapas_neotr (U := S.filter fun x : ℤ => (x : ZMod m) = i + j)
    (V := D.filter fun x : ℤ => (x : ZMod m) = j - i) ?_ hE hF
  · exact_mod_cast this
  intro x hx y hy
  obtain ⟨hx, hxi⟩ := mem_filter.1 hx
  obtain ⟨hy, hyj⟩ := mem_filter.1 hy
  rcases h x hx y hy with h | h
  · exact Or.inl (mem_filter.2 ⟨h, by rw [Int.cast_add, hxi, hyj]⟩)
  · exact Or.inr (mem_filter.2 ⟨h, by rw [Int.cast_sub, hxi, hyj]⟩)

/-- Факт 2 для классов чётности. -/
lemma fakt2_chet {A B S D : Finset ℤ} (h : Nakryto A B S D) (i j r : ℤ)
    (hr : (i + j) % 2 = r) (hA : 0 < (A.filter (· % 2 = i)).card)
    (hB : 0 < (B.filter (· % 2 = j)).card) :
    (A.filter (· % 2 = i)).card + (B.filter (· % 2 = j)).card
      ≤ (S.filter (· % 2 = r)).card + (D.filter (· % 2 = r)).card + 2 := by
  obtain ⟨a, b, hE⟩ := est_kraya (card_pos.1 hA)
  obtain ⟨c, t, hF⟩ := est_kraya (card_pos.1 hB)
  refine zapas_neotr ?_ hE hF
  intro x hx y hy
  obtain ⟨hx, hxi⟩ := mem_filter.1 hx
  obtain ⟨hy, hyj⟩ := mem_filter.1 hy
  rcases h x hx y hy with h | h
  · exact Or.inl (mem_filter.2 ⟨h, by omega⟩)
  · exact Or.inr (mem_filter.2 ⟨h, by omega⟩)

lemma dve_chetnosti (X : Finset ℤ) :
    (X.filter (· % 2 = 0)).card + (X.filter (· % 2 = 1)).card = X.card := by
  rw [← card_filter_add_card_filter_not (s := X) (· % 2 = 0)]
  congr 2
  exact filter_congr fun x _ => by omega

lemma chisla_chet {k a₀ a₁ b₀ b₁ : ℕ} (hk : 19 ≤ k) (ha : 2 * k ≤ a₀ + a₁)
    (hb : 2 * k ≤ b₀ + b₁) (h00 : 0 < a₀ → 0 < b₀ → a₀ + b₀ ≤ 2 * k + 6)
    (h11 : 0 < a₁ → 0 < b₁ → a₁ + b₁ ≤ 2 * k + 6) (h01 : 0 < a₀ → 0 < b₁ → a₀ + b₁ ≤ 2 * k + 6)
    (h10 : 0 < a₁ → 0 < b₀ → a₁ + b₀ ≤ 2 * k + 6) : a₀ ≤ k + 6 ∧ a₁ ≤ k + 6 := by
  omega

/-- Свободных столбцов каждой чётности не больше k + 6. -/
lemma svob_chet {k : ℕ} {A B S D : Finset ℤ} (hk : 19 ≤ k) (hL : Linii k A B S D) :
    (A.filter (· % 2 = 0)).card ≤ k + 6 ∧ (A.filter (· % 2 = 1)).card ≤ k + 6 := by
  have hf : ∀ i j r : ℤ, (i + j) % 2 = r → 0 < (A.filter (· % 2 = i)).card →
      0 < (B.filter (· % 2 = j)).card →
      (A.filter (· % 2 = i)).card + (B.filter (· % 2 = j)).card ≤ 2 * k + 6 := by
    intro i j r hr h1 h2
    have h3 := fakt2_chet hL.nakryto i j r hr h1 h2
    have h4 := hL.chetS r
    have h5 := hL.chetD r
    omega
  exact chisla_chet hk (hL.razA.trans_eq (dve_chetnosti A).symm)
    (hL.razB.trans_eq (dve_chetnosti B).symm) (hf 0 0 0 rfl) (hf 1 1 0 rfl) (hf 0 1 1 rfl)
    (hf 1 0 1 rfl)

/-- Занятые столбцы: сколько их всего и по чётностям. -/
lemma zan_chet {k : ℕ} {A : Finset ℤ} (hA : ∀ x ∈ A, -(2 * k : ℤ) ≤ x ∧ x ≤ 2 * k) :
    ((Icc (-(2 * k : ℤ)) (2 * k) \ A).filter (· % 2 = 0)).card + (A.filter (· % 2 = 0)).card
      = 2 * k + 1 ∧
    ((Icc (-(2 * k : ℤ)) (2 * k) \ A).filter (· % 2 = 1)).card + (A.filter (· % 2 = 1)).card
      = 2 * k := by
  have h1 : ∀ r : ℤ, ((Icc (-(2 * k : ℤ)) (2 * k) \ A).filter (· % 2 = r)).card
      + (A.filter (· % 2 = r)).card = ((Icc (-(2 * k : ℤ)) (2 * k)).filter (· % 2 = r)).card := by
    intro r
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, mem_filter, mem_sdiff, mem_Icc]
      have := hA x
      tauto
    · exact disjoint_filter_filter disjoint_sdiff_self_left
  have h2 : ((Icc (-(2 * k : ℤ)) (2 * k)).filter (· % 2 = 0)).card = 2 * k + 1 := by
    rw [show (Icc (-(2 * k : ℤ)) (2 * k)).filter (· % 2 = 0)
      = (Icc (-(k : ℤ)) k).image (2 * ·) from ?_, card_image_of_injective _ fun a b h => by
        simpa using h, Int.card_Icc]
    · omega
    · ext x
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · intro h; exact ⟨x / 2, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩; omega
  have h3 := dve_chetnosti (Icc (-(2 * k : ℤ)) (2 * k))
  have h4 : (Icc (-(2 * k : ℤ)) (2 * k)).card = 4 * k + 1 := by rw [Int.card_Icc]; omega
  have h5 := h1 0
  have h6 := h1 1
  omega

/-- Единица, если класс непуст. -/
noncomputable def est (A : Finset ℤ) (m : ℕ) (i : ZMod m) : ℝ :=
  if (A.filter fun x : ℤ => (x : ZMod m) = i).Nonempty then 1 else 0

lemma est_gran (A : Finset ℤ) (m : ℕ) (i : ZMod m) : 0 ≤ est A m i ∧ est A m i ≤ 1 := by
  unfold est; split_ifs <;> norm_num

lemma est_chislo (A : Finset ℤ) (m : ℕ) (i : ZMod m) :
    est A m i * chislo A m i = chislo A m i := by
  unfold est
  split_ifs with h
  · exact one_mul _
  · rw [chislo_card, not_nonempty_iff_eq_empty.1 h, card_empty, Nat.cast_zero, mul_zero]

lemma chislo_vsego (X : Finset ℤ) (m : ℕ) [NeZero m] : ∑ i, chislo X m i = X.card := by
  have := chislo_summa X m fun _ => 1
  simpa using this

/-- Линий класса не больше, чем ферзей этого класса. -/
lemma liniy_le (C : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (m : ℕ) (z : ZMod m) :
    chislo (C.image f) m z ≤ ∑ c ∈ C, if ((f c : ℤ) : ZMod m) = z then 1 else 0 :=
  sum_image_le_of_nonneg fun x _ => by split_ifs <;> norm_num

/-- Сумма асимметрий по всем ферзям. -/
lemma asimmetriya {k : ℕ} {C : Finset (ℤ × ℤ)} (m : ℕ) [NeZero m] (hC : C.card = 2 * k + 1)
    (hL : Linii k (svobStolbtsy k C) (svobStroki k C) (zanSummy k C) (zanRaznosti C))
    (p : ZMod m → ℝ) (hp : p = est (svobStolbtsy k C) m) :
    ∑ c ∈ C, (∑ i, p i - ∑ i, p i *
        p (((c.1 - 2 * k : ℤ) : ZMod m) + ((c.1 - 2 * k : ℤ) : ZMod m) - i))
      ≤ 2 * m + 2 * m * ∑ i, p i := by
  have h := summa_par C (fun c => ((c.1 - 2 * k : ℤ) : ZMod m))
    (fun c => ((c.2 - 2 * k : ℤ) : ZMod m))
    p (est (svobStroki k C) m) (chislo (svobStolbtsy k C) m) (chislo (svobStroki k C) m)
    (chislo (zanSummy k C) m) (chislo (zanRaznosti C) m)
    (fun i => by rw [hp]; exact (est_gran _ _ _).1) (fun i => by rw [hp]; exact (est_gran _ _ _).2)
    (fun i => (est_gran _ _ _).1) (fun i => (est_gran _ _ _).2)
    (fun i => by rw [hp]; exact est_chislo _ _ _) (est_chislo _ _)
    (fun z => (liniy_le C _ m z).trans_eq (sum_congr rfl fun c _ => by
      rw [← Int.cast_add, show c.1 - 2 * k + (c.2 - 2 * k) = c.1 + c.2 - 4 * (k : ℤ) by ring]))
    (fun z => (liniy_le C _ m z).trans_eq (sum_congr rfl fun c _ => by
      rw [← Int.cast_sub, show c.2 - 2 * k - (c.1 - 2 * k) = c.2 - c.1 by ring]))
    (fun i j => by
      rw [hp]
      unfold est
      split_ifs with h1 h2 h2
      · have := fakt2_klass hL.nakryto m i j h1 h2
        linarith
      all_goals simp)
  have hm : (Fintype.card (ZMod m) : ℝ) = m := by rw [ZMod.card]
  have hle : ∀ g : ZMod m → ℝ, (∀ i, g i ≤ 1) → ∑ i, g i ≤ m := fun g hg => by
    refine (sum_le_sum fun i _ => hg i).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, hm, mul_one]
  have hP := hle p fun i => by rw [hp]; exact (est_gran _ _ _).2
  have hQ := hle (est (svobStroki k C) m) fun i => (est_gran _ _ _).2
  have hP0 : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => by rw [hp]; exact (est_gran _ _ _).1
  have hQ0 : 0 ≤ ∑ i, est (svobStroki k C) m i := sum_nonneg fun i _ => (est_gran _ _ _).1
  rw [chislo_vsego, chislo_vsego] at h
  have hA : (2 * k : ℝ) ≤ (svobStolbtsy k C).card := by exact_mod_cast hL.razA
  have hB : (2 * k : ℝ) ≤ (svobStroki k C).card := by exact_mod_cast hL.razB
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, hC] at h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hC]
  push_cast at h ⊢
  set P := ∑ i, p i
  set Q := ∑ i, est (svobStroki k C) m i
  have h1 := mul_le_mul_of_nonneg_right hA hQ0
  have h2 := mul_le_mul_of_nonneg_left hB hP0
  have h3 := mul_le_mul_of_nonneg_left hQ hP0
  linarith

/-- Перестановка координат. -/
lemma perestanovka {k : ℕ} {C : Finset (ℤ × ℤ)} (h : Narushitel k C) :
    Narushitel k (C.image Prod.swap) := by
  have hsw : ∀ {n : ℕ} {C : Finset (ℤ × ℤ)}, Nakryvaet n C → Nakryvaet n (C.image Prod.swap) := by
    intro n C h
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
      obtain ⟨h1, h2, h3, h4⟩ := h.1 d hd
      exact ⟨h3, h4, h1, h2⟩
    · rintro ⟨x, y⟩ ⟨h1, h2, h3, h4⟩
      obtain ⟨c, hc, hl⟩ := h.2 (y, x) ⟨h3, h4, h1, h2⟩
      refine ⟨c.swap, mem_image_of_mem _ hc, ?_⟩
      unfold ObshchayaLiniya at hl ⊢
      simp only [Prod.fst_swap, Prod.snd_swap] at hl ⊢
      omega
  have hinv : (C.image Prod.swap).image Prod.swap = C := by
    rw [image_image, Prod.swap_swap_eq, image_id]
  refine ⟨by rw [card_image_of_injective _ Prod.swap_injective, h.1], hsw h.2.1, ?_⟩
  rintro ⟨_, p, q, hp, hq⟩
  refine h.2.2 ⟨h.2.1, q, p, ?_, ?_⟩
  · intro x h0 hn hx
    obtain ⟨c, hc, he⟩ := hq x h0 hn hx
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
    exact ⟨d, hd, he⟩
  · intro x h0 hn hx
    obtain ⟨c, hc, he⟩ := hp x h0 hn hx
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
    exact ⟨d, hd, he⟩

lemma svob_perest (k : ℕ) (C : Finset (ℤ × ℤ)) :
    svobStolbtsy k (C.image Prod.swap) = svobStroki k C := by
  unfold svobStolbtsy svobStroki
  rw [image_image]
  rfl

end Granica.Porog.FerziPoKlassam
