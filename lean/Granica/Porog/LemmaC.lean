import Granica.Porog.Osnova6
import Granica.Porog.LemmaG

/-!
# Лемма C: у края столбцы не имеют длинных промежутков (porog400.md, раздел 6)

Отступы: столбец `x = a + u`, строка `y = p + i`. `P u`: сумма `a+p+u` занята, `Q u`: разность `p-a-u` занята.
`N` места с потерями на строке `p`, каждое портит не больше двух номеров `i`.
Это случай 2 леммы G при более слабом условии `h + m < v`; вспомогательные леммы повторены из
`LemmaG.lean`, потому что там они закрыты.
-/

namespace Granica.Porog

open Finset

/-! ## Остатки -/

private theorem ostatok_c {m x y : ℤ} (h : x % m = y % m) (h1 : x - y < m) (h2 : y - x < m) :
    x = y := by
  have hd : m ∣ y - x := Int.ModEq.dvd h
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, h2⟩)
  omega

/-- Номера, чьи места попали в один класс с потерей: их не больше, чем потерь. -/
private theorem porcha_c (I N : Finset ℤ) (m : ℤ) (g : ℤ → ℤ)
    (hg : ∀ i ∈ I, ∀ j ∈ I, g i % m = g j % m → i = j) :
    (I.filter fun i => ∃ u ∈ N, u % m = g i % m).card ≤ N.card := by
  refine le_trans (card_le_card_of_injOn (t := N.image (· % m)) (fun i => g i % m) ?_ ?_) card_image_le
  · intro i hi
    obtain ⟨_, u, hu, e⟩ := mem_filter.1 hi
    exact mem_image.2 ⟨u, hu, e⟩
  · intro i hi j hj e
    exact hg i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 e

/-! ## Цепочка и счёт -/

/-- На чистом месте свободный столбец накрыт ровно один раз, занятый ни разу. -/
private def ChistoC (A P Q : ℤ → Prop) (u : ℤ) : Prop :=
  (A u → (P u ∧ ¬Q u) ∨ (¬P u ∧ Q u)) ∧ (¬A u → ¬P u ∧ ¬Q u)

private theorem ChistoC.summa {A P Q : ℤ → Prop} {u : ℤ} (h : ChistoC A P Q u) (hP : P u) : A u ∧ ¬Q u := by
  unfold ChistoC at h; tauto

private theorem ChistoC.raznost {A P Q : ℤ → Prop} {u : ℤ} (h : ChistoC A P Q u) (hQ : Q u) : A u := by
  unfold ChistoC at h; tauto

/-- Вправо по чистому классу с шагом `m` все места накрыты суммами, а не разностями. -/
private theorem cepochka_c {A P Q : ℤ → Prop} {W m : ℤ} {N : Finset ℤ} (hm : 1 ≤ m)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → ChistoC A P Q u)
    (hk : ∀ u, A u → P (u + m) ∨ Q (u - m)) {y : ℤ} (hy : 0 ≤ y)
    (hc : ∀ u ∈ N, u % m ≠ y % m) (h0 : P y) (h1 : ¬Q (y - m)) :
    ∀ j : ℕ, y + j * m ≤ W → P (y + j * m) ∧ ¬Q (y + j * m - m) := by
  intro j
  induction j with
  | zero => intro _; simpa using ⟨h0, h1⟩
  | succ j ih =>
    intro hj
    have e : y + ((j + 1 : ℕ) : ℤ) * m = y + j * m + m := by push_cast; ring
    rw [e] at hj ⊢
    have hjm : 0 ≤ (j : ℤ) * m := mul_nonneg (by positivity) (by omega)
    obtain ⟨i1, i2⟩ := ih (by linarith)
    have hz : y + j * m ∉ N := fun h => hc _ h (Int.add_mul_emod_self_right _ _ _)
    obtain ⟨hA, hQ⟩ := (hN _ (by linarith) (by linarith) hz).summa i1
    rw [add_sub_cancel_right]
    exact ⟨(hk _ hA).resolve_right i2, hQ⟩

/-- Если классов хотя бы `s` и все начинаются не правее `Y`, мест левее `M` в них не меньше s(M-Y)/m. -/
private theorem schet_c {m : ℤ} (hm : 1 ≤ m) (R : Finset ℤ) (f : ℤ → ℤ) (Y M s : ℤ)
    (hf : ∀ i ∈ R, ∀ j ∈ R, f i % m = f j % m → i = j) (hY : ∀ i ∈ R, f i ≤ Y)
    (hs : s ≤ R.card) (h : 0 < M - Y) :
    ∃ X : Finset ℤ, (∀ x ∈ X, x < M ∧ ∃ i ∈ R, ∃ j : ℕ, x = f i + j * m) ∧ s * (M - Y) ≤ m * X.card := by
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, M - Y ≤ m * K ∧ m * K < M - Y + m := by
    refine ⟨((M - Y + m - 1) / m).toNat, ?_⟩
    have h1 := Int.mul_ediv_add_emod (M - Y + m - 1) m
    have h2 := Int.emod_nonneg (M - Y + m - 1) (by omega : m ≠ 0)
    have h3 := Int.emod_lt_of_pos (M - Y + m - 1) (by omega : 0 < m)
    have h4 : 0 ≤ (M - Y + m - 1) / m := Int.ediv_nonneg (by omega) (by omega)
    rw [Int.toNat_of_nonneg h4]
    constructor <;> linarith
  refine ⟨(R ×ˢ range K).image (fun c => f c.1 + c.2 * m), ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    obtain ⟨c1, c2⟩ := mem_product.1 hc
    have hj : ((c.2 : ℤ) + 1) ≤ K := by have := mem_range.1 c2; omega
    have h1 : ((c.2 : ℤ) + 1) * m ≤ K * m := mul_le_mul_of_nonneg_right hj (by omega)
    have h2 := hY _ c1
    exact ⟨by linarith, c.1, c1, c.2, rfl⟩
  · rw [card_image_of_injOn, card_product, card_range]
    · push_cast
      have h5 : s * (M - Y) ≤ R.card * (M - Y) := mul_le_mul_of_nonneg_right hs h.le
      have h6 : (R.card : ℤ) * (M - Y) ≤ R.card * (m * K) := mul_le_mul_of_nonneg_left hK1 (by positivity)
      linarith
    · intro c hc d hd e
      have hc1 := (mem_product.1 (mem_coe.1 hc)).1
      have hd1 := (mem_product.1 (mem_coe.1 hd)).1
      have e' : f c.1 + c.2 * m = f d.1 + d.2 * m := e
      have h1 : c.1 = d.1 := by
        refine hf _ hc1 _ hd1 ?_
        have := congrArg (· % m) e'
        simpa only [Int.add_mul_emod_self_right] using this
      rw [h1] at e'
      have h2 : (c.2 : ℤ) = d.2 := mul_right_cancel₀ (by omega : m ≠ 0) (add_left_cancel e')
      exact Prod.ext h1 (by exact_mod_cast h2)

/-- Цепочки из `s` хороших классов против оценки перелива. -/
private theorem itog_c {A P Q : ℤ → Prop} {W m k Psi s Y : ℤ} {N : Finset ℤ} (hm : 1 ≤ m) (hk0 : 0 ≤ k)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → ChistoC A P Q u)
    (hk : ∀ u, A u → P (u + m) ∨ Q (u - m))
    (hX : ∀ X : Finset ℤ, (∀ x ∈ X, 0 ≤ x ∧ x < W - k ∧ (∀ u ∈ N, u % m ≠ x % m) ∧ P x ∧ ¬Q (x - m)) →
      (X.card : ℤ) ≤ Psi)
    (hs : 0 ≤ s) (R : Finset ℤ) (f : ℤ → ℤ) (hf : ∀ i ∈ R, ∀ j ∈ R, f i % m = f j % m → i = j)
    (hsR : s ≤ R.card)
    (hR : ∀ i ∈ R, 0 ≤ f i ∧ f i ≤ Y ∧ (∀ u ∈ N, u % m ≠ f i % m) ∧ (f i ≤ W → P (f i) ∧ ¬Q (f i - m))) :
    s * (W - k - Y) ≤ m * Psi := by
  have h0 : 0 ≤ Psi := by simpa using hX ∅ (by simp)
  by_cases h : 0 < W - k - Y
  · obtain ⟨X, hX1, hX2⟩ := schet_c hm R f Y (W - k) s hf (fun i hi => (hR i hi).2.1) hsR h
    have h1 : (X.card : ℤ) ≤ Psi := by
      refine hX X fun x hx => ?_
      obtain ⟨x1, i, hi, j, rfl⟩ := hX1 x hx
      obtain ⟨r1, r2, r3, r4⟩ := hR i hi
      have hjm : 0 ≤ (j : ℤ) * m := mul_nonneg (by positivity) (by omega)
      obtain ⟨r5, r6⟩ := r4 (by linarith)
      obtain ⟨c1, c2⟩ := cepochka_c hm hN hk r1 r3 r5 r6 j (by linarith)
      exact ⟨by linarith, x1, by rwa [Int.add_mul_emod_self_right], c1, c2⟩
    exact hX2.trans (mul_le_mul_of_nonneg_left h1 (by omega))
  · exact (mul_nonpos_of_nonneg_of_nonpos hs (by omega)).trans (mul_nonneg (by omega) h0)

/-! ## Промежуток длиннее шага -/

/-- Каждый хороший номер запускает цепочку из места `v + i`; хороших не меньше `s`. -/
private theorem promezhutok_c {A P Q : ℤ → Prop} {W m k Psi s h v : ℤ} {N I : Finset ℤ} (hm : 1 ≤ m)
    (hk0 : 0 ≤ k) (hh : 0 ≤ h)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → ChistoC A P Q u)
    (hk : ∀ u, A u → P (u + m) ∨ Q (u - m))
    (hI : ∀ i ∈ I, 0 ≤ i ∧ i < m ∧ ∀ u, A u → P (u + i) ∨ Q (u - i))
    (hX : ∀ X : Finset ℤ, (∀ x ∈ X, 0 ≤ x ∧ x < W - k ∧ (∀ u ∈ N, u % m ≠ x % m) ∧ P x ∧ ¬Q (x - m)) →
      (X.card : ℤ) ≤ Psi)
    (hs : 0 ≤ s) (hst : s + 1 + 2 * N.card ≤ I.card)
    (hv : A v) (hvW : v ≤ W) (hv1 : h + m < v) (hmin : ∀ u, h < u → u < v → ¬A u) :
    s * (W - k - (v + m - 1)) ≤ m * Psi := by
  let F : (ℤ → ℤ) → Finset ℤ := fun g => I.filter fun i => ∃ u ∈ N, u % m = g i % m
  have hF : ∀ g : ℤ → ℤ, (∀ i j, g i - g j = i - j ∨ g i - g j = j - i) → (F g).card ≤ N.card := by
    intro g hg
    refine porcha_c I N m g fun i hi j hj e => ?_
    have h1 := hI i hi
    have h2 := hI j hj
    have h3 := hg i j
    have h4 := ostatok_c e (by omega) (by omega)
    omega
  have c1 := hF (fun i => v - i) (fun i j => by omega)
  have c2 := hF (fun i => v + i) (fun i j => by omega)
  let Z := {0} ∪ (F (fun i => v - i) ∪ F (fun i => v + i))
  have hZ : Z.card ≤ 1 + 2 * N.card := by
    have u1 := card_union_le (F (fun i => v - i)) (F (fun i => v + i))
    have u2 : Z.card ≤ _ := card_union_le {0} (F (fun i => v - i) ∪ F (fun i => v + i))
    rw [card_singleton] at u2
    omega
  have hR : (I.card : ℤ) ≤ (I \ Z).card + Z.card := by
    have := card_le_card_sdiff_add_card (s := I) (t := Z)
    exact_mod_cast this
  refine itog_c hm hk0 hN hk hX hs (I \ Z) (fun i => v + i) ?_ (by omega) ?_
  · intro i hi j hj e
    have h1 := hI i (mem_sdiff.1 hi).1
    have h2 := hI j (mem_sdiff.1 hj).1
    have h4 := ostatok_c e (by omega) (by omega)
    omega
  · intro i hi
    obtain ⟨hi, hz⟩ := mem_sdiff.1 hi
    obtain ⟨i0, i1, i2⟩ := hI i hi
    simp only [Z, F, mem_union, mem_filter, mem_singleton, hi, true_and, not_or, not_exists, not_and] at hz
    obtain ⟨z0, z1, z2⟩ := hz
    refine ⟨by omega, by omega, z2, fun hW => ?_⟩
    have a1 : ¬A (v - i) := hmin _ (by omega) (by omega)
    have a2 : ¬A (v + i - m) := hmin _ (by omega) (by omega)
    have n1 : v - i ∉ N := fun h => z1 _ h rfl
    have n2 : v + i - m ∉ N := fun h => z2 _ h (Int.sub_emod_right _ _)
    exact ⟨(i2 v hv).resolve_right fun q => a1 ((hN _ (by omega) (by omega) n1).raznost q),
      fun q => a2 ((hN _ (by omega) (by omega) n2).raznost q)⟩

/-! ## Перевод в отступы и сборка -/

/-- Места с потерями на строке не больше суммы потерь. -/
private theorem mest_c (T : Finset ℤ) (g : ℤ → ℤ) (h : ∀ u ∈ T, 0 ≤ g u) :
    ((T.filter fun u => g u ≠ 0).card : ℤ) ≤ ∑ u ∈ T, g u := by
  calc ((T.filter fun u => g u ≠ 0).card : ℤ) = ∑ u ∈ T.filter (fun u => g u ≠ 0), 1 := by simp
    _ ≤ ∑ u ∈ T.filter (fun u => g u ≠ 0), g u := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨u1, u2⟩ := mem_filter.1 hu
        have := h u u1
        omega
    _ ≤ ∑ u ∈ T, g u := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u hu _ => h u hu

/-- Отклонение ноль значит чистое место. -/
private theorem chisto_c {A S D : Finset ℤ} {a p u : ℤ} (h : otkl A S D p (a + u) = 0) :
    ChistoC (fun u => a + u ∈ A) (fun u => a + p + u ∈ S) (fun u => p - a - u ∈ D) u := by
  unfold otkl ind at h
  rw [show a + u + p = a + p + u by ring, show p - (a + u) = p - a - u by ring] at h
  unfold ChistoC
  by_cases h1 : a + u ∈ A <;> by_cases h2 : a + p + u ∈ S <;> by_cases h3 : p - a - u ∈ D <;>
    simp [h1, h2, h3] at h ⊢

/-- Клетка строки `p + i` в отступах. -/
private theorem kletka_c {A B S D : Finset ℤ} (hN : Nakryto A B S D) {a p i : ℤ} (hi : p + i ∈ B) (u : ℤ)
    (hu : a + u ∈ A) : a + p + (u + i) ∈ S ∨ p - a - (u - i) ∈ D := by
  have := hN _ hu _ hi
  rwa [show a + u + (p + i) = a + p + (u + i) by ring, show p + i - (a + u) = p - a - (u - i) by ring] at this

/-- Оценка перелива в отступах. -/
private theorem pereliv_c {k : ℕ} {A S D : Finset ℤ} {a b p m Psi : ℤ}
    (h : Pereliv k A S D a b p m Psi) (X : Finset ℤ)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < b - a - k ∧
      (∀ u ∈ (Icc 0 (b - a)).filter (fun u => otkl A S D p (a + u) ≠ 0), u % m ≠ x % m) ∧
      a + p + x ∈ S ∧ p - a - (x - m) ∉ D) : (X.card : ℤ) ≤ Psi := by
  rw [← card_image_of_injective X (add_right_injective a)]
  refine h _ fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  obtain ⟨x1, x2, x3, x4, x5⟩ := hX x hx
  refine ⟨by omega, by omega, fun z z1 z2 z3 => ?_, ?_, ?_⟩
  · by_contra hn
    refine x3 (z - a) (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩) ?_
    · rwa [show a + (z - a) = z by ring]
    · have := Int.ModEq.sub_right a (show z ≡ a + x [ZMOD m] from z3)
      rwa [add_sub_cancel_left] at this
  · rwa [show a + x + p = a + p + x by ring]
  · rwa [show p + m - (a + x) = p - a - (x - m) by ring]

/-- Столбцы левее `a+h` и правее `v`: их число. -/
private theorem kuski_c {A : Finset ℤ} {a b h v : ℤ} (hh : 0 ≤ h) (hv : v ≤ b)
    (hA : ∀ x ∈ A, (a ≤ x ∧ x ≤ a + h) ∨ (v ≤ x ∧ x ≤ b)) : (A.card : ℤ) ≤ (h + 1) + (b - v + 1) := by
  have h1 : A ⊆ Icc a (a + h) ∪ Icc v b := fun x hx =>
    mem_union.2 ((hA x hx).imp (fun h => mem_Icc.2 h) (fun h => mem_Icc.2 h))
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [Int.card_Icc, Int.card_Icc] at h2
  omega

/-- Потери строки `p` неотрицательны: каждая её клетка в свободном столбце накрыта. -/
private theorem otkl_c {A B S D : Finset ℤ} (hN : Nakryto A B S D) {p : ℤ} (hp : p ∈ B) (x : ℤ) :
    0 ≤ otkl A S D p x := by
  have h := hN x
  unfold otkl ind
  by_cases h1 : x ∈ A
  · rcases h h1 p hp with h2 | h2 <;> simp only [h1, h2, ite_true] <;> split_ifs <;> omega
  · simp only [h1, ite_false]; split_ifs <;> omega

theorem lemma_c : LemmaC := by
  intro k A B S D a b p m g h Lb Psi s hN hA hkA hp hpm hm hh hg hgm hpr hLb hs hs1 hP hq
  have hkA' : 2 * (k : ℤ) ≤ A.card := by exact_mod_cast hkA
  have hgb := (hA.mezhdu _ hg).2
  let N := (Icc 0 (b - a)).filter fun u => otkl A S D p (a + u) ≠ 0
  let I := (B.filter fun y => p ≤ y ∧ y < p + m).image (· - p)
  have hNs : (N.card : ℤ) ≤ ∑ x ∈ Icc a b, otkl A S D p x := by
    refine le_trans (le_of_eq ?_) (mest_c (Icc a b) (otkl A S D p) fun x _ => otkl_c hN hp x)
    rw [← card_image_of_injective N (add_right_injective a)]
    congr 2
    ext z
    simp only [N, mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨u, ⟨⟨u1, u2⟩, u3⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, u3⟩
    · rintro ⟨⟨z1, z2⟩, z3⟩
      exact ⟨z - a, ⟨⟨by omega, by omega⟩, by rwa [show a + (z - a) = z by ring]⟩, by ring⟩
  have hIc : I.card = (B.filter fun y => p ≤ y ∧ y < p + m).card :=
    card_image_of_injective _ sub_left_injective
  rw [← hIc] at hs1
  have hI : ∀ i ∈ I, 0 ≤ i ∧ i < m ∧ ∀ u, a + u ∈ A → a + p + (u + i) ∈ S ∨ p - a - (u - i) ∈ D := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
    obtain ⟨y1, y2, y3⟩ := mem_filter.1 hy
    refine ⟨by omega, by omega, fun u hu => ?_⟩
    exact kletka_c hN (by rwa [show p + (y - p) = y by ring]) u hu
  have hC : ∀ u, 0 ≤ u → u ≤ b - a → u ∉ N →
      ChistoC (fun u => a + u ∈ A) (fun u => a + p + u ∈ S) (fun u => p - a - u ∈ D) u := by
    intro u u1 u2 u3
    refine chisto_c ?_
    by_contra hn
    exact u3 (mem_filter.2 ⟨mem_Icc.2 ⟨u1, u2⟩, hn⟩)
  -- цепочки против перелива
  have h3 := promezhutok_c (A := fun u => a + u ∈ A) (Psi := Psi) (s := s) (v := g) hm
    (Int.natCast_nonneg k) hh hC (kletka_c hN hpm) hI (pereliv_c hP) (by omega) (by omega) hg
    (by omega) hgm (fun u u1 u2 u3 => by have := hpr _ u3 (by omega); omega)
  have h4 := le_of_mul_le_mul_left (h3.trans hq) (by omega)
  -- столбцов не меньше 2k, поэтому промежуток короткий
  have h5 := kuski_c (A := A) (a := a) (b := b) (h := h) (v := a + g) hh hgb (fun x hx => by
    have := hA.mezhdu x hx
    by_cases hx' : x ≤ a + h
    · exact Or.inl ⟨this.1, hx'⟩
    · exact Or.inr ⟨hpr x hx (not_le.1 hx'), this.2⟩)
  omega

#print axioms lemma_c

end Granica.Porog
