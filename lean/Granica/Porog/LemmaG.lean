import Granica.Porog.Osnova3

/-!
# Лемма G: промежуток между строками (porog2m.md, раздел 5)

Отступы: столбец `x = a + u`, строка `y = p + i`. `P u`: сумма `a+p+u` занята, `Q u`: разность `p-a-u` занята.
`N` места с потерями на строке `p`, `L₁` и `L₂` потери левой стороны (суммы и разности) на высотах от `h` до `G`.
Место портит номер строки `i`, если совпадает остаток по модулю `m`; поэтому каждая потеря портит не больше двух `i`.
-/

namespace Granica.Porog

open Finset

/-! ## Остатки -/

private theorem odin_ostatok {m x y : ℤ} (h : x % m = y % m) (h1 : x - y < m) (h2 : y - x < m) :
    x = y := by
  have hd : m ∣ y - x := Int.ModEq.dvd h
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, h2⟩)
  omega

/-- Номера, чьи места попали в один класс с потерей: их не больше, чем потерь. -/
private theorem porcha (I N : Finset ℤ) (m : ℤ) (g : ℤ → ℤ)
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
private def Chisto (A P Q : ℤ → Prop) (u : ℤ) : Prop :=
  (A u → (P u ∧ ¬Q u) ∨ (¬P u ∧ Q u)) ∧ (¬A u → ¬P u ∧ ¬Q u)

private theorem Chisto.summa {A P Q : ℤ → Prop} {u : ℤ} (h : Chisto A P Q u) (hP : P u) : A u ∧ ¬Q u := by
  unfold Chisto at h; tauto

private theorem Chisto.raznost {A P Q : ℤ → Prop} {u : ℤ} (h : Chisto A P Q u) (hQ : Q u) : A u := by
  unfold Chisto at h; tauto

/-- Вправо по чистому классу с шагом `m` все места накрыты суммами, а не разностями. -/
private theorem cepochka {A P Q : ℤ → Prop} {W m : ℤ} {N : Finset ℤ} (hm : 1 ≤ m)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → Chisto A P Q u)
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
private theorem schet {m : ℤ} (hm : 1 ≤ m) (R : Finset ℤ) (f : ℤ → ℤ) (Y M s : ℤ)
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
private theorem itog {A P Q : ℤ → Prop} {W m k Psi s Y : ℤ} {N : Finset ℤ} (hm : 1 ≤ m) (hk0 : 0 ≤ k)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → Chisto A P Q u)
    (hk : ∀ u, A u → P (u + m) ∨ Q (u - m))
    (hX : ∀ X : Finset ℤ, (∀ x ∈ X, 0 ≤ x ∧ x < W - k ∧ (∀ u ∈ N, u % m ≠ x % m) ∧ P x ∧ ¬Q (x - m)) →
      (X.card : ℤ) ≤ Psi)
    (hs : 0 ≤ s) (R : Finset ℤ) (f : ℤ → ℤ) (hf : ∀ i ∈ R, ∀ j ∈ R, f i % m = f j % m → i = j)
    (hsR : s ≤ R.card)
    (hR : ∀ i ∈ R, 0 ≤ f i ∧ f i ≤ Y ∧ (∀ u ∈ N, u % m ≠ f i % m) ∧ (f i ≤ W → P (f i) ∧ ¬Q (f i - m))) :
    s * (W - k - Y) ≤ m * Psi := by
  have h0 : 0 ≤ Psi := by simpa using hX ∅ (by simp)
  by_cases h : 0 < W - k - Y
  · obtain ⟨X, hX1, hX2⟩ := schet hm R f Y (W - k) s hf (fun i hi => (hR i hi).2.1) hsR h
    have h1 : (X.card : ℤ) ≤ Psi := by
      refine hX X fun x hx => ?_
      obtain ⟨x1, i, hi, j, rfl⟩ := hX1 x hx
      obtain ⟨r1, r2, r3, r4⟩ := hR i hi
      have hjm : 0 ≤ (j : ℤ) * m := mul_nonneg (by positivity) (by omega)
      obtain ⟨r5, r6⟩ := r4 (by linarith)
      obtain ⟨c1, c2⟩ := cepochka hm hN hk r1 r3 r5 r6 j (by linarith)
      exact ⟨by linarith, x1, by rwa [Int.add_mul_emod_self_right], c1, c2⟩
    exact hX2.trans (mul_le_mul_of_nonneg_left h1 (by omega))
  · exact (mul_nonpos_of_nonneg_of_nonpos hs (by omega)).trans (mul_nonneg (by omega) h0)

/-! ## Случай 1: в промежутке есть столбец -/

/-- Наименьший столбец промежутка не дальше `h + m`: иначе каждая из t строк даёт потерю. -/
private theorem blizko {A P Q : ℤ → Prop} {W m G h v : ℤ} {N L₁ I : Finset ℤ} (hm : 1 ≤ m) (h2 : 2 * m ≤ h)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → Chisto A P Q u)
    (hk : ∀ u, A u → P (u + m) ∨ Q (u - m))
    (hI : ∀ i ∈ I, 0 ≤ i ∧ i < m ∧ ∀ u, A u → P (u + i) ∨ Q (u - i)) (h0 : (0 : ℤ) ∈ I)
    (hL : ∀ y, h < y → y < G → P y → y ∈ L₁)
    (hv : A v) (hvW : v ≤ W) (hv1 : h + m < v) (hv2 : v < G - h) (hmin : ∀ u, h < u → u < v → ¬A u) :
    I.card ≤ L₁.card + N.card := by
  have hmI : m ∉ I.erase 0 := fun h => by have := (hI m (mem_of_mem_erase h)).2.1; omega
  have hc : (insert m (I.erase 0)).card = I.card := by
    rw [card_insert_of_notMem hmI, card_erase_add_one h0]
  have hsub : insert m (I.erase 0) ⊆ L₁.image (· - v) ∪ N.image (v - ·) := by
    intro i hi
    have hi' : 1 ≤ i ∧ i ≤ m ∧ (P (v + i) ∨ Q (v - i)) := by
      rcases mem_insert.1 hi with rfl | hi
      · exact ⟨hm, le_rfl, hk v hv⟩
      · obtain ⟨i0, i1⟩ := mem_erase.1 hi
        obtain ⟨i2, i3, i4⟩ := hI i i1
        exact ⟨by omega, by omega, i4 v hv⟩
    obtain ⟨i1, i2, i3 | i3⟩ := hi'
    · exact mem_union_left _ (mem_image.2 ⟨_, hL _ (by omega) (by omega) i3, by ring⟩)
    · refine mem_union_right _ (mem_image.2 ⟨v - i, ?_, by ring⟩)
      by_contra hn
      exact hmin (v - i) (by omega) (by omega) ((hN _ (by omega) (by omega) hn).raznost i3)
  rw [← hc]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

/-- Хороший номер строки запускает цепочку из места `G + v - i`. -/
private theorem nachalo1 {A P Q : ℤ → Prop} {W m G h v i : ℤ} {N L₁ L₂ : Finset ℤ} (h2 : 2 * m ≤ h)
    (hG : 2 * h + m < G)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → Chisto A P Q u)
    (hk : ∀ u, A u → P (u + m) ∨ Q (u - m)) (hkG : ∀ u, A u → P (u + G) ∨ Q (u - G))
    (hL₁ : ∀ y, h < y → y < G → P y → y ∈ L₁) (hL₂ : ∀ y, h < y → y < G → Q (-y) → y ∈ L₂)
    (hvW : v ≤ W) (hv1 : h < v) (hv2 : v ≤ h + m)
    (i0 : 0 ≤ i) (i1 : i < m) (hi : P (v + i) ∨ Q (v - i))
    (b1 : v + i ∉ L₁) (b2 : v - i + m ∉ L₁) (b3 : G - v + i ∉ L₂) (b4 : G - v + i + m ∉ L₂)
    (b5 : ∀ u ∈ N, u % m ≠ (v - i) % m) (b6 : ∀ u ∈ N, u % m ≠ (G + v - i) % m) (hW : G + v - i ≤ W) :
    P (G + v - i) ∧ ¬Q (G + v - i - m) := by
  have r1 : ¬P (v + i) := fun h => b1 (hL₁ _ (by omega) (by omega) h)
  have r2 : ¬P (v - i + m) := fun h => b2 (hL₁ _ (by omega) (by omega) h)
  have r3 : ¬Q (v - i - G) := fun h => b3 (hL₂ _ (by omega) (by omega) (by
    rwa [show -(G - v + i) = v - i - G by ring]))
  have r4 : ¬Q (v - i - m - G) := fun h => b4 (hL₂ _ (by omega) (by omega) (by
    rwa [show -(G - v + i + m) = v - i - m - G by ring]))
  have r5 : v - i ∉ N := fun h => b5 _ h rfl
  have r6 : v - i - m ∉ N := fun h => b5 _ h (Int.sub_emod_right _ _)
  have r7 : G + v - i - m ∉ N := fun h => b6 _ h (Int.sub_emod_right _ _)
  have a1 : A (v - i) := (hN _ (by omega) (by omega) r5).raznost (hi.resolve_left r1)
  have a2 : A (v - i - m) := (hN _ (by omega) (by omega) r6).raznost ((hk _ a1).resolve_left r2)
  have p1 := (hkG _ a1).resolve_right r3
  have p2 := (hkG _ a2).resolve_right r4
  rw [show v - i + G = G + v - i by ring] at p1
  rw [show v - i - m + G = G + v - i - m by ring] at p2
  exact ⟨p1, ((hN _ (by omega) (by omega) r7).summa p2).2⟩

private theorem sluchaj1 {A P Q : ℤ → Prop} {W m k Psi s G h v : ℤ} {N L₁ L₂ I : Finset ℤ} (hm : 1 ≤ m)
    (hk0 : 0 ≤ k) (h2 : 2 * m ≤ h) (hG : 2 * h + m < G)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → Chisto A P Q u)
    (hk : ∀ u, A u → P (u + m) ∨ Q (u - m)) (hkG : ∀ u, A u → P (u + G) ∨ Q (u - G))
    (hI : ∀ i ∈ I, 0 ≤ i ∧ i < m ∧ ∀ u, A u → P (u + i) ∨ Q (u - i))
    (hL₁ : ∀ y, h < y → y < G → P y → y ∈ L₁) (hL₂ : ∀ y, h < y → y < G → Q (-y) → y ∈ L₂)
    (hX : ∀ X : Finset ℤ, (∀ x ∈ X, 0 ≤ x ∧ x < W - k ∧ (∀ u ∈ N, u % m ≠ x % m) ∧ P x ∧ ¬Q (x - m)) →
      (X.card : ℤ) ≤ Psi)
    (hs : 0 ≤ s) (hst : s + 2 * (N.card + L₁.card + L₂.card) ≤ I.card)
    (hv : A v) (hvW : v ≤ W) (hv1 : h < v) (hv2 : v ≤ h + m) :
    s * (W - k - (G + h + m)) ≤ m * Psi := by
  let F : Finset ℤ → (ℤ → ℤ) → Finset ℤ := fun M g => I.filter fun i => ∃ u ∈ M, u % m = g i % m
  have hF : ∀ (M : Finset ℤ) (g : ℤ → ℤ), (∀ i j, g i - g j = i - j ∨ g i - g j = j - i) →
      (F M g).card ≤ M.card := by
    intro M g hg
    refine porcha I M m g fun i hi j hj e => ?_
    have h1 := hI i hi
    have h2 := hI j hj
    have h3 := hg i j
    have h4 := odin_ostatok e (by omega) (by omega)
    omega
  have c1 := hF L₁ (fun i => v + i) (fun i j => by omega)
  have c2 := hF L₁ (fun i => v - i + m) (fun i j => by omega)
  have c3 := hF L₂ (fun i => G - v + i) (fun i j => by omega)
  have c4 := hF L₂ (fun i => G - v + i + m) (fun i j => by omega)
  have c5 := hF N (fun i => v - i) (fun i j => by omega)
  have c6 := hF N (fun i => G + v - i) (fun i j => by omega)
  let Z := F L₁ (fun i => v + i) ∪ (F L₁ (fun i => v - i + m) ∪ (F L₂ (fun i => G - v + i) ∪
    (F L₂ (fun i => G - v + i + m) ∪ (F N (fun i => v - i) ∪ F N (fun i => G + v - i)))))
  have hZ : Z.card ≤ 2 * (N.card + L₁.card + L₂.card) := by
    have u1 := card_union_le (F N (fun i => v - i)) (F N (fun i => G + v - i))
    have u2 := card_union_le (F L₂ (fun i => G - v + i + m)) (F N (fun i => v - i) ∪ F N (fun i => G + v - i))
    have u3 := card_union_le (F L₂ (fun i => G - v + i))
      (F L₂ (fun i => G - v + i + m) ∪ (F N (fun i => v - i) ∪ F N (fun i => G + v - i)))
    have u4 := card_union_le (F L₁ (fun i => v - i + m)) (F L₂ (fun i => G - v + i) ∪
      (F L₂ (fun i => G - v + i + m) ∪ (F N (fun i => v - i) ∪ F N (fun i => G + v - i))))
    have u5 : Z.card ≤ _ := card_union_le (F L₁ (fun i => v + i)) _
    omega
  have hR : (I.card : ℤ) ≤ (I \ Z).card + Z.card := by
    have := card_le_card_sdiff_add_card (s := I) (t := Z)
    exact_mod_cast this
  refine itog hm hk0 hN hk hX hs (I \ Z) (fun i => G + v - i) ?_ (by omega) ?_
  · intro i hi j hj e
    have h1 := hI i (mem_sdiff.1 hi).1
    have h2 := hI j (mem_sdiff.1 hj).1
    have h4 := odin_ostatok e (by omega) (by omega)
    omega
  · intro i hi
    obtain ⟨hi, hz⟩ := mem_sdiff.1 hi
    obtain ⟨i0, i1, i2⟩ := hI i hi
    simp only [Z, F, mem_union, mem_filter, hi, true_and, not_or, not_exists, not_and] at hz
    obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz
    refine ⟨by omega, by omega, z6, fun hW => ?_⟩
    exact nachalo1 h2 hG hN hk hkG hL₁ hL₂ hvW hv1 hv2 i0 i1 (i2 v hv) (fun h => z1 _ h rfl)
      (fun h => z2 _ h rfl) (fun h => z3 _ h rfl) (fun h => z4 _ h rfl) z5 z6 hW

/-! ## Случай 2: промежуток пуст -/

private theorem sluchaj2 {A P Q : ℤ → Prop} {W m k Psi s G h v : ℤ} {N I : Finset ℤ} (hm : 1 ≤ m)
    (hk0 : 0 ≤ k) (h2 : 2 * m ≤ h) (hG : 2 * h + m < G)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → Chisto A P Q u)
    (hk : ∀ u, A u → P (u + m) ∨ Q (u - m))
    (hI : ∀ i ∈ I, 0 ≤ i ∧ i < m ∧ ∀ u, A u → P (u + i) ∨ Q (u - i))
    (hX : ∀ X : Finset ℤ, (∀ x ∈ X, 0 ≤ x ∧ x < W - k ∧ (∀ u ∈ N, u % m ≠ x % m) ∧ P x ∧ ¬Q (x - m)) →
      (X.card : ℤ) ≤ Psi)
    (hs : 0 ≤ s) (hst : s + 1 + 2 * N.card ≤ I.card)
    (hv : A v) (hvW : v ≤ W) (hv1 : G - h ≤ v) (hmin : ∀ u, h < u → u < v → ¬A u) :
    s * (W - k - (v + m - 1)) ≤ m * Psi := by
  let F : (ℤ → ℤ) → Finset ℤ := fun g => I.filter fun i => ∃ u ∈ N, u % m = g i % m
  have hF : ∀ g : ℤ → ℤ, (∀ i j, g i - g j = i - j ∨ g i - g j = j - i) → (F g).card ≤ N.card := by
    intro g hg
    refine porcha I N m g fun i hi j hj e => ?_
    have h1 := hI i hi
    have h2 := hI j hj
    have h3 := hg i j
    have h4 := odin_ostatok e (by omega) (by omega)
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
  refine itog hm hk0 hN hk hX hs (I \ Z) (fun i => v + i) ?_ (by omega) ?_
  · intro i hi j hj e
    have h1 := hI i (mem_sdiff.1 hi).1
    have h2 := hI j (mem_sdiff.1 hj).1
    have h4 := odin_ostatok e (by omega) (by omega)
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

/-! ## Потери нижней и левой стороны -/

private theorem ind_ne {S : Finset ℤ} {x : ℤ} (h : x ∉ S) : ind S x = 0 := ite_eq_right h

private theorem ind_da {S : Finset ℤ} {x : ℤ} (h : x ∈ S) : ind S x = 1 := ite_eq_left h

private theorem summa_ind (T S : Finset ℤ) (g : ℤ → ℤ) :
    ∑ y ∈ T, ind S (g y) = ((T.filter fun y => g y ∈ S).card : ℤ) := by
  simp only [ind, sum_boole]

/-- Места с потерями на строке не больше суммы потерь. -/
private theorem mest_ne_bolshe (T : Finset ℤ) (g : ℤ → ℤ) (h : ∀ u ∈ T, 0 ≤ g u) :
    ((T.filter fun u => g u ≠ 0).card : ℤ) ≤ ∑ u ∈ T, g u := by
  calc ((T.filter fun u => g u ≠ 0).card : ℤ) = ∑ u ∈ T.filter (fun u => g u ≠ 0), 1 := by simp
    _ ≤ ∑ u ∈ T.filter (fun u => g u ≠ 0), g u := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨u1, u2⟩ := mem_filter.1 hu
        have := h u u1
        omega
    _ ≤ ∑ u ∈ T, g u := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u hu _ => h u hu

private theorem poteri {A B S D : Finset ℤ} {a b p G h : ℤ} (hK : KrayChast) (hN : Nakryto A B S D)
    (hA : Kraya A a b) (hab : a < b) (hp : p ∈ B) (hpG : p + G ∈ B) (hh : 0 ≤ h) (hG : 0 < G)
    (hpr : ∀ y ∈ B, p + h < y → p + G ≤ y) :
    (∀ x ∈ Icc a b, 0 ≤ otkl A S D p x) ∧
    ∑ x ∈ Icc a b, otkl A S D p x + ((Ioo h G).filter fun y => a + p + y ∈ S).card
      + ((Ioo h G).filter fun y => p - a - -y ∈ D).card
      ≤ 2 * (zapas A B S D + (B.filter (· < p)).card) := by
  let B' := B.filter (p ≤ ·)
  have hp' : p ∈ B' := mem_filter.2 ⟨hp, le_rfl⟩
  have hN' : Nakryto A B' S D := fun x hx w hw => hN x hx w (mem_filter.1 hw).1
  obtain ⟨c, hc⟩ : ∃ c, c = B.max' ⟨p, hp⟩ := ⟨_, rfl⟩
  have hB : Kraya B' p c :=
    { levyj := hp'
      pravyj := by rw [hc]; exact mem_filter.2 ⟨max'_mem _ _, le_max' _ _ hp⟩
      mezhdu := fun w hw => ⟨(mem_filter.1 hw).2, by rw [hc]; exact le_max' _ _ (mem_filter.1 hw).1⟩ }
  have hGc : p + G ≤ c := by rw [hc]; exact le_max' _ _ hpG
  have hz : zapas A B' S D = zapas A B S D + (B.filter (· < p)).card := by
    have h := card_filter_add_card_filter_not (s := B) (p ≤ ·)
    simp only [not_le] at h
    simp only [zapas, B']
    omega
  obtain ⟨k1, k2⟩ := hK A B' S D a b p c hN' hA hB hab (by omega)
  have niz : ∀ x, poterya A B' S D (x, p) = otkl A S D p x := fun x => by
    simp only [poterya, otkl, ind_da hp', mul_one]
  have lev : ∀ y ∈ Ioo h G, poterya A B' S D (a, p + y) = ind S (a + p + y) + ind D (p - a - -y) := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_Ioo.1 hy
    have hn : p + y ∉ B' := fun h => by have := hpr _ (mem_filter.1 h).1 (by omega); omega
    simp only [poterya, ind_ne hn, mul_zero, sub_zero]
    rw [show a + (p + y) = a + p + y by ring, show p + y - a = p - a - -y by ring]
  let T₁ := (Icc a b).image fun x => (x, p)
  let T₂ := (Ioo h G).image fun y => (a, p + y)
  have t1 : T₁ ⊆ granitsa a b p c := by
    intro P hP
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hP
    exact mem_filter.2 ⟨mem_product.2 ⟨hx, mem_Icc.2 ⟨le_rfl, by omega⟩⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  have t2 : T₂ ⊆ granitsa a b p c := by
    intro P hP
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hP
    obtain ⟨y1, y2⟩ := mem_Ioo.1 hy
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨le_rfl, hab.le⟩, mem_Icc.2 ⟨by simp only; omega,
      by simp only; omega⟩⟩, Or.inl rfl⟩
  have t3 : Disjoint T₁ T₂ := by
    rw [disjoint_left]
    intro P h1 h2
    obtain ⟨x, _, rfl⟩ := mem_image.1 h1
    obtain ⟨y, hy, e⟩ := mem_image.1 h2
    have := (mem_Ioo.1 hy).1
    have := congrArg Prod.snd e
    simp only at this
    omega
  have s1 : ∑ P ∈ T₁, poterya A B' S D P = ∑ x ∈ Icc a b, otkl A S D p x := by
    rw [sum_image fun x _ x' _ e => congrArg Prod.fst e]
    exact sum_congr rfl fun x _ => niz x
  have s2 : ∑ P ∈ T₂, poterya A B' S D P = ((Ioo h G).filter fun y => a + p + y ∈ S).card
      + ((Ioo h G).filter fun y => p - a - -y ∈ D).card := by
    rw [sum_image fun x _ x' _ e => add_left_cancel (congrArg Prod.snd e), sum_congr rfl lev, sum_add_distrib,
      summa_ind, summa_ind]
  have s3 := k2 (T₁ ∪ T₂) (union_subset t1 t2)
  rw [sum_union t3, s1, s2, hz] at s3
  refine ⟨fun x hx => ?_, by linarith⟩
  rw [← niz]
  exact k1 _ (t1 (mem_image.2 ⟨x, hx, rfl⟩))

/-! ## Перевод в отступы и сборка -/

/-- Отклонение ноль значит чистое место. -/
private theorem chisto_iz_otkl {A S D : Finset ℤ} {a p u : ℤ} (h : otkl A S D p (a + u) = 0) :
    Chisto (fun u => a + u ∈ A) (fun u => a + p + u ∈ S) (fun u => p - a - u ∈ D) u := by
  unfold otkl ind at h
  rw [show a + u + p = a + p + u by ring, show p - (a + u) = p - a - u by ring] at h
  unfold Chisto
  by_cases h1 : a + u ∈ A <;> by_cases h2 : a + p + u ∈ S <;> by_cases h3 : p - a - u ∈ D <;>
    simp [h1, h2, h3] at h ⊢

/-- Клетка строки `p + i` в отступах. -/
private theorem kletka {A B S D : Finset ℤ} (hN : Nakryto A B S D) {a p i : ℤ} (hi : p + i ∈ B) (u : ℤ)
    (hu : a + u ∈ A) : a + p + (u + i) ∈ S ∨ p - a - (u - i) ∈ D := by
  have := hN _ hu _ hi
  rwa [show a + u + (p + i) = a + p + (u + i) by ring, show p + i - (a + u) = p - a - (u - i) by ring] at this

/-- Оценка перелива в отступах. -/
private theorem pereliv_otstupy {k : ℕ} {A S D : Finset ℤ} {a b p m Psi : ℤ}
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
private theorem dva_kuska {A : Finset ℤ} {a b h v : ℤ} (hh : 0 ≤ h) (hv : v ≤ b)
    (hA : ∀ x ∈ A, (a ≤ x ∧ x ≤ a + h) ∨ (v ≤ x ∧ x ≤ b)) : (A.card : ℤ) ≤ (h + 1) + (b - v + 1) := by
  have h1 : A ⊆ Icc a (a + h) ∪ Icc v b := fun x hx =>
    mem_union.2 ((hA x hx).imp (fun h => mem_Icc.2 h) (fun h => mem_Icc.2 h))
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [Int.card_Icc, Int.card_Icc] at h2
  omega

theorem lemma_g (h1 : KrayChast) : LemmaG := by
  intro k A B S D a b p m G h Lb Psi s hN hA hkA hp hpm hpG hm h2m hG hpr hLb hs hs1 hs2 hP hq
  have hPsi : 0 ≤ Psi := by simpa using hP ∅ (by simp)
  have hkh : h + m + 2 ≤ k := by
    by_contra hn
    have : s * (k - h - m - 2) < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
    have := mul_nonneg (by omega : 0 ≤ m) hPsi
    omega
  have hkA' : 2 * (k : ℤ) ≤ A.card := by exact_mod_cast hkA
  have hab : a < b := by
    have := dva_kuska (A := A) (a := a) (b := b) (h := 0) (v := a) le_rfl (hA.mezhdu b hA.pravyj).1
      (fun x hx => Or.inr (hA.mezhdu x hx))
    omega
  obtain ⟨o1, o2⟩ := poteri h1 hN hA hab hp hpG (by omega) (by omega) hpr
  -- три вида потерь
  let N := (Icc 0 (b - a)).filter fun u => otkl A S D p (a + u) ≠ 0
  let L₁ := (Ioo h G).filter fun y => a + p + y ∈ S
  let L₂ := (Ioo h G).filter fun y => p - a - -y ∈ D
  let I := (B.filter fun y => p ≤ y ∧ y < p + m).image (· - p)
  have hNs : (N.card : ℤ) ≤ ∑ x ∈ Icc a b, otkl A S D p x := by
    refine le_trans (le_of_eq ?_) (mest_ne_bolshe (Icc a b) (otkl A S D p) o1)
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
  rw [← hIc] at hs1 hs2
  have hI0 : (0 : ℤ) ∈ I := mem_image.2 ⟨p, mem_filter.2 ⟨hp, le_rfl, by omega⟩, by ring⟩
  let A₀ : ℤ → Prop := fun u => a + u ∈ A
  let P : ℤ → Prop := fun u => a + p + u ∈ S
  let Q : ℤ → Prop := fun u => p - a - u ∈ D
  have hI : ∀ i ∈ I, 0 ≤ i ∧ i < m ∧ ∀ u, A₀ u → P (u + i) ∨ Q (u - i) := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
    obtain ⟨y1, y2, y3⟩ := mem_filter.1 hy
    refine ⟨by omega, by omega, fun u hu => ?_⟩
    exact kletka hN (by rwa [show p + (y - p) = y by ring]) u hu
  have hC : ∀ u, 0 ≤ u → u ≤ b - a → u ∉ N → Chisto A₀ P Q u := by
    intro u u1 u2 u3
    refine chisto_iz_otkl ?_
    by_contra hn
    exact u3 (mem_filter.2 ⟨mem_Icc.2 ⟨u1, u2⟩, hn⟩)
  have hk : ∀ u, A₀ u → P (u + m) ∨ Q (u - m) := kletka hN hpm
  have hkG : ∀ u, A₀ u → P (u + G) ∨ Q (u - G) := kletka hN hpG
  have hL₁ : ∀ y, h < y → y < G → P y → y ∈ L₁ := fun y y1 y2 y3 => mem_filter.2 ⟨mem_Ioo.2 ⟨y1, y2⟩, y3⟩
  have hL₂ : ∀ y, h < y → y < G → Q (-y) → y ∈ L₂ := fun y y1 y2 y3 => mem_filter.2 ⟨mem_Ioo.2 ⟨y1, y2⟩, y3⟩
  have hX := pereliv_otstupy hP
  have hpot : (N.card : ℤ) + L₁.card + L₂.card ≤ 2 * (zapas A B S D + (B.filter (· < p)).card) := by
    linarith
  -- наименьший столбец правее a + h
  have hne : (A.filter (a + h < ·)).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hn
    have := dva_kuska (A := A) (a := a) (b := b) (h := h) (v := b) (by omega) le_rfl
      (fun x hx => Or.inl ⟨(hA.mezhdu x hx).1, not_lt.1 (hn hx)⟩)
    omega
  obtain ⟨w, hw, hwm⟩ := exists_min_image _ id hne
  obtain ⟨w1, w2⟩ := mem_filter.1 hw
  have w3 := (hA.mezhdu w w1).2
  have hv : A₀ (w - a) := by change a + (w - a) ∈ A; rwa [show a + (w - a) = w by ring]
  have hmin : ∀ u, h < u → u < w - a → ¬A₀ u := fun u u1 u2 u3 => by
    have := hwm (a + u) (mem_filter.2 ⟨u3, by omega⟩)
    simp only [id] at this
    omega
  by_cases hsl : w - a < G - h
  · have hbl : w - a ≤ h + m := by
      by_contra hn
      have := blizko hm h2m hC hk hI hI0 hL₁ hv (by omega) (by omega) hsl hmin
      omega
    have := sluchaj1 (Psi := Psi) (s := s) hm (Int.natCast_nonneg k) h2m hG hC hk hkG hI hL₁ hL₂ hX (by omega) (by omega) hv (by omega)
      (by omega) hbl
    rwa [show b - a - k - (G + h + m) = b - a - k - G - h - m by ring] at this
  · exfalso
    have h3 := sluchaj2 (Psi := Psi) (s := s) hm (Int.natCast_nonneg k) h2m hG hC hk hI hX (by omega) (by omega) hv (by omega)
      (not_lt.1 hsl) hmin
    have h4 := le_of_mul_le_mul_left (h3.trans hq) (by omega)
    have h5 := dva_kuska (A := A) (a := a) (b := b) (h := h) (v := w) (by omega) w3 (fun x hx => by
      have := hA.mezhdu x hx
      by_cases hx' : x ≤ a + h
      · exact Or.inl ⟨this.1, hx'⟩
      · exact Or.inr ⟨hwm x (mem_filter.2 ⟨hx, not_le.1 hx'⟩), this.2⟩)
    omega

#print axioms lemma_g

end Granica.Porog
