import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Granica.Porog.Osnova7

/-!
# Лемма G*: промежуток между строками (porog400.md, раздел 6, шаги 2-4)

Перелив считается по местам, где класс чист справа, от `x - m` до `b`. Требовать чистоты всего класса нельзя:
тогда потеря внизу левее цепочки портит и свой номер, и чужой класс, и счёт неверен.

Отступы: столбец `x = a + u`, строка `y = p + i`. `P u`: сумма `a+p+u` занята, `Q u`: разность `p-a-u` занята.
`N` места с потерями на строке `p`, `L₁` и `L₂` потери левой стороны (суммы и разности) на высотах от `h` до `G`,
`w` отступ столбца `v`, `d` расстояние от `p` до одной из строк, не больше `m`.
-/

namespace Granica.Porog

open Finset

/-! ## Остатки -/

private theorem ostatok_z {m x y : ℤ} (h : x % m = y % m) (h1 : x - y < m) (h2 : y - x < m) :
    x = y := by
  have hd : m ∣ y - x := Int.ModEq.dvd h
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, h2⟩)
  omega

/-! ## Цепочка и счёт -/

/-- На чистом месте свободный столбец накрыт ровно один раз, занятый ни разу. -/
private def ChistoZ (A P Q : ℤ → Prop) (u : ℤ) : Prop :=
  (A u → (P u ∧ ¬Q u) ∨ (¬P u ∧ Q u)) ∧ (¬A u → ¬P u ∧ ¬Q u)

private theorem ChistoZ.summa {A P Q : ℤ → Prop} {u : ℤ} (h : ChistoZ A P Q u) (hP : P u) : A u ∧ ¬Q u := by
  unfold ChistoZ at h; tauto

private theorem ChistoZ.raznost {A P Q : ℤ → Prop} {u : ℤ} (h : ChistoZ A P Q u) (hQ : Q u) : A u := by
  unfold ChistoZ at h; tauto

/-- Вправо по классу, чистому от `y - m`, все места накрыты суммами, а не разностями. -/
private theorem cepochka_z {A P Q : ℤ → Prop} {W m : ℤ} {N : Finset ℤ} (hm : 1 ≤ m)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → ChistoZ A P Q u)
    (hk : ∀ u, A u → P (u + m) ∨ Q (u - m)) {y : ℤ} (hy : 0 ≤ y)
    (hc : ∀ u ∈ N, u % m = y % m → u < y - m) (h0 : P y) (h1 : ¬Q (y - m)) :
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
    have hz : y + j * m ∉ N := fun h => by
      have := hc _ h (Int.add_mul_emod_self_right _ _ _)
      linarith
    obtain ⟨hA, hQ⟩ := (hN _ (by linarith) (by linarith) hz).summa i1
    rw [add_sub_cancel_right]
    exact ⟨(hk _ hA).resolve_right i2, hQ⟩

/-- Если классов хотя бы `s` и все начинаются не правее `Y`, мест левее `M` в них не меньше s(M-Y)/m. -/
private theorem schet_z {m : ℤ} (hm : 1 ≤ m) (R : Finset ℤ) (f : ℤ → ℤ) (Y M s : ℤ)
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
private theorem itog_z {A P Q : ℤ → Prop} {W m k Psi s Y : ℤ} {N : Finset ℤ} (hm : 1 ≤ m)
    (hk0 : 0 ≤ k)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → ChistoZ A P Q u)
    (hk : ∀ u, A u → P (u + m) ∨ Q (u - m))
    (hX : ∀ X : Finset ℤ, (∀ x ∈ X, 0 ≤ x - m ∧ x < W - k ∧ (∀ u ∈ N, u % m = x % m → u < x - m) ∧
      P x ∧ ¬Q (x - m)) → (X.card : ℤ) ≤ Psi)
    (hs : 0 ≤ s) (R : Finset ℤ) (f : ℤ → ℤ) (hf : ∀ i ∈ R, ∀ j ∈ R, f i % m = f j % m → i = j)
    (hsR : s ≤ R.card)
    (hR : ∀ i ∈ R, 0 ≤ f i - m ∧ f i ≤ Y ∧ (∀ u ∈ N, u % m = f i % m → u < f i - m) ∧
      (f i ≤ W → P (f i) ∧ ¬Q (f i - m))) :
    s * (W - k - Y) ≤ m * Psi := by
  have h0 : 0 ≤ Psi := by simpa using hX ∅ (by simp)
  by_cases h : 0 < W - k - Y
  · obtain ⟨X, hX1, hX2⟩ := schet_z hm R f Y (W - k) s hf (fun i hi => (hR i hi).2.1) hsR h
    have h1 : (X.card : ℤ) ≤ Psi := by
      refine hX X fun x hx => ?_
      obtain ⟨x1, i, hi, j, rfl⟩ := hX1 x hx
      obtain ⟨r1, r2, r3, r4⟩ := hR i hi
      have hjm : 0 ≤ (j : ℤ) * m := mul_nonneg (by positivity) (by omega)
      obtain ⟨r5, r6⟩ := r4 (by linarith)
      obtain ⟨c1, c2⟩ := cepochka_z hm hN hk (by omega) r3 r5 r6 j (by linarith)
      refine ⟨by linarith, x1, fun u hu e => ?_, c1, c2⟩
      rw [Int.add_mul_emod_self_right] at e
      have := r3 u hu e
      linarith
    exact hX2.trans (mul_le_mul_of_nonneg_left h1 (by omega))
  · exact (mul_nonpos_of_nonneg_of_nonpos hs (by omega)).trans (mul_nonneg (by omega) h0)

/-! ## Годные номера -/

/-- Номер `i` годен для расстояния `d`. -/
private def Goden (A Q : ℤ → Prop) (N : Finset ℤ) (G w d i : ℤ) : Prop :=
  A (w - i) ∧ A (w - i - d) ∧ ¬Q (w - i - G) ∧ ¬Q (w - i - d - G) ∧
    ∀ u ∈ N, u % d = (G + w - i) % d → u < G + w - i - d

/-- Годные номера запускают цепочки из мест `G + w - i`. -/
private theorem godnye_z {A P Q : ℤ → Prop} {W k Psi s G w d Y : ℤ} {N R : Finset ℤ} (hd : 1 ≤ d)
    (hk0 : 0 ≤ k) (hw : 0 ≤ w) (hG : 2 * d ≤ G) (hY : G + w ≤ Y)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → ChistoZ A P Q u)
    (hk : ∀ u, A u → P (u + d) ∨ Q (u - d)) (hkG : ∀ u, A u → P (u + G) ∨ Q (u - G))
    (hX : ∀ X : Finset ℤ, (∀ x ∈ X, 0 ≤ x - d ∧ x < W - k ∧ (∀ u ∈ N, u % d = x % d → u < x - d) ∧
      P x ∧ ¬Q (x - d)) → (X.card : ℤ) ≤ Psi)
    (hs : 0 ≤ s) (hR : ∀ i ∈ R, 0 ≤ i ∧ i < d ∧ Goden A Q N G w d i) (hsR : s ≤ R.card) :
    s * (W - k - Y) ≤ d * Psi := by
  refine itog_z hd hk0 hN hk hX hs R (fun i => G + w - i) ?_ hsR ?_
  · intro i hi j hj e
    have h1 := hR i hi
    have h2 := hR j hj
    have := ostatok_z e (by omega) (by omega)
    omega
  · intro i hi
    obtain ⟨i0, i1, g1, g2, g3, g4, g5⟩ := hR i hi
    refine ⟨by omega, by omega, g5, fun hW => ?_⟩
    have p1 := (hkG _ g1).resolve_right g3
    have p2 := (hkG _ g2).resolve_right g4
    rw [show w - i + G = G + w - i by ring] at p1
    rw [show w - i - d + G = G + w - i - d by ring] at p2
    have n1 : G + w - i - d ∉ N := fun h => lt_irrefl _ (g5 _ h (Int.sub_emod_right _ _))
    exact ⟨p1, ((hN _ (by omega) (by omega) n1).summa p2).2⟩

/-! ## Испорченные номера -/

/-- Место внизу `u` портит номер `i`: три непересекающихся участка. -/
private def PortitN (G w d i u : ℤ) : Prop :=
  u = w - i ∨ u = w - i - d ∨ (u % d = (G + w - i) % d ∧ G + w - i - d ≤ u)

/-- Испорченный номер получает потерю внизу, разность слева или сумму слева (двух видов). -/
private theorem isporchen_z {A P Q : ℤ → Prop} {W G h ms w d i : ℤ} {N L₁ L₂ : Finset ℤ}
    (h2 : 2 * d ≤ h) (hG : 2 * h + ms < G)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → ChistoZ A P Q u)
    (hk : ∀ u, A u → P (u + d) ∨ Q (u - d)) (hi : ∀ u, A u → P (u + i) ∨ Q (u - i))
    (hL₁ : ∀ y, h < y → y < G → P y → y ∈ L₁) (hL₂ : ∀ y, h < y → y < G → Q (-y) → y ∈ L₂)
    (hv : A w) (hw : w ≤ W) (hw1 : h < w) (hw2 : w ≤ h + ms) (i0 : 0 ≤ i) (i1 : i < d)
    (hg : ¬Goden A Q N G w d i) :
    (∃ u ∈ N, PortitN G w d i u) ∨ (∃ y ∈ L₂, y = G - w + i ∨ y = G - w + i + d) ∨
      (w + i ∈ L₁ ∧ ¬A (w - i)) ∨ (w - i + d ∈ L₁ ∧ A (w - i) ∧ ¬A (w - i - d)) := by
  by_cases a1 : A (w - i)
  · by_cases a2 : A (w - i - d)
    · by_cases q1 : Q (w - i - G)
      · exact Or.inr (Or.inl ⟨G - w + i, hL₂ _ (by omega) (by omega)
          (by rwa [show -(G - w + i) = w - i - G by ring]), Or.inl rfl⟩)
      by_cases q2 : Q (w - i - d - G)
      · exact Or.inr (Or.inl ⟨G - w + i + d, hL₂ _ (by omega) (by omega)
          (by rwa [show -(G - w + i + d) = w - i - d - G by ring]), Or.inr rfl⟩)
      by_cases c : ∃ u ∈ N, u % d = (G + w - i) % d ∧ G + w - i - d ≤ u
      · obtain ⟨u, hu, c1⟩ := c
        exact Or.inl ⟨u, hu, Or.inr (Or.inr c1)⟩
      · exact absurd ⟨a1, a2, q1, q2, fun u hu e => not_le.1 fun hl => c ⟨u, hu, e, hl⟩⟩ hg
    · by_cases n : w - i - d ∈ N
      · exact Or.inl ⟨_, n, Or.inr (Or.inl rfl)⟩
      · have := (hk _ a1).resolve_right fun q => a2 ((hN _ (by omega) (by omega) n).raznost q)
        exact Or.inr (Or.inr (Or.inr ⟨hL₁ _ (by omega) (by omega) this, a1, a2⟩))
  · by_cases n : w - i ∈ N
    · exact Or.inl ⟨_, n, Or.inl rfl⟩
    · have := (hi _ hv).resolve_right fun q => a1 ((hN _ (by omega) (by omega) n).raznost q)
      exact Or.inr (Or.inr (Or.inl ⟨hL₁ _ (by omega) (by omega) this, a1⟩))

/-- Потеря внизу портит не больше одного номера. -/
private theorem chislo_N {G w d : ℤ} {N T : Finset ℤ} (hG : 2 * d ≤ G) (hT : ∀ i ∈ T, 0 ≤ i ∧ i < d)
    (h : ∀ i ∈ T, ∃ u ∈ N, PortitN G w d i u) : T.card ≤ N.card := by
  refine card_le_card_of_forall_subsingleton (PortitN G w d) h fun u _ i hi j hj => ?_
  obtain ⟨i1, i2⟩ := hi
  obtain ⟨j1, j2⟩ := hj
  have hi' := hT i i1
  have hj' := hT j j1
  rcases i2 with i2 | i2 | ⟨i2, i3⟩ <;> rcases j2 with j2 | j2 | ⟨j2, j3⟩ <;> try omega
  have := ostatok_z (i2.symm.trans j2) (by omega) (by omega)
  omega

/-- Разность слева портит не больше одного номера. -/
private theorem chislo_D {G w d : ℤ} {L T : Finset ℤ} (hT : ∀ i ∈ T, 0 ≤ i ∧ i < d)
    (h : ∀ i ∈ T, ∃ y ∈ L, y = G - w + i ∨ y = G - w + i + d) : T.card ≤ L.card := by
  refine card_le_card_of_forall_subsingleton (fun i y => y = G - w + i ∨ y = G - w + i + d) h
    fun u _ i hi j hj => ?_
  obtain ⟨i1, i2⟩ := hi
  obtain ⟨j1, j2⟩ := hj
  have hi' := hT i i1
  have hj' := hT j j1
  change u = G - w + i ∨ u = G - w + i + d at i2
  change u = G - w + j ∨ u = G - w + j + d at j2
  omega

/-- Сумма слева портит не больше двух номеров. -/
private theorem chislo_S2 {w d : ℤ} {L T : Finset ℤ}
    (h : ∀ i ∈ T, w + i ∈ L ∨ w - i + d ∈ L) : T.card ≤ 2 * L.card := by
  have hs : T ⊆ L.image (· - w) ∪ L.image (w + d - ·) := fun i hi => by
    rcases h i hi with h | h
    · exact mem_union_left _ (mem_image.2 ⟨_, h, by ring⟩)
    · exact mem_union_right _ (mem_image.2 ⟨_, h, by ring⟩)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 : (L.image (· - w)).card ≤ L.card := card_image_le
  have h3 : (L.image (w + d - ·)).card ≤ L.card := card_image_le
  omega

/-- Если `w - d` столбец, то сумма слева портит не больше одного номера сверх испорченных снизу. -/
private theorem chislo_S1 {A P Q : ℤ → Prop} {W G w d : ℤ} {N L T : Finset ℤ} (hw0 : 2 * d ≤ w) (hw : w ≤ W)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → ChistoZ A P Q u)
    (hT : ∀ i ∈ T, 0 ≤ i ∧ i < d ∧ (∀ u, A u → P (u + i) ∨ Q (u - i)) ∧ ¬∃ u ∈ N, PortitN G w d i u)
    (hd : A (w - d))
    (h : ∀ i ∈ T, (w + i ∈ L ∧ ¬A (w - i)) ∨ (w - i + d ∈ L ∧ A (w - i) ∧ ¬A (w - i - d))) :
    T.card ≤ L.card := by
  -- два разных номера не делят одну сумму
  have hr : ∀ i ∈ T, ∀ j ∈ T, w + i = w - j + d → ¬A (w - i) → ¬A (w - j - d) → False := by
    intro i hi j hj e ai aj
    obtain ⟨i0, i1, _, i3⟩ := hT i hi
    obtain ⟨j0, j1, j2, j3⟩ := hT j hj
    rcases j2 _ hd with q | q
    · rw [show w - d + j = w - i by omega] at q
      exact ai ((hN _ (by omega) (by omega) fun n => i3 ⟨_, n, Or.inl rfl⟩).summa q).1
    · rw [show w - d - j = w - j - d by ring] at q
      exact aj ((hN _ (by omega) (by omega) fun n => j3 ⟨_, n, Or.inr (Or.inl rfl)⟩).raznost q)
  refine card_le_card_of_forall_subsingleton
    (fun i y => (y = w + i ∧ ¬A (w - i)) ∨ (y = w - i + d ∧ ¬A (w - i - d))) (fun i hi => ?_)
    fun u _ i hi j hj => ?_
  · rcases h i hi with ⟨h1, h2⟩ | ⟨h1, _, h2⟩
    · exact ⟨_, h1, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨_, h1, Or.inr ⟨rfl, h2⟩⟩
  · obtain ⟨i1, i2⟩ := hi
    obtain ⟨j1, j2⟩ := hj
    rcases i2 with ⟨i2, i3⟩ | ⟨i2, i3⟩ <;> rcases j2 with ⟨j2, j3⟩ | ⟨j2, j3⟩
    · omega
    · exact (hr i i1 j j1 (by omega) i3 j3).elim
    · exact (hr j j1 i i1 (by omega) j3 i3).elim
    · omega

/-- Каждый пропуск `τ > d` с `w - τ` не столбцом стоит потери внизу или суммы слева выше `w + d`. -/
private theorem propuski_z {A P Q : ℤ → Prop} {W G h ms w m d : ℤ} {N L₁ J : Finset ℤ}
    (h2 : 2 * m ≤ h) (hG : 2 * h + ms < G) (hd : 0 ≤ d)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → ChistoZ A P Q u)
    (hJ : ∀ j ∈ J, 0 ≤ j ∧ j ≤ m ∧ ∀ u, A u → P (u + j) ∨ Q (u - j))
    (hL₁ : ∀ y, h < y → y < G → P y → y ∈ L₁)
    (hv : A w) (hw : w ≤ W) (hw1 : h < w) (hw2 : w ≤ h + ms) (hp : ∀ j ∈ J, d < j → ¬A (w - j)) :
    (J.filter (d < ·)).card ≤ (L₁.filter (w + d < ·)).card + N.card := by
  have hs : J.filter (d < ·) ⊆ (L₁.filter (w + d < ·)).image (· - w) ∪ N.image (w - ·) := by
    intro j hj
    obtain ⟨j1, j2⟩ := mem_filter.1 hj
    obtain ⟨j3, j4, j5⟩ := hJ j j1
    by_cases n : w - j ∈ N
    · exact mem_union_right _ (mem_image.2 ⟨_, n, by ring⟩)
    · have := (j5 _ hv).resolve_right fun q => hp j j1 j2 ((hN _ (by omega) (by omega) n).raznost q)
      exact mem_union_left _ (mem_image.2 ⟨w + j, mem_filter.2 ⟨hL₁ _ (by omega) (by omega) this, by omega⟩,
        by ring⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

/-! ## Ядро -/

/-- Все шаги в отступах. `I` номера строк от 0 до `m`, `J` они же вместе с `m`. -/
private theorem yadro_z {A P Q : ℤ → Prop} {W k G h ms w m s QQ : ℤ} {Psi : ℤ → ℤ} {N L₁ L₂ I : Finset ℤ}
    (hk0 : 0 ≤ k) (h2 : 2 * m ≤ h) (hG : 2 * h + ms < G)
    (hN : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → ChistoZ A P Q u)
    (hkG : ∀ u, A u → P (u + G) ∨ Q (u - G))
    (hI : ∀ i ∈ I, 0 ≤ i ∧ i < m)
    (hJ : ∀ j ∈ insert m I, 0 ≤ j ∧ j ≤ m ∧ ∀ u, A u → P (u + j) ∨ Q (u - j))
    (hL₁ : ∀ y, h < y → y < G → P y → y ∈ L₁) (hL₂ : ∀ y, h < y → y < G → Q (-y) → y ∈ L₂)
    (hX : ∀ d ∈ insert m I, 1 ≤ d → (∀ X : Finset ℤ, (∀ x ∈ X, 0 ≤ x - d ∧ x < W - k ∧
      (∀ u ∈ N, u % d = x % d → u < x - d) ∧ P x ∧ ¬Q (x - d)) → (X.card : ℤ) ≤ Psi d) ∧ d * Psi d ≤ QQ)
    (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hst : s + N.card + 2 * (L₁.card + L₂.card) ≤ I.card ∨ s + 2 * N.card + (L₁.card + L₂.card) ≤ I.card)
    (hv : A w) (hw : w ≤ W) (hw1 : h < w) (hw2 : w ≤ h + ms) :
    s * (W - k - (G + h + ms)) ≤ QQ := by
  classical
  -- достаточно найти расстояние, для которого годных номеров не меньше `s`
  suffices ∃ d ∈ insert m I, 1 ≤ d ∧
      s ≤ ((I.filter (· < d)).filter fun i => Goden A Q N G w d i).card by
    obtain ⟨d, hd, d1, hsd⟩ := this
    obtain ⟨x1, x2⟩ := hX d hd d1
    obtain ⟨_, d2, d3⟩ := hJ d hd
    refine (godnye_z (w := w) d1 hk0 (by omega) (by omega) (by omega) hN d3 hkG x1 (by omega) (fun i hi => ?_) hsd).trans x2
    obtain ⟨i1, i2⟩ := mem_filter.1 hi
    obtain ⟨i3, i4⟩ := mem_filter.1 i1
    exact ⟨(hI i i3).1, i4, i2⟩
  -- испорченные номера для расстояния `d`
  let Z : ℤ → Finset ℤ := fun d => (I.filter (· < d)).filter fun i => ¬Goden A Q N G w d i
  have hZ : ∀ d, ∀ i ∈ Z d, i ∈ I ∧ 0 ≤ i ∧ i < d ∧ ¬Goden A Q N G w d i := fun d i hi => by
    obtain ⟨i1, i2⟩ := mem_filter.1 hi
    obtain ⟨i3, i4⟩ := mem_filter.1 i1
    exact ⟨i3, (hI i i3).1, i4, i2⟩
  have hgz : ∀ d, ((I.filter (· < d)).filter fun i => Goden A Q N G w d i).card + (Z d).card
      = (I.filter (· < d)).card := fun d => card_filter_add_card_filter_not _
  let ZN : ℤ → Finset ℤ := fun d => (Z d).filter fun i => ∃ u ∈ N, PortitN G w d i u
  let ZD : ℤ → Finset ℤ := fun d => (Z d).filter fun i => ∃ y ∈ L₂, y = G - w + i ∨ y = G - w + i + d
  let ZS : ℤ → Finset ℤ := fun d => (Z d).filter fun i => (¬∃ u ∈ N, PortitN G w d i u) ∧
    ((w + i ∈ L₁ ∧ ¬A (w - i)) ∨ (w - i + d ∈ L₁ ∧ A (w - i) ∧ ¬A (w - i - d)))
  have hsum : ∀ d ∈ insert m I, (Z d).card ≤ N.card + L₂.card + (ZS d).card := by
    intro d hd
    obtain ⟨_, d2, d3⟩ := hJ d hd
    have hsub : Z d ⊆ (ZN d ∪ ZD d) ∪ ZS d := by
      intro i hi
      obtain ⟨i1, i2, i3, i4⟩ := hZ d i hi
      by_cases n : ∃ u ∈ N, PortitN G w d i u
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hi, n⟩))
      · rcases isporchen_z (by omega) hG hN d3 (hJ i (mem_insert_of_mem i1)).2.2 hL₁ hL₂ hv hw hw1 hw2 i2 i3 i4
          with c | c | c
        · exact absurd c n
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hi, c⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨hi, n, c⟩)
    have c0 := (card_le_card hsub).trans (card_union_le _ _)
    have c1 := card_union_le (ZN d) (ZD d)
    have c2 : (ZN d).card ≤ N.card := chislo_N (G := G) (w := w) (d := d) (by omega)
      (fun i hi => ⟨(hZ d i (mem_filter.1 hi).1).2.1, (hZ d i (mem_filter.1 hi).1).2.2.1⟩)
      fun i hi => (mem_filter.1 hi).2
    have c3 : (ZD d).card ≤ L₂.card := chislo_D (G := G) (w := w) (d := d)
      (fun i hi => ⟨(hZ d i (mem_filter.1 hi).1).2.1, (hZ d i (mem_filter.1 hi).1).2.2.1⟩)
      fun i hi => (mem_filter.1 hi).2
    omega
  have hmJ : m ∈ insert m I := mem_insert_self _ _
  rcases hst with hst | hst
  · -- счёт (а): берём самое большое расстояние
    refine ⟨m, hmJ, hm, ?_⟩
    have c1 := hsum m hmJ
    have c2 : (ZS m).card ≤ 2 * L₁.card := chislo_S2 (w := w) (d := m) fun i hi =>
      (mem_filter.1 hi).2.2.imp (fun h => h.1) fun h => h.1
    have c3 := hgz m
    have c4 : (I.filter (· < m)).card = I.card := by
      rw [filter_true_of_mem fun i hi => (hI i hi).2]
    omega
  · -- счёт (в): наибольшее расстояние, для которого `w - d` столбец
    have hmI : m ∉ I := fun h => lt_irrefl _ (hI m h).2
    have hJc : (insert m I).card = I.card + 1 := card_insert_of_notMem hmI
    have hpr := fun d (hd : 0 ≤ d) => propuski_z (d := d) h2 hG hd hN hJ hL₁ hv hw hw1 hw2
    have hne : ((insert m I).filter fun j => 1 ≤ j ∧ A (w - j)).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hn
      have c1 := hpr 0 le_rfl fun j hj h0 ha => hn hj ⟨by omega, ha⟩
      have c2 : (insert m I).card ≤ ((insert m I).filter (0 < ·)).card + 1 := by
        rw [← card_filter_add_card_filter_not (s := insert m I) (0 < ·)]
        refine Nat.add_le_add_left (card_le_one.2 fun x hx y hy => ?_) _
        obtain ⟨x1, x2⟩ := mem_filter.1 hx
        obtain ⟨y1, y2⟩ := mem_filter.1 hy
        have := (hJ x x1).1
        have := (hJ y y1).1
        omega
      have c3 := card_filter_le L₁ (w + 0 < ·)
      omega
    obtain ⟨d, hd, hdm⟩ := exists_max_image _ id hne
    obtain ⟨d1, d2, d3⟩ := mem_filter.1 hd
    refine ⟨d, d1, d2, ?_⟩
    obtain ⟨_, d4, _⟩ := hJ d d1
    have c1 := hpr d (by omega) fun j hj h0 ha => by
      have := hdm j (mem_filter.2 ⟨hj, by omega, ha⟩)
      simp only [id] at this
      omega
    have c2 := hsum d d1
    have c3 : (ZS d).card ≤ (L₁.filter fun y => ¬w + d < y).card := by
      refine chislo_S1 (A := A) (P := P) (Q := Q) (W := W) (G := G) (w := w) (d := d) (N := N) (by omega) hw hN
        (fun i hi => ?_) d3 fun i hi => ?_
      · obtain ⟨i1, i2, _⟩ := mem_filter.1 hi
        obtain ⟨i3, i4, i5, _⟩ := hZ d i i1
        exact ⟨i4, i5, (hJ i (mem_insert_of_mem i3)).2.2, i2⟩
      · obtain ⟨i1, _, i2⟩ := mem_filter.1 hi
        obtain ⟨_, i4, i5, _⟩ := hZ d i i1
        exact i2.imp (fun h => ⟨mem_filter.2 ⟨h.1, by omega⟩, h.2⟩) fun h => ⟨mem_filter.2 ⟨h.1, by omega⟩, h.2⟩
    have c4 := hgz d
    have c5 := card_filter_add_card_filter_not (s := L₁) (w + d < ·)
    -- строк ниже `d`, сама `d` и выше `d`
    have c6 : (insert m I).card ≤ (I.filter (· < d)).card + 1 + ((insert m I).filter (d < ·)).card := by
      have hsub : insert m I ⊆ (I.filter (· < d) ∪ {d}) ∪ (insert m I).filter (d < ·) := by
        intro j hj
        rcases lt_trichotomy j d with h | h | h
        · refine mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨?_, h⟩))
          exact (mem_insert.1 hj).resolve_left (by omega)
        · exact mem_union_left _ (mem_union_right _ (mem_singleton.2 h))
        · exact mem_union_right _ (mem_filter.2 ⟨hj, h⟩)
      have e1 := (card_le_card hsub).trans (card_union_le _ _)
      have e2 := card_union_le (I.filter (· < d)) {d}
      rw [card_singleton] at e2
      omega
    omega

/-! ## Перевод в отступы и сборка -/

/-- Места с потерями на строке не больше суммы потерь. -/
private theorem mest_z (T : Finset ℤ) (g : ℤ → ℤ) (h : ∀ u ∈ T, 0 ≤ g u) :
    ((T.filter fun u => g u ≠ 0).card : ℤ) ≤ ∑ u ∈ T, g u := by
  calc ((T.filter fun u => g u ≠ 0).card : ℤ) = ∑ u ∈ T.filter (fun u => g u ≠ 0), 1 := by simp
    _ ≤ ∑ u ∈ T.filter (fun u => g u ≠ 0), g u := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨u1, u2⟩ := mem_filter.1 hu
        have := h u u1
        omega
    _ ≤ ∑ u ∈ T, g u := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u hu _ => h u hu

/-- Отклонение ноль значит чистое место. -/
private theorem chisto_z {A S D : Finset ℤ} {a p u : ℤ} (h : otkl A S D p (a + u) = 0) :
    ChistoZ (fun u => a + u ∈ A) (fun u => a + p + u ∈ S) (fun u => p - a - u ∈ D) u := by
  unfold otkl ind at h
  rw [show a + u + p = a + p + u by ring, show p - (a + u) = p - a - u by ring] at h
  unfold ChistoZ
  by_cases h1 : a + u ∈ A <;> by_cases h2 : a + p + u ∈ S <;> by_cases h3 : p - a - u ∈ D <;>
    simp [h1, h2, h3] at h ⊢

/-- Клетка строки `p + i` в отступах. -/
private theorem kletka_z {A B S D : Finset ℤ} (hN : Nakryto A B S D) {a p i : ℤ} (hi : p + i ∈ B) (u : ℤ)
    (hu : a + u ∈ A) : a + p + (u + i) ∈ S ∨ p - a - (u - i) ∈ D := by
  have := hN _ hu _ hi
  rwa [show a + u + (p + i) = a + p + (u + i) by ring, show p + i - (a + u) = p - a - (u - i) by ring] at this

/-- Потери строки `p` неотрицательны: каждая её клетка в свободном столбце накрыта. -/
private theorem otkl_z {A B S D : Finset ℤ} (hN : Nakryto A B S D) {p : ℤ} (hp : p ∈ B) (x : ℤ) :
    0 ≤ otkl A S D p x := by
  have h := hN x
  unfold otkl ind
  by_cases h1 : x ∈ A
  · rcases h h1 p hp with h2 | h2 <;> simp only [h1, h2, ite_true] <;> split_ifs <;> omega
  · simp only [h1, ite_false]; split_ifs <;> omega

/-- Оценка перелива в отступах. -/
private theorem pereliv_z {k : ℕ} {A S D : Finset ℤ} {a b p m Psi : ℤ} (hm : 1 ≤ m)
    (h : PerelivPravyj k A S D a b p m Psi) (X : Finset ℤ)
    (hX : ∀ x ∈ X, 0 ≤ x - m ∧ x < b - a - k ∧
      (∀ u ∈ (Icc 0 (b - a)).filter (fun u => otkl A S D p (a + u) ≠ 0), u % m = x % m → u < x - m) ∧
      a + p + x ∈ S ∧ p - a - (x - m) ∉ D) : (X.card : ℤ) ≤ Psi := by
  rw [← card_image_of_injective X (add_right_injective a)]
  refine h _ fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  obtain ⟨x1, x2, x3, x4, x5⟩ := hX x hx
  refine ⟨by omega, by omega, fun z z1 z2 z3 => ?_, ?_, ?_⟩
  · by_contra hn
    have := x3 (z - a) (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, by
      rwa [show a + (z - a) = z by ring]⟩) (by
      have := Int.ModEq.sub_right a (show z ≡ a + x [ZMOD m] from z3)
      rwa [add_sub_cancel_left] at this)
    omega
  · rwa [show a + x + p = a + p + x by ring]
  · rwa [show p + m - (a + x) = p - a - (x - m) by ring]

theorem lemma_g_zv : LemmaGZv := by
  intro k A B S D a b p m G h ms v Lb Ll Q s Psi hN hA hp hpm hpG hm h2m hG _ hv hv1 hv2 _ hLb hLl hs hst hP
  have hvb := (hA.mezhdu v hv).2
  let N := (Icc 0 (b - a)).filter fun u => otkl A S D p (a + u) ≠ 0
  let L₁ := (Ioo h G).filter fun y => a + (p + y) ∈ S
  let L₂ := (Ioo h G).filter fun y => p + y - a ∈ D
  let I := (B.filter fun y => p ≤ y ∧ y < p + m).image (· - p)
  have hNs : (N.card : ℤ) ≤ ∑ x ∈ Icc a b, otkl A S D p x := by
    refine le_trans (le_of_eq ?_) (mest_z (Icc a b) (otkl A S D p) fun x _ => otkl_z hN hp x)
    rw [← card_image_of_injective N (add_right_injective a)]
    congr 2
    ext z
    simp only [N, mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨u, ⟨⟨u1, u2⟩, u3⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, u3⟩
    · rintro ⟨⟨z1, z2⟩, z3⟩
      exact ⟨z - a, ⟨⟨by omega, by omega⟩, by rwa [show a + (z - a) = z by ring]⟩, by ring⟩
  have hsdvig : ∀ (f : ℤ → Prop) [DecidablePred f],
      ((Ioo h G).filter fun y => f (p + y)).card = ((Ioo (p + h) (p + G)).filter f).card := by
    intro f _
    rw [← card_image_of_injective _ (add_right_injective p)]
    congr 1
    ext z
    simp only [mem_image, mem_filter, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨⟨u1, u2⟩, u3⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, u3⟩
    · rintro ⟨⟨z1, z2⟩, z3⟩
      exact ⟨z - p, ⟨⟨by omega, by omega⟩, by rwa [show p + (z - p) = z by ring]⟩, by ring⟩
  have hLs : (L₁.card : ℤ) + L₂.card ≤ Ll := by
    have e1 : L₁.card = _ := hsdvig fun y => a + y ∈ S
    have e2 : L₂.card = _ := hsdvig fun y => y - a ∈ D
    rw [e1, e2]
    exact hLl
  have hIc : I.card = (B.filter fun y => p ≤ y ∧ y < p + m).card :=
    card_image_of_injective _ sub_left_injective
  rw [← hIc] at hst
  have hI : ∀ i ∈ I, 0 ≤ i ∧ i < m ∧ p + i ∈ B := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
    obtain ⟨y1, y2, y3⟩ := mem_filter.1 hy
    exact ⟨by omega, by omega, by rwa [show p + (y - p) = y by ring]⟩
  have hJ : ∀ j ∈ insert m I, 0 ≤ j ∧ j ≤ m ∧ p + j ∈ B := by
    intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · exact ⟨by omega, le_rfl, hpm⟩
    · obtain ⟨j1, j2, j3⟩ := hI j hj
      exact ⟨j1, j2.le, j3⟩
  have hC : ∀ u, 0 ≤ u → u ≤ b - a → u ∉ N →
      ChistoZ (fun u => a + u ∈ A) (fun u => a + p + u ∈ S) (fun u => p - a - u ∈ D) u := by
    intro u u1 u2 u3
    refine chisto_z ?_
    by_contra hn
    exact u3 (mem_filter.2 ⟨mem_Icc.2 ⟨u1, u2⟩, hn⟩)
  have := yadro_z (A := fun u => a + u ∈ A) (P := fun u => a + p + u ∈ S) (Q := fun u => p - a - u ∈ D)
    (W := b - a) (w := v - a) (N := N) (L₁ := L₁) (L₂ := L₂) (I := I) (Psi := Psi) (QQ := Q) (s := s)
    (Int.natCast_nonneg k) h2m hG hC (kletka_z hN hpG) (fun i hi => ⟨(hI i hi).1, (hI i hi).2.1⟩)
    (fun j hj => ⟨(hJ j hj).1, (hJ j hj).2.1, kletka_z hN (hJ j hj).2.2⟩)
    (fun y y1 y2 y3 => mem_filter.2 ⟨mem_Ioo.2 ⟨y1, y2⟩, by rwa [show a + (p + y) = a + p + y by ring]⟩)
    (fun y y1 y2 y3 => mem_filter.2 ⟨mem_Ioo.2 ⟨y1, y2⟩, by rwa [show p + y - a = p - a - -y by ring]⟩)
    (fun d hd d1 => by
      obtain ⟨_, d2, d3⟩ := hJ d hd
      obtain ⟨q1, q2⟩ := hP d d1 d2 d3
      exact ⟨pereliv_z d1 q1, q2⟩)
    hm hs (hst.imp (fun h => by omega) fun h => by omega)
    (by rwa [show a + (v - a) = v by ring]) (by omega) (by omega) (by omega)
  rwa [show b - a - k - (G + h + ms) = b - a - k - G - h - ms by ring] at this

#print axioms lemma_g_zv

end Granica.Porog
