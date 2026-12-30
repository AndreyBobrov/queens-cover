import Granica.Porog.Osnova2

/-!
# Угол и край без большого промежутка

Леммы `LemmaUgol` (porog7.md, 13) и `LemmaBezPromezhutka` (porog2m.md, 15'').
Вторая доказана короче, чем в тексте: см. `net_glubokih`.
-/

namespace Granica.Porog

open Finset

/-! ## Лемма 13 -/

/-- Потеря в свободной от `A × B` точке с занятой суммой или разностью не меньше 1. -/
private lemma poterya_ge_odin {A B S D : Finset ℤ} {x y : ℤ} (hy : y ∉ B)
    (h : x + y ∈ S ∨ y - x ∈ D) : 1 ≤ poterya A B S D (x, y) := by
  have h0 : ind B y = 0 := ite_eq_right hy
  simp only [poterya, h0, mul_zero, sub_zero]
  unfold ind
  rcases h with h | h <;> simp only [h, ite_true] <;> split_ifs <;> norm_num

theorem lemma_ugol (h : KrayChast) : LemmaUgol := by
  intro A B S D a₁ a₂ b₁ b₂ T hN hA hB ha hT hTb hz
  set F := (Icc 1 T).filter fun i => b₁ + i ∉ B with hF
  have hFi : ∀ i ∈ F, 1 ≤ i ∧ i ≤ T ∧ b₁ + i ∉ B := fun i hi => by
    have h1 := mem_filter.1 hi
    have h2 := mem_Icc.1 h1.1
    exact ⟨h2.1, h2.2, h1.2⟩
  -- нижняя сторона, левая и правая точки
  let Q₀ := (Icc a₁ a₂).image fun x => ((x, b₁) : ℤ × ℤ)
  let Q₁ := F.image fun i => ((a₁, b₁ + i) : ℤ × ℤ)
  let Q₂ := F.image fun i => ((a₂, b₁ + i) : ℤ × ℤ)
  have hsub : (Q₀ ∪ Q₁) ∪ Q₂ ⊆ granitsa a₁ a₂ b₁ b₂ := by
    intro P hP
    rcases mem_union.1 hP with hP | hP
    · rcases mem_union.1 hP with hP | hP
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hP
        exact mem_filter.2 ⟨mem_product.2 ⟨hx, mem_Icc.2 ⟨le_refl _, by dsimp only; omega⟩⟩,
          Or.inr (Or.inr (Or.inl rfl))⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hP
        have := hFi i hi
        exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨le_refl _, ha.le⟩,
          mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, Or.inl rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hP
      have := hFi i hi
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨ha.le, le_refl _⟩,
        mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, Or.inr (Or.inl rfl)⟩
  have hd₁ : Disjoint Q₀ Q₁ := by
    refine disjoint_left.2 fun P h0 h1 => ?_
    obtain ⟨x, _, rfl⟩ := mem_image.1 h0
    obtain ⟨i, hi, he⟩ := mem_image.1 h1
    have := hFi i hi
    have he := congrArg Prod.snd he
    dsimp only at he; omega
  have hd₂ : Disjoint (Q₀ ∪ Q₁) Q₂ := by
    refine disjoint_left.2 fun P h0 h1 => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
    have := hFi i hi
    rcases mem_union.1 h0 with h0 | h0
    · obtain ⟨x, _, he⟩ := mem_image.1 h0
      have he := congrArg Prod.snd he
      dsimp only at he; omega
    · obtain ⟨j, _, he⟩ := mem_image.1 h0
      have he := congrArg Prod.fst he
      dsimp only at he; omega
  have hK := (h A B S D a₁ a₂ b₁ b₂ hN hA hB ha (by omega)).2 _ hsub
  rw [sum_union hd₂, sum_union hd₁] at hK
  have h0 : ∑ P ∈ Q₀, poterya A B S D P = ∑ x ∈ Icc a₁ a₂, otkl A S D b₁ x := by
    rw [sum_image fun x _ y _ e => congrArg Prod.fst e]
    refine sum_congr rfl fun x _ => ?_
    have h1 : ind B b₁ = 1 := ite_eq_left hB.levyj
    simp only [poterya, otkl, h1, mul_one]
  have h1 : (F.card : ℤ) ≤ ∑ P ∈ Q₁, poterya A B S D P := by
    rw [sum_image fun x _ y _ e => by have := congrArg Prod.snd e; dsimp only at this; omega,
      card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun i hi => ?_
    have h2 := hFi i hi
    exact_mod_cast poterya_ge_odin h2.2.2 (Or.inr (hz i h2.1 h2.2.1).1)
  have h2 : (F.card : ℤ) ≤ ∑ P ∈ Q₂, poterya A B S D P := by
    rw [sum_image fun x _ y _ e => by have := congrArg Prod.snd e; dsimp only at this; omega,
      card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun i hi => ?_
    have h2 := hFi i hi
    have h3 := (hz i h2.1 h2.2.1).2
    rw [add_assoc] at h3
    exact_mod_cast poterya_ge_odin h2.2.2 (Or.inl h3)
  linarith

/-! ## Лемма 15'' -/

/-- Из пяти непересекающихся пар хотя бы одна не задета четырьмя дырами. -/
private lemma pyat_par {H : Finset ℤ} (hH : H.card ≤ 4) (g₁ g₂ : ℤ → ℤ)
    (h : ∀ a b, 0 ≤ a → a ≤ 4 → 0 ≤ b → b ≤ 4 → a ≠ b →
      g₁ a ≠ g₁ b ∧ g₁ a ≠ g₂ b ∧ g₂ a ≠ g₂ b) :
    ∃ a, 0 ≤ a ∧ a ≤ 4 ∧ g₁ a ∉ H ∧ g₂ a ∉ H := by
  by_contra hc
  push Not at hc
  have h5 : (Icc (0 : ℤ) 4).card = 5 := rfl
  obtain ⟨a, ha, b, hb, hab, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Icc (0 : ℤ) 4) (t := H) (by omega) (f := fun a => if g₁ a ∈ H then g₁ a else g₂ a)
    (fun a ha => by
      have ha := mem_Icc.1 (mem_coe.1 ha)
      by_cases h1 : g₁ a ∈ H
      · simp only [h1, ite_true, mem_coe]
      · simp only [h1, ite_false, mem_coe]; exact hc a ha.1 ha.2 h1)
  have ha := mem_Icc.1 ha
  have hb := mem_Icc.1 hb
  have h1 := h a b ha.1 ha.2 hb.1 hb.2 hab
  have h2 := h b a hb.1 hb.2 ha.1 ha.2 hab.symm
  split_ifs at he
  · exact h1.1 he
  · exact h1.2.1 he
  · exact h2.2.1 he.symm
  · exact h1.2.2 he

/-- Шаги `j ≡ t` и `5e - j`, оба вне дыр. -/
private lemma para {H : Finset ℤ} (hH : H.card ≤ 4) {e t : ℤ} (he : 1 ≤ e) (he7 : e ≤ 7)
    (ht : (2 * t) % e ≠ 0) :
    ∃ j, 1 ≤ j ∧ j + 1 ≤ 5 * e ∧ (j - t) % e = 0 ∧ j ∉ H ∧ 5 * e - j ∉ H := by
  obtain ⟨a, h0, h4, h1, h2⟩ := pyat_par hH (fun a => t % e + e * a)
    (fun a => 5 * e - (t % e + e * a)) (by
      intro a b _ _ _ _ hab
      interval_cases e <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
  refine ⟨t % e + e * a, ?_, ?_, ?_, h1, h2⟩ <;> clear h1 h2 <;> interval_cases e <;> omega

/-- Один шаг `j ≡ t` вне дыр. -/
private lemma odin_shag {H : Finset ℤ} (hH : H.card ≤ 4) {e t : ℤ} (he : 1 ≤ e) (he7 : e ≤ 7)
    (ht : t % e ≠ 0) :
    ∃ j, 1 ≤ j ∧ j + 1 ≤ 5 * e ∧ (j - t) % e = 0 ∧ j ∉ H := by
  obtain ⟨a, h0, h4, h1, _⟩ := pyat_par hH (fun a => t % e + e * a) (fun a => t % e + e * a) (by
      intro a b _ _ _ _ hab
      interval_cases e <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
  refine ⟨t % e + e * a, ?_, ?_, ?_, h1⟩ <;> clear h1 <;> interval_cases e <;> omega

/-- Отрезок `[L, R]` без потерь: каждое место `A` накрыто ровно одним способом, прочие никаким. -/
private structure Chisto (L R : ℤ) (A H : Finset ℤ) (S D : ℤ → Prop) : Prop where
  dyr : H.card ≤ 4
  zan : ∀ u, L ≤ u → u ≤ R → u ∈ A → ¬(S u ∧ D u)
  sum : ∀ u, L ≤ u → u ≤ R → S u → u ∈ A
  raz : ∀ u, L ≤ u → u ≤ R → D u → u ∈ A
  prav : ∀ u ∈ A, ∀ i, 1 ≤ i → i ≤ 34 → i ∉ H → S (u + i) ∨ D (u - i)

/-- Если класс `X` по модулю `e` пуст на `[X, Y]`, то в глубине `[X, Y]` пусты все классы.
Занятое `u` даёт занятые `v = u + j` и `v - 5e`, а они накрывают место `v - 5e + j'` дважды. -/
private lemma net_glubokih {L R : ℤ} {A H : Finset ℤ} {S D : ℤ → Prop} (hC : Chisto L R A H S D)
    {e X Y u : ℤ} (he : 1 ≤ e) (he7 : e ≤ 7) (hX : L ≤ X) (hY : Y ≤ R)
    (hp : ∀ x, X ≤ x → x ≤ Y → (x - X) % e = 0 → x ∉ A)
    (h1 : X + 10 * e ≤ u) (h2 : u + 10 * e ≤ Y) : u ∉ A := by
  intro hu
  have hS : ∀ x, X ≤ x → x ≤ Y → (x - X) % e = 0 → ¬S x := fun x a b c hs =>
    hp x a b c (hC.sum x (by omega) (by omega) hs)
  have hD : ∀ x, X ≤ x → x ≤ Y → (x - X) % e = 0 → ¬D x := fun x a b c hs =>
    hp x a b c (hC.raz x (by omega) (by omega) hs)
  have ht : (u - X) % e ≠ 0 := fun hc => hp u (by omega) (by omega) hc hu
  by_cases ht2 : (2 * (u - X)) % e = 0
  · obtain ⟨j, j1, j2, j3, j4⟩ := odin_shag hC.dyr he he7 ht
    rcases hC.prav u hu j j1 (by omega) j4 with hs | hs
    · refine hS _ (by omega) (by omega) ?_ hs
      clear hS hD hp hs hu j4; interval_cases e <;> omega
    · refine hD _ (by omega) (by omega) ?_ hs
      clear hS hD hp hs hu j4; interval_cases e <;> omega
  · obtain ⟨j, j1, j2, j3, j4, j5⟩ := para hC.dyr he he7 ht2
    -- два занятых места класса 2t
    have s1 : S (u + j) := by
      refine (hC.prav u hu j j1 (by omega) j4).resolve_right (hD _ (by omega) (by omega) ?_)
      clear hS hD hp hu j4 j5; interval_cases e <;> omega
    have d1 : D (u - (5 * e - j)) := by
      refine (hC.prav u hu (5 * e - j) (by omega) (by omega) j5).resolve_left
        (hS _ (by omega) (by omega) ?_)
      clear hS hD hp hu j4 j5; interval_cases e <;> omega
    have v1 := hC.sum _ (by omega) (by omega) s1
    have v2 := hC.raz _ (by omega) (by omega) d1
    by_cases ht4 : (2 * (2 * (u - X))) % e = 0
    · obtain ⟨i, i1, i2, i3, i4⟩ := odin_shag hC.dyr he he7 ht2
      rcases hC.prav _ v1 i i1 (by omega) i4 with hs | hs
      · refine hS _ (by omega) (by omega) ?_ hs
        clear hS hD hp hs hu j4 j5 i4 s1 d1 v1 v2; interval_cases e <;> omega
      · refine hD _ (by omega) (by omega) ?_ hs
        clear hS hD hp hs hu j4 j5 i4 s1 d1 v1 v2; interval_cases e <;> omega
    · obtain ⟨i, i1, i2, i3, i4, i5⟩ := para hC.dyr he he7 ht4
      have s2 : S (u - (5 * e - j) + i) := by
        refine (hC.prav _ v2 i i1 (by omega) i4).resolve_right (hD _ (by omega) (by omega) ?_)
        clear hS hD hp hu j4 j5 i4 i5 s1 d1 v1 v2; interval_cases e <;> omega
      have d2 : D (u + j - (5 * e - i)) := by
        refine (hC.prav _ v1 (5 * e - i) (by omega) (by omega) i5).resolve_left
          (hS _ (by omega) (by omega) ?_)
        clear hS hD hp hu j4 j5 i4 i5 s1 d1 v1 v2; interval_cases e <;> omega
      have hr : u + j - (5 * e - i) = u - (5 * e - j) + i := by ring
      rw [hr] at d2
      exact hC.zan _ (by omega) (by omega) (hC.sum _ (by omega) (by omega) s2) ⟨s2, d2⟩

/-- Пустых мест одного класса по модулю `e` не больше `B + 1`. -/
private lemma klass (h : LemmaUchastok) {L R : ℤ} {A H : Finset ℤ} {S D : ℤ → Prop}
    (hC : Chisto L R A H S D) (hzan : ∀ u, L ≤ u → u ≤ R → u ∈ A → S u ∨ D u)
    (hg : ∀ v, L ≤ v → v + 33 ≤ R → ∃ j, 0 ≤ j ∧ j ≤ 33 ∧ v + j ∈ A)
    {e : ℤ} (he : 1 ≤ e) (he7 : e ≤ 7) (h1 : e ∉ H) (h2 : 2 * e ∉ H)
    {B : ℕ} (hB : 20 * e + 33 ≤ e * B) {c : ℤ} (hc : 0 ≤ c) (hce : c < e) :
    ((Icc L R).filter fun u => u ∉ A ∧ (u - L) % e = c).card ≤ B + 1 := by
  rcases lt_or_ge R (L + c) with hR | hR
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun u hu hh => ?_)]
    · omega
    · have hu := mem_Icc.1 hu
      have := hh.2
      clear hh h1 h2 hB hg hzan
      interval_cases e <;> omega
  -- места класса: L + c + e·i, 0 ≤ i ≤ M
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = (R - L - c) / e :=
    ⟨((R - L - c) / e).toNat, Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))⟩
  have hM1 : e * M ≤ R - L - c := by rw [hM]; exact Int.mul_ediv_self_le (by omega)
  have hvn : ∀ i : ℕ, i ≤ M → L ≤ L + c + e * i ∧ L + c + e * i ≤ R := fun i hi => by
    have a1 : e * (i : ℤ) ≤ e * M := mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by omega)
    have a2 : 0 ≤ e * (i : ℤ) := mul_nonneg (by omega) (by omega)
    omega
  have hA : ∀ i : ℕ, i ≤ M → S (L + c + e * i) ∨ D (L + c + e * i) → L + c + e * i ∈ A :=
    fun i hi hs => hs.elim (hC.sum _ (hvn i hi).1 (hvn i hi).2) (hC.raz _ (hvn i hi).1 (hvn i hi).2)
  obtain ⟨l, r, z, hp, hb⟩ := h M (fun i => S (L + c + e * i)) (fun i => D (L + c + e * i))
    (fun i hi hs => hC.zan _ (hvn i hi).1 (hvn i hi).2 (hA i hi (Or.inl hs.1)) hs)
    (fun u u1 u2 hs => by
      have := hC.prav _ (hA u (by omega) hs) e he (by omega) h1
      have e1 : L + c + e * ((u + 1 : ℕ) : ℤ) = L + c + e * u + e := by push_cast; ring
      have e2 : L + c + e * ((u - 1 : ℕ) : ℤ) = L + c + e * u - e := by
        rw [Nat.cast_sub u1]; push_cast; ring
      rw [e1, e2]; exact this)
    (fun u u1 u2 hs => by
      have := hC.prav _ (hA u (by omega) hs) (2 * e) (by omega) (by omega) h2
      have e1 : L + c + e * ((u + 2 : ℕ) : ℤ) = L + c + e * u + 2 * e := by push_cast; ring
      have e2 : L + c + e * ((u - 2 : ℕ) : ℤ) = L + c + e * u - 2 * e := by
        rw [Nat.cast_sub u1]; push_cast; ring
      rw [e1, e2]; exact this)
  -- блок короткий
  have hkor : (Icc l (min r M)).card ≤ B := by
    rw [Nat.card_Icc]
    by_contra hlong
    have hlm : l + B ≤ min r M := by omega
    have hrM : min r M ≤ M := min_le_right _ _
    have hrr : min r M ≤ r := min_le_left _ _
    have q1 := (hvn l (by omega)).1
    have q2 := (hvn (min r M) hrM).2
    have q3 : e * (l : ℤ) + e * B ≤ e * (min r M : ℕ) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlm) (by omega)
    obtain ⟨j, j1, j2, j3⟩ := hg (L + c + e * l + 10 * e) (by omega) (by omega)
    refine net_glubokih hC he he7 q1 q2 (fun x x1 x2 x3 hx => ?_) (by omega) (by omega) j3
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero x3
    have q0 : 0 ≤ q := by
      by_contra hn
      have : e * q < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
      omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le q0
    have hxe : x = L + c + e * ((l + n : ℕ) : ℤ) := by push_cast; rw [mul_add]; omega
    have hln : l + n ≤ min r M := by
      have : e * ((l + n : ℕ) : ℤ) ≤ e * (min r M : ℕ) := by omega
      exact_mod_cast le_of_mul_le_mul_left this (by omega)
    have := hb (l + n) (by omega) (by omega) (by omega)
    rw [hxe] at hx
    exact (hzan _ (hvn _ (by omega)).1 (hvn _ (by omega)).2 hx).elim this.1 this.2
  -- пустые места лежат в блоке или в z
  have hsub : ((Icc L R).filter fun u => u ∉ A ∧ (u - L) % e = c) ⊆
      (insert z (Icc l (min r M))).image fun i : ℕ => L + c + e * (i : ℤ) := by
    intro u hu
    obtain ⟨hu, huA, huc⟩ := mem_filter.1 hu
    have hu := mem_Icc.1 hu
    have hdiv := Int.emod_add_mul_ediv (u - L) e
    have q0 : 0 ≤ (u - L) / e := Int.ediv_nonneg (by omega) (by omega)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le q0
    rw [hn, huc] at hdiv
    have hue : L + c + e * (n : ℤ) = u := by omega
    have hnM : n ≤ M := by
      have : (n : ℤ) ≤ M := by
        rw [hM]; refine (Int.le_ediv_iff_mul_le (by omega)).2 ?_
        rw [mul_comm]; omega
      exact_mod_cast this
    refine mem_image.2 ⟨n, ?_, hue⟩
    have := hp n hnM (by rw [hue]; exact fun hs => huA (hC.sum u hu.1 hu.2 hs))
      (by rw [hue]; exact fun hs => huA (hC.raz u hu.1 hu.2 hs))
    rcases this with h3 | h3
    · exact mem_insert_of_mem (mem_Icc.2 ⟨h3.1, le_min h3.2 hnM⟩)
    · exact mem_insert.2 (Or.inl h3)
  exact (card_le_card hsub).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))

/-- На отрезке без потерь пустых мест не больше `e (B + 1)`. -/
private lemma vse_klassy (h : LemmaUchastok) {L R : ℤ} {A H : Finset ℤ} {S D : ℤ → Prop}
    (hC : Chisto L R A H S D) (hzan : ∀ u, L ≤ u → u ≤ R → u ∈ A → S u ∨ D u)
    (hg : ∀ v, L ≤ v → v + 33 ≤ R → ∃ j, 0 ≤ j ∧ j ≤ 33 ∧ v + j ∈ A)
    (e B : ℕ) (he : 1 ≤ e) (he7 : e ≤ 7) (h1 : (e : ℤ) ∉ H) (h2 : 2 * (e : ℤ) ∉ H)
    (hB : 20 * e + 33 ≤ e * B) :
    ((Icc L R).filter (· ∉ A)).card ≤ e * (B + 1) := by
  have hsub : (Icc L R).filter (· ∉ A) ⊆ (range e).biUnion fun c =>
      (Icc L R).filter fun u => u ∉ A ∧ (u - L) % e = (c : ℤ) := by
    intro u hu
    have hu := mem_filter.1 hu
    have m0 := Int.emod_nonneg (u - L) (b := e) (by omega)
    have m1 := Int.emod_lt_of_pos (u - L) (b := e) (by omega)
    refine mem_biUnion.2 ⟨((u - L) % e).toNat, mem_range.2 (by omega), mem_filter.2 ⟨hu.1, hu.2, ?_⟩⟩
    rw [Int.toNat_of_nonneg m0]
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (B + 1) fun c hc => ?_).trans ?_)
  · have := mem_range.1 hc
    exact klass h hC hzan hg (by omega) (by omega) h1 h2 (by exact_mod_cast hB) (by omega) (by omega)
  · rw [card_range]

/-- Точки `N` делят отрезок не больше чем на |N|+1 чистых частей. -/
private lemma razrez (N X : Finset ℤ) (C : ℕ) (W : ℤ)
    (h : ∀ L R, 0 ≤ L → R ≤ W → (∀ u ∈ N, ¬(L ≤ u ∧ u ≤ R)) → ((Icc L R).filter (· ∉ X)).card ≤ C) :
    ∀ (n : ℕ) (L : ℤ), 0 ≤ L → (N.filter (L ≤ ·)).card ≤ n →
      ((Icc L W).filter (· ∉ X)).card ≤ C * (n + 1) + n := by
  intro n
  induction n with
  | zero =>
    intro L hL hn
    have hn := filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 hn))
    simpa using h L W hL le_rfl fun u hu hh => hn hu hh.1
  | succ n ih =>
    intro L hL hn
    rcases (N.filter (L ≤ ·)).eq_empty_or_nonempty with he | hne
    · have := h L W hL le_rfl fun u hu hh => filter_eq_empty_iff.1 he hu hh.1
      nlinarith
    -- p первая точка N справа от L
    obtain ⟨p, hp, hmin⟩ := exists_min_image _ id hne
    have hp' := mem_filter.1 hp
    rcases lt_or_ge W p with hW | hW
    · have := h L W hL le_rfl fun u hu hh => by
        have := hmin u (mem_filter.2 ⟨hu, hh.1⟩)
        simp only [id] at this; omega
      nlinarith
    have a1 := h L (p - 1) hL (by omega) fun u hu hh => by
      have := hmin u (mem_filter.2 ⟨hu, hh.1⟩)
      simp only [id] at this; omega
    have hlt : (N.filter (p + 1 ≤ ·)).card < (N.filter (L ≤ ·)).card := by
      refine card_lt_card ((ssubset_iff_of_subset fun u hu => ?_).2 ⟨p, hp, fun hh => ?_⟩)
      · have hu := mem_filter.1 hu
        exact mem_filter.2 ⟨hu.1, by omega⟩
      · have := (mem_filter.1 hh).2; omega
    have a2 := ih (p + 1) (by omega) (by omega)
    have hsub : (Icc L W).filter (· ∉ X) ⊆
        insert p ((Icc L (p - 1)).filter (· ∉ X) ∪ (Icc (p + 1) W).filter (· ∉ X)) := by
      intro u hu
      obtain ⟨hu, hx⟩ := mem_filter.1 hu
      have hu := mem_Icc.1 hu
      rcases lt_trichotomy u p with hh | hh | hh
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 ⟨hu.1, by omega⟩, hx⟩))
      · exact mem_insert.2 (Or.inl hh)
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hu.2⟩, hx⟩))
    have a3 := (card_le_card hsub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) 1))
    nlinarith

/-- Среди пяти пар (e, 2e) есть пара вне дыр. -/
private lemma vybor {H : Finset ℤ} (hH : H.card ≤ 4) :
    ∃ e B : ℕ, 1 ≤ e ∧ e ≤ 7 ∧ (e : ℤ) ∉ H ∧ 2 * (e : ℤ) ∉ H ∧ 20 * e + 33 ≤ e * B ∧
      e * (B + 1) ≤ 182 := by
  -- 1, 3, 4, 5, 7
  let g : ℤ → ℤ := fun a => if a = 0 then 1 else if a = 4 then 7 else a + 2
  obtain ⟨a, a0, a4, h1, h2⟩ := pyat_par hH g (fun a => 2 * g a) (by
    intro a b _ _ _ _ hab
    dsimp only [g]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega)
  interval_cases a
  · exact ⟨1, 53, by norm_num, by norm_num, h1, h2, by norm_num, by norm_num⟩
  · exact ⟨3, 31, by norm_num, by norm_num, h1, h2, by norm_num, by norm_num⟩
  · exact ⟨4, 29, by norm_num, by norm_num, h1, h2, by norm_num, by norm_num⟩
  · exact ⟨5, 27, by norm_num, by norm_num, h1, h2, by norm_num, by norm_num⟩
  · exact ⟨7, 25, by norm_num, by norm_num, h1, h2, by norm_num, by norm_num⟩

theorem lemma_bez_promezhutka (h : LemmaUchastok) : LemmaBezPromezhutka := by
  intro W A H N S D hc hch hpr hg
  have hH : H.card ≤ 4 := by omega
  obtain ⟨e, B, e1, e7, h1, h2, hB, hB2⟩ := vybor hH
  have hJ : ∀ L R, 0 ≤ L → R ≤ W → (∀ u ∈ N, ¬(L ≤ u ∧ u ≤ R)) →
      ((Icc L R).filter (· ∉ A)).card ≤ 182 := by
    intro L R hL hR hN
    have hch' : ∀ u, L ≤ u → u ≤ R → _ := fun u u1 u2 =>
      hch u (hL.trans u1) (u2.trans hR) fun hu => hN u hu ⟨u1, u2⟩
    have hC : Chisto L R A H S D :=
      { dyr := hH
        zan := fun u u1 u2 hu hs => ((hch' u u1 u2).1 hu).elim (fun h => h.2 hs.2) fun h => h.1 hs.1
        sum := fun u u1 u2 hs => by_contra fun hu => ((hch' u u1 u2).2 hu).1 hs
        raz := fun u u1 u2 hs => by_contra fun hu => ((hch' u u1 u2).2 hu).2 hs
        prav := hpr }
    exact (vse_klassy h hC (fun u u1 u2 hu => ((hch' u u1 u2).1 hu).imp And.left And.right)
      (fun v v1 v2 => hg v (hL.trans v1) (v2.trans hR)) e B e1 e7 h1 h2 hB).trans hB2
  have hr := razrez N A 182 W hJ N.card 0 le_rfl (card_filter_le _ _)
  rw [sdiff_eq_filter]
  have : N.card ≤ 8 := by omega
  omega

#print axioms lemma_ugol
#print axioms lemma_bez_promezhutka

end Granica.Porog
