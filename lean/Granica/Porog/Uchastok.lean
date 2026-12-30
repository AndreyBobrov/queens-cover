import Granica.Porog.Osnova

/-!
# Край без потерь: леммы 15' и 14' (dokazatelstva/porog2m.md, раздел 2)

`lemma_uchastok`: пустые места участка это один отрезок и ещё не больше одного места.
`lemma_promezhutok`: слева от большого промежутка почти все места накрыты разностью.
-/

namespace Granica.Porog

open Finset

/-! ## Лемма 15' -/

/-- Если `e` пустое, а `e+1` занято, то места `e+2, e+4, ...` накрыты суммой.
Индукция сразу по паре: место `e+2m` не накрыто разностью, место `e+2m+2` накрыто суммой. -/
theorem uch_cherez_odno {M : ℕ} {S D : ℕ → Prop}
    (h0 : ∀ i ≤ M, ¬(S i ∧ D i))
    (h1 : ∀ u, 1 ≤ u → u + 1 ≤ M → S u ∨ D u → S (u + 1) ∨ D (u - 1))
    (h2 : ∀ u, 2 ≤ u → u + 2 ≤ M → S u ∨ D u → S (u + 2) ∨ D (u - 2))
    {e : ℕ} (hD : ¬D e) (hz : S (e + 1) ∨ D (e + 1)) :
    ∀ m : ℕ, e + 2 * m + 2 ≤ M → ¬D (e + 2 * m) ∧ S (e + 2 * m + 2) := by
  intro m
  induction m with
  | zero =>
    intro hM
    exact ⟨hD, (h1 (e + 1) (by omega) (by omega) hz).resolve_right hD⟩
  | succ m ih =>
    intro hM
    obtain ⟨hN, hS⟩ := ih (by omega)
    exact ⟨fun hd => h0 _ (by omega) ⟨hS, hd⟩,
      (h2 (e + 2 * m + 2) (by omega) (by omega) (Or.inl hS)).resolve_right hN⟩

/-- То же для любого места `i` правее `e` на чётном расстоянии. -/
theorem uch_chet {M : ℕ} {S D : ℕ → Prop}
    (h0 : ∀ i ≤ M, ¬(S i ∧ D i))
    (h1 : ∀ u, 1 ≤ u → u + 1 ≤ M → S u ∨ D u → S (u + 1) ∨ D (u - 1))
    (h2 : ∀ u, 2 ≤ u → u + 2 ≤ M → S u ∨ D u → S (u + 2) ∨ D (u - 2))
    {e : ℕ} (hD : ¬D e) (hz : S (e + 1) ∨ D (e + 1))
    {i : ℕ} (hi : i ≤ M) (hei : e < i) (hch : (i - e) % 2 = 0) : S i := by
  have h := (uch_cherez_odno h0 h1 h2 hD hz ((i - e) / 2 - 1) (by omega)).2
  have hr : e + 2 * ((i - e) / 2 - 1) + 2 = i := by omega
  rwa [hr] at h

/-- Два разных пустых места правее `e+1` невозможны. -/
theorem uch_odno {M : ℕ} {S D : ℕ → Prop}
    (h0 : ∀ i ≤ M, ¬(S i ∧ D i))
    (h1 : ∀ u, 1 ≤ u → u + 1 ≤ M → S u ∨ D u → S (u + 1) ∨ D (u - 1))
    (h2 : ∀ u, 2 ≤ u → u + 2 ≤ M → S u ∨ D u → S (u + 2) ∨ D (u - 2))
    {e : ℕ} (hD : ¬D e) (hz : S (e + 1) ∨ D (e + 1))
    {i j : ℕ} (hj : j ≤ M) (hei : e < i) (hij : i < j)
    (hiS : ¬S i) (hiD : ¬D i) (hjS : ¬S j) : False := by
  have hni : (i - e) % 2 ≠ 0 := fun h => hiS (uch_chet h0 h1 h2 hD hz (by omega) hei h)
  have hnj : (j - e) % 2 ≠ 0 := fun h => hjS (uch_chet h0 h1 h2 hD hz hj (by omega) h)
  have hs : S (i + 1) := uch_chet h0 h1 h2 hD hz (by omega) (by omega) (by omega)
  exact hjS (uch_chet h0 h1 h2 hiD (Or.inl hs) hj hij (by omega))

theorem lemma_uchastok : LemmaUchastok := by
  classical
  intro M S D h0 h1 h2
  by_cases hp : ∃ i, i ≤ M ∧ ¬S i ∧ ¬D i
  swap
  · -- пустых мест нет
    exact ⟨1, 0, 0, fun i hi hS hD => (hp ⟨i, hi, hS, hD⟩).elim, fun i h1 h2 => by omega⟩
  -- `l` первое пустое место
  obtain ⟨hlM, hlS, hlD⟩ := Nat.find_spec hp
  have hlmin : ∀ i, i ≤ M → ¬S i → ¬D i → Nat.find hp ≤ i :=
    fun i hi hS hD => Nat.find_min' hp ⟨hi, hS, hD⟩
  generalize Nat.find hp = l at hlM hlS hlD hlmin
  by_cases hq : ∃ q, l < q ∧ q ≤ M ∧ (S q ∨ D q)
  swap
  · -- от `l` до конца всё пусто
    refine ⟨l, M, 0, fun i hi hS hD => Or.inl ⟨hlmin i hi hS hD, hi⟩, fun i hli _ hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hli with rfl | hlt
    · exact ⟨hlS, hlD⟩
    · exact ⟨fun hs => hq ⟨i, hlt, hi, Or.inl hs⟩, fun hd => hq ⟨i, hlt, hi, Or.inr hd⟩⟩
  -- `q = r + 1` первое занятое место после `l`
  obtain ⟨hlq, hqM, hqz⟩ := Nat.find_spec hq
  have hqmin : ∀ i, l < i → i ≤ M → (S i ∨ D i) → Nat.find hq ≤ i :=
    fun i hi hM hz => Nat.find_min' hq ⟨hi, hM, hz⟩
  generalize Nat.find hq = q at hlq hqM hqz hqmin
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hblok : ∀ i, l ≤ i → i ≤ r → i ≤ M → ¬S i ∧ ¬D i := by
    intro i hli hir hi
    rcases Nat.eq_or_lt_of_le hli with rfl | hlt
    · exact ⟨hlS, hlD⟩
    · exact ⟨fun hs => absurd (hqmin i hlt hi (Or.inl hs)) (by omega),
        fun hd => absurd (hqmin i hlt hi (Or.inr hd)) (by omega)⟩
  have hrD : ¬D r := (hblok r (by omega) le_rfl (by omega)).2
  by_cases hz : ∃ z, r < z ∧ z ≤ M ∧ ¬S z ∧ ¬D z
  · obtain ⟨z, hrz, hzM, hzS, hzD⟩ := hz
    refine ⟨l, r, z, fun i hi hS hD => ?_, hblok⟩
    by_cases hir : i ≤ r
    · exact Or.inl ⟨hlmin i hi hS hD, hir⟩
    · right
      rcases Nat.lt_trichotomy i z with hlt | heq | hgt
      · exact (uch_odno h0 h1 h2 hrD hqz hzM (by omega) hlt hS hD hzS).elim
      · exact heq
      · exact (uch_odno h0 h1 h2 hrD hqz hi hrz hgt hzS hzD hS).elim
  · refine ⟨l, r, 0, fun i hi hS hD => ?_, hblok⟩
    by_cases hir : i ≤ r
    · exact Or.inl ⟨hlmin i hi hS hD, hir⟩
    · exact (hz ⟨i, by omega, hi, hS, hD⟩).elim

/-! ## Лемма 14' -/

/-- Куда попадают места без разности на `[v-34, v)`: отражение `H` и отражение `N` справа от `v`. -/
def otrazh (v : ℤ) (H N : Finset ℤ) : Finset ℤ :=
  H.image (fun i => v - i) ∪ (N.filter (v < ·)).image (fun u => 2 * v - u)

theorem otrazh_card (v : ℤ) (H N : Finset ℤ) :
    (otrazh v H N).card ≤ H.card + (N.filter (v < ·)).card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

/-- Место без разности в `[v-34, v)` лежит в `otrazh`. -/
theorem prom_blizko {W v : ℤ} {A H N : Finset ℤ} {S D : ℤ → Prop}
    (hch : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → u ∉ A → ¬S u)
    (hpr : ∀ u ∈ A, ∀ i, 1 ≤ i → i ≤ 34 → i ∉ H → S (u + i) ∨ D (u - i))
    (hvA : v ∈ A) (hv0 : 0 ≤ v) (hvW : v + 34 ≤ W)
    (hprom : ∀ j, 1 ≤ j → j ≤ 34 → v + j ∉ A)
    {p : ℤ} (hp : v - 34 ≤ p) (hpv : p < v) (hD : ¬D p) : p ∈ otrazh v H N := by
  unfold otrazh
  rw [mem_union, mem_image, mem_image]
  by_cases hH : v - p ∈ H
  · exact Or.inl ⟨v - p, hH, by ring⟩
  · right
    refine ⟨v + (v - p), mem_filter.2 ⟨?_, by omega⟩, by ring⟩
    by_contra hN
    have hS := hpr v hvA (v - p) (by omega) (by omega) hH
    rw [show v - (v - p) = p by ring] at hS
    exact hch _ (by omega) (by omega) hN (hprom _ (by omega) (by omega)) (hS.resolve_right hD)

/-- Если плохих мест `P` мало, какое-то `i` из 1..17 не испорчено. -/
theorem prom_vybor (p : ℤ) (H P : Finset ℤ) (h : H.card + 2 * P.card < 17) :
    ∃ i : ℤ, 1 ≤ i ∧ i ≤ 17 ∧ i ∉ H ∧ p + i ∉ P ∧ p + 2 * i ∉ P := by
  by_contra hn
  push Not at hn
  have hsub : Icc (1 : ℤ) 17 ⊆
      H ∪ (P.image (fun q => q - p) ∪ P.image (fun q => (q - p) / 2)) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    rw [mem_union, mem_union, mem_image, mem_image]
    by_cases hH : i ∈ H
    · exact Or.inl hH
    by_cases hP : p + i ∈ P
    · exact Or.inr (Or.inl ⟨p + i, hP, by ring⟩)
    · exact Or.inr (Or.inr ⟨p + 2 * i, hn i hi1 hi2 hH hP, by omega⟩)
  have h1 := card_le_card hsub
  have h2 : (Icc (1 : ℤ) 17).card = 17 := by simp
  have h3 := card_union_le H (P.image (fun q => q - p) ∪ P.image (fun q => (q - p) / 2))
  have h4 := card_union_le (P.image (fun q => q - p)) (P.image (fun q => (q - p) / 2))
  have h5 : (P.image (fun q => q - p)).card ≤ P.card := card_image_le
  have h6 : (P.image (fun q => (q - p) / 2)).card ≤ P.card := card_image_le
  omega

/-- Плохих мест не больше `|H| + |N|`. -/
theorem prom_plokhie (v : ℤ) (H N : Finset ℤ) :
    (otrazh v H N ∪ N.filter (· < v)).card ≤ H.card + N.card := by
  have h1 := card_union_le (otrazh v H N) (N.filter (· < v))
  have h2 := otrazh_card v H N
  have h3 : (N.filter (v < ·)).card + (N.filter (· < v)).card ≤ N.card := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · rw [disjoint_filter]
      intro x _ h
      omega
  omega

/-- Индукция влево: места без разности не лежат левее `v-34`. -/
theorem prom_vlevo {W v : ℤ} {A H N : Finset ℤ} {S D : ℤ → Prop}
    (hc : 2 * H.card + N.card ≤ 8)
    (hch : ∀ u, 0 ≤ u → u ≤ W → u ∉ N → (u ∈ A → (S u ∧ ¬D u) ∨ (¬S u ∧ D u)) ∧
      (u ∉ A → ¬S u ∧ ¬D u))
    (hpr : ∀ u ∈ A, ∀ i, 1 ≤ i → i ≤ 34 → i ∉ H → S (u + i) ∨ D (u - i))
    (hvW : v + 34 ≤ W)
    (hbl : ∀ p, v - 34 ≤ p → p < v → ¬D p → p ∈ otrazh v H N) :
    ∀ m : ℕ, ∀ p : ℤ, 0 ≤ p → p < v → v - p ≤ m → ¬D p → v - 34 ≤ p := by
  intro m
  induction m with
  | zero => intro p _ _ _ _; omega
  | succ m ih =>
    intro p hp0 hpv hpm hD
    by_contra hlev
    obtain ⟨i, hi1, hi2, hiH, hP1, hP2⟩ :=
      prom_vybor p H (otrazh v H N ∪ N.filter (· < v)) (by
        have := prom_plokhie v H N
        omega)
    -- хорошее место правее `p` чистое и накрыто разностью
    have khor : ∀ q, p < q → q < v → q ∉ otrazh v H N ∪ N.filter (· < v) → D q ∧ q ∉ N := by
      intro q hq hqv hqP
      rw [mem_union, not_or, mem_filter, not_and] at hqP
      refine ⟨?_, fun hN => hqP.2 hN hqv⟩
      by_contra hDq
      exact hqP.1 (hbl q (ih q (by omega) hqv (by push_cast at hpm; omega) hDq) hqv hDq)
    obtain ⟨hD1, hN1⟩ := khor (p + i) (by omega) (by omega) hP1
    obtain ⟨hD2, hN2⟩ := khor (p + 2 * i) (by omega) (by omega) hP2
    have hA1 : p + i ∈ A := by
      by_contra hA
      exact ((hch (p + i) (by omega) (by omega) hN1).2 hA).2 hD1
    have hS2 : ¬S (p + 2 * i) := by
      obtain ⟨ha, hb⟩ := hch (p + 2 * i) (by omega) (by omega) hN2
      by_cases hA : p + 2 * i ∈ A
      · rcases ha hA with h | h
        · exact (h.2 hD2).elim
        · exact h.1
      · exact (hb hA).1
    have h := hpr (p + i) hA1 i hi1 (by omega) hiH
    rw [show p + i + i = p + 2 * i by ring, show p + i - i = p by ring] at h
    exact hD (h.resolve_left hS2)

theorem lemma_promezhutok : LemmaPromezhutok := by
  intro W v A H N S D _ hc hch hpr hvA hv0 hvW hprom
  have hbl : ∀ p, v - 34 ≤ p → p < v → ¬D p → p ∈ otrazh v H N := fun p h1 h2 h3 =>
    prom_blizko (fun u h0 hW hN hA => ((hch u h0 hW hN).2 hA).1) hpr hvA hv0 hvW hprom h1 h2 h3
  have hsub : ((Ico 0 v).filter fun p => ¬D p) ⊆ otrazh v H N := by
    intro p hp
    obtain ⟨hp1, hD⟩ := mem_filter.1 hp
    obtain ⟨hp0, hpv⟩ := mem_Ico.1 hp1
    exact hbl p (prom_vlevo hc hch hpr hvW hbl (v - p).toNat p hp0 hpv (by omega) hD) hpv hD
  exact (card_le_card hsub).trans ((otrazh_card v H N).trans
    (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _))

end Granica.Porog

#print axioms Granica.Porog.lemma_uchastok
#print axioms Granica.Porog.lemma_promezhutok
