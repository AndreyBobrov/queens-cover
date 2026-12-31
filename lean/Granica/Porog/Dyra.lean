import Granica.Porog.Osnova2

/-!
# Порог: лемма 8 (дыра)

Текст для людей: `dokazatelstva/kraya.md`, лемма 8. Все диагонали ближе k-E-7 к центру
прямоугольника заняты. Расстояния удвоены, разности на прямой `s` записаны как `s - 2x`.
-/

namespace Granica.Porog

open Finset

/-! ## Отражение x -> -x -/

/-- Отражённое множество. -/
private def otr (A : Finset ℤ) : Finset ℤ := A.image fun x => -x

private theorem mem_otr {A : Finset ℤ} {x : ℤ} : x ∈ otr A ↔ -x ∈ A := by
  unfold otr
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [neg_neg]
  · intro h
    exact ⟨-x, h, neg_neg x⟩

private theorem card_otr (A : Finset ℤ) : (otr A).card = A.card :=
  card_image_of_injective _ neg_injective

/-- Отражение меняет местами суммы и разности. -/
private theorem Linii.otrazhenie {k : ℕ} {A B S D : Finset ℤ} (h : Linii k A B S D) :
    Linii k (otr A) B D S where
  nakryto := by
    intro x hx y hy
    rcases h.nakryto _ (mem_otr.1 hx) y hy with h1 | h1
    · right
      rwa [show y - x = -x + y by ring]
    · left
      rwa [show x + y = y - -x by ring]
  doskaA := by
    intro x hx
    have := h.doskaA _ (mem_otr.1 hx)
    omega
  doskaB := h.doskaB
  razA := by rw [card_otr]; exact h.razA
  razB := h.razB
  razS := h.razD
  razD := h.razS
  chetS := h.chetD
  chetD := h.chetS

private theorem Kraya.otrazhenie {A : Finset ℤ} {a b : ℤ} (h : Kraya A a b) : Kraya (otr A) (-b) (-a) where
  levyj := by rw [mem_otr, neg_neg]; exact h.pravyj
  pravyj := by rw [mem_otr, neg_neg]; exact h.levyj
  mezhdu := by
    intro x hx
    have := h.mezhdu _ (mem_otr.1 hx)
    omega

private theorem card_raznost_otr (A : Finset ℤ) (p q p' q' : ℤ) (hp : p' = -q) (hq : q' = -p) :
    (Icc p' q' \ otr A).card = (Icc p q \ A).card := by
  rw [← card_otr (Icc p q \ A)]
  congr 1
  ext x
  rw [mem_otr, mem_sdiff, mem_sdiff, mem_otr, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨by omega, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨by omega, h'⟩

private theorem pustyeKraya_otr (k : ℕ) (A : Finset ℤ) (a b : ℤ) :
    pustyeKraya k (otr A) (-b) (-a) = pustyeKraya k A a b := by
  unfold pustyeKraya
  rw [card_raznost_otr A (b - k) b _ _ rfl (by ring), card_raznost_otr A a (a + k) _ _ (by ring) rfl,
    Nat.add_comm]

private theorem pustye_otr (k : ℕ) (A B : Finset ℤ) (a₁ a₂ b₁ b₂ : ℤ) :
    pustye k (otr A) B (-a₂) (-a₁) b₁ b₂ = pustye k A B a₁ a₂ b₁ b₂ := by
  unfold pustye
  rw [pustyeKraya_otr]

/-! ## Счёт на одной прямой -/

/-- Между крайними элементами не меньше |A| - 1. -/
private theorem shirina {A : Finset ℤ} {a b : ℤ} {m : ℕ} (h : Kraya A a b) (hm : m ≤ A.card) :
    (m : ℤ) ≤ b - a + 1 := by
  have h1 : A.card ≤ (Icc a b).card := card_le_card fun x hx => mem_Icc.2 (h.mezhdu x hx)
  rw [Int.card_Icc] at h1
  have h2 := (h.mezhdu _ h.pravyj).1
  omega

/-- На свободной прямой `s` каждое пустое место портит не больше одной клетки. -/
private theorem polosa {A B S D : Finset ℤ} (hN : Nakryto A B S D) {s : ℤ} (hs : s ∉ S)
    (T P Q : Finset ℤ) (hT : ∀ x ∈ T, x ∈ P ∧ s - x ∈ Q) :
    T.card ≤ (T.filter fun x => s - 2 * x ∈ D).card + ((P \ A).card + (Q \ B).card) := by
  have h1 : T ⊆ (T.filter fun x => s - 2 * x ∈ D) ∪ ((P \ A) ∪ (Q \ B).image fun y => s - y) := by
    intro x hx
    obtain ⟨hP, hQ⟩ := hT x hx
    by_cases hA : x ∈ A
    · by_cases hB : s - x ∈ B
      · refine mem_union_left _ (mem_filter.2 ⟨hx, ?_⟩)
        rcases hN x hA _ hB with h | h
        · exact absurd (by rwa [show x + (s - x) = s by ring] at h) hs
        · rwa [show s - x - x = s - 2 * x by ring] at h
      · exact mem_union_right _ (mem_union_right _
          (mem_image.2 ⟨s - x, mem_sdiff.2 ⟨hQ, hB⟩, by ring⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨hP, hA⟩))
  have h2 := card_le_card h1
  have h3 := card_union_le (T.filter fun x => s - 2 * x ∈ D)
    ((P \ A) ∪ (Q \ B).image fun y => s - y)
  have h4 := card_union_le (P \ A) ((Q \ B).image fun y => s - y)
  have h5 : ((Q \ B).image fun y => s - y).card ≤ (Q \ B).card := card_image_le
  omega

/-- Три непересекающиеся группы разностей одной чётности. -/
private theorem tri_gruppy {k : ℕ} {D : Finset ℤ} (s : ℤ)
    (hD : (D.filter (· % 2 = s % 2)).card ≤ k + 2) (T₁ M T₂ : Finset ℤ)
    (h₁ : ∀ x ∈ T₁, ∀ y ∈ M, x < y) (h₂ : ∀ x ∈ M, ∀ y ∈ T₂, x < y) (h₃ : ∀ x ∈ T₁, ∀ y ∈ T₂, x < y)
    (hM : ∀ x ∈ M, s - 2 * x ∈ D) :
    (T₁.filter fun x => s - 2 * x ∈ D).card + M.card + (T₂.filter fun x => s - 2 * x ∈ D).card
      ≤ k + 2 := by
  refine le_trans ?_ hD
  have d1 : Disjoint (T₁.filter fun x => s - 2 * x ∈ D) M := by
    rw [disjoint_left]
    intro x hx hx'
    exact lt_irrefl _ (h₁ x (mem_filter.1 hx).1 x hx')
  have d2 : Disjoint ((T₁.filter fun x => s - 2 * x ∈ D) ∪ M)
      (T₂.filter fun x => s - 2 * x ∈ D) := by
    rw [disjoint_left]
    intro x hx hx'
    rcases mem_union.1 hx with h | h
    · exact lt_irrefl _ (h₃ x (mem_filter.1 h).1 x (mem_filter.1 hx').1)
    · exact lt_irrefl _ (h₂ x h x (mem_filter.1 hx').1)
  rw [← card_union_of_disjoint d1, ← card_union_of_disjoint d2]
  refine card_le_card_of_injOn (fun x => s - 2 * x) ?_ ?_
  · intro x hx
    have hxD : s - 2 * x ∈ D := by
      rcases mem_union.1 hx with h | h
      · rcases mem_union.1 h with h | h
        · exact (mem_filter.1 h).2
        · exact hM x h
      · exact (mem_filter.1 h).2
    refine mem_filter.2 ⟨hxD, ?_⟩
    show (s - 2 * x) % 2 = s % 2
    omega
  · intro x _ y _ hxy
    have : s - 2 * x = s - 2 * y := hxy
    omega

/-- Арифметика: `u` и `v` это |κ| и |κ'|, `t` удвоенное расстояние от `s` до центра. -/
private theorem moduli {a₁ a₂ b₁ b₂ s t u v : ℤ}
    (hu : u = |a₁ + b₂ - s|) (hv : v = |s - a₂ - b₁|) (ht : t = |2 * s - (a₁ + a₂ + b₁ + b₂)|)
    (hK : |(a₂ - a₁) - (b₂ - b₁)| ≤ 3) :
    0 ≤ t ∧ t ≤ 2 * u + 3 ∧ t ≤ 2 * v + 3 ∧ 0 ≤ u ∧ 0 ≤ v ∧ (u + v ≤ t ∨ u + v ≤ 3) := by
  have hK' := abs_le.1 hK
  clear hK
  rcases abs_cases (a₁ + b₂ - s) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (s - a₂ - b₁) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (2 * s - (a₁ + a₂ + b₁ + b₂)) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rw [h1] at hu <;> rw [h2] at hv <;> rw [h3] at ht <;> clear h1 h2 h3 <;>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Ближайшая к центру незанятая диагональ, если это сумма, не ближе k-E-7. -/
private theorem blizhajshaya {k : ℕ} {A B S D : Finset ℤ} {a₁ a₂ b₁ b₂ : ℤ} (hL : Linii k A B S D)
    (hA : Kraya A a₁ a₂) (hB : Kraya B b₁ b₂) (hE : pustye k A B a₁ a₂ b₁ b₂ + 20 ≤ k)
    (hK : |(a₂ - a₁) - (b₂ - b₁)| ≤ 3) {s : ℤ} (hs : s ∉ S)
    (hD : ∀ d : ℤ, |2 * d - (b₁ + b₂ - a₁ - a₂)| < |2 * s - (a₁ + a₂ + b₁ + b₂)| → d ∈ D) :
    2 * ((k : ℤ) - pustye k A B a₁ a₂ b₁ b₂ - 7) ≤ |2 * s - (a₁ + a₂ + b₁ + b₂)| := by
  have hW := shirina hA hL.razA
  have hH := shirina hB hL.razB
  have hch := hL.chetD (s % 2)
  have hN := hL.nakryto
  clear hL hA hB
  obtain ⟨t, ht⟩ : ∃ t, t = |2 * s - (a₁ + a₂ + b₁ + b₂)| := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = |a₁ + b₂ - s| := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = |s - a₂ - b₁| := ⟨_, rfl⟩
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := moduli hu hv ht hK
  rw [← ht] at hD ⊢
  clear hK ht
  -- края двух участков прямой: u = max(κ, -κ), v = max(κ', -κ')
  have hu1 : a₁ + b₂ - s ≤ u := hu ▸ le_abs_self _
  have hu2 : -(a₁ + b₂ - s) ≤ u := hu ▸ neg_le_abs _
  have hu3 : u = a₁ + b₂ - s ∨ u = -(a₁ + b₂ - s) := hu ▸ abs_choice _
  have hv1 : s - a₂ - b₁ ≤ v := hv ▸ le_abs_self _
  have hv2 : -(s - a₂ - b₁) ≤ v := hv ▸ neg_le_abs _
  have hv3 : v = s - a₂ - b₁ ∨ v = -(s - a₂ - b₁) := hv ▸ abs_choice _
  clear hu hv
  obtain ⟨l₁, hl₁⟩ : ∃ l, l = max a₁ (s - b₂) := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r, r = min a₁ (s - b₂) + k := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l, l = max a₂ (s - b₁) - k := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r, r = min a₂ (s - b₁) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 2 * s - (b₁ + b₂ - a₁ - a₂) := ⟨_, rfl⟩
  have dl₁ : r₁ - l₁ = k - u := by omega
  have dl₂ : r₂ - l₂ = k - v := by omega
  have kr₁ : 4 * r₁ ≤ z - 2 * u + 2 := by omega
  have kl₂ : z + 2 * v - 2 ≤ 4 * l₂ := by omega
  have p₁ := polosa hN hs (Icc l₁ (r₁ - 2)) (Icc a₁ (a₁ + k)) (Icc (b₂ - k) b₂) (by
    intro x hx
    rw [mem_Icc] at hx
    rw [mem_Icc, mem_Icc]
    omega)
  have p₂ := polosa hN hs (Icc (l₂ + 2) r₂) (Icc (a₂ - k) a₂) (Icc b₁ (b₁ + k)) (by
    intro x hx
    rw [mem_Icc] at hx
    rw [mem_Icc, mem_Icc]
    omega)
  have hTri := tri_gruppy s hch (Icc l₁ (r₁ - 2)) (Icc ((z - t) / 4 + 1) ((z + t - 1) / 4))
    (Icc (l₂ + 2) r₂)
    (by
      intro x hx y hy
      rw [mem_Icc] at hx hy
      clear p₁ p₂ hl₁ hr₁ hl₂ hr₂
      omega)
    (by
      intro x hx y hy
      rw [mem_Icc] at hx hy
      clear p₁ p₂ hl₁ hr₁ hl₂ hr₂
      omega)
    (by
      intro x hx y hy
      rw [mem_Icc] at hx hy
      clear p₁ p₂ hl₁ hr₁ hl₂ hr₂
      omega)
    (by
      intro x hx
      rw [mem_Icc] at hx
      apply hD
      rw [abs_lt]
      clear p₁ p₂ hl₁ hr₁ hl₂ hr₂
      omega)
  have hEE : (Icc a₁ (a₁ + k) \ A).card + (Icc (b₂ - k) b₂ \ B).card
      + ((Icc (a₂ - k) a₂ \ A).card + (Icc b₁ (b₁ + k) \ B).card) = pustye k A B a₁ a₂ b₁ b₂ := by
    unfold pustye pustyeKraya
    omega
  rw [Int.card_Icc] at p₁ p₂ hTri
  generalize pustye k A B a₁ a₂ b₁ b₂ = E at *
  clear hl₁ hr₁ hl₂ hr₂ hu1 hu2 hu3 hv1 hv2 hv3 hD hN hs hch hW hH kr₁ kl₂ hz
  have hM : t ≤ 2 * (((z + t - 1) / 4 + 1 - ((z - t) / 4 + 1)).toNat : ℤ) + 2 := by omega
  generalize ((z + t - 1) / 4 + 1 - ((z - t) / 4 + 1)).toNat = m at *
  have n₁ : (k : ℤ) - u - 1 ≤ ((r₁ - 2 + 1 - l₁).toNat : ℤ) := by omega
  have n₂ : (k : ℤ) - v - 1 ≤ ((r₂ + 1 - (l₂ + 2)).toNat : ℤ) := by omega
  generalize (r₁ - 2 + 1 - l₁).toNat = c₁ at *
  generalize (r₂ + 1 - (l₂ + 2)).toNat = c₂ at *
  omega

/-- Лемма 8 (дыра). -/
theorem lemma_dyra : LemmaDyra := by
  intro k A B S D a₁ a₂ b₁ b₂ hL hA hB hE hK
  -- сильная индукция по удвоенному расстоянию, сразу для сумм и разностей
  have hInd : ∀ n : ℕ, (n : ℤ) < 2 * ((k : ℤ) - pustye k A B a₁ a₂ b₁ b₂ - 7) →
      (∀ s : ℤ, |2 * s - (a₁ + a₂ + b₁ + b₂)| = n → s ∈ S) ∧
      (∀ d : ℤ, |2 * d - (b₁ + b₂ - a₁ - a₂)| = n → d ∈ D) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      constructor
      · intro s hs
        by_contra hsS
        have h := blizhajshaya hL hA hB hE hK hsS (by
          intro d hd
          rw [hs] at hd
          have h0 := Int.toNat_of_nonneg (abs_nonneg (2 * d - (b₁ + b₂ - a₁ - a₂)))
          exact (ih _ (by omega) (by omega)).2 d h0.symm)
        omega
      · intro d hd
        by_contra hdD
        have e1 : ∀ x : ℤ, 2 * x - (-a₂ + -a₁ + b₁ + b₂) = 2 * x - (b₁ + b₂ - a₁ - a₂) := by
          intro x; ring
        have e2 : ∀ x : ℤ, 2 * x - (b₁ + b₂ - -a₂ - -a₁) = 2 * x - (a₁ + a₂ + b₁ + b₂) := by
          intro x; ring
        have h := blizhajshaya hL.otrazhenie hA.otrazhenie hB (by rw [pustye_otr]; exact hE)
          (by rwa [show -a₁ - -a₂ = a₂ - a₁ by ring]) hdD (by
          intro s hs
          rw [e1, e2, hd] at hs
          have h0 := Int.toNat_of_nonneg (abs_nonneg (2 * s - (a₁ + a₂ + b₁ + b₂)))
          exact (ih _ (by omega) (by omega)).1 s h0.symm)
        rw [pustye_otr, e1] at h
        omega
  constructor
  · intro s hs
    have h0 := Int.toNat_of_nonneg (abs_nonneg (2 * s - (a₁ + a₂ + b₁ + b₂)))
    exact (hInd _ (by omega)).1 s h0.symm
  · intro d hd
    have h0 := Int.toNat_of_nonneg (abs_nonneg (2 * d - (b₁ + b₂ - a₁ - a₂)))
    exact (hInd _ (by omega)).2 d h0.symm

end Granica.Porog

#print axioms Granica.Porog.lemma_dyra
