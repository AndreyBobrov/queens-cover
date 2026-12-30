import Granica.Porog.Osnova2

/-!
# Почти квадрат (kraya.md, лемма 7)

Если пустых мест в краях мало, стороны прямоугольника отличаются не больше чем на 3.
-/

namespace Granica.Porog

open Finset

/-! ## Перестановка столбцов и строк -/

/-- Столбцы и строки поменяли местами: суммы те же, разности с другим знаком. -/
lemma linii_perestanovka {k : ℕ} {A B S D : Finset ℤ} (h : Linii k A B S D) :
    Linii k B A S (D.image (- ·)) where
  nakryto := fun y hy x hx => (h.nakryto x hx y hy).imp (fun hs => by rwa [add_comm])
    (fun hd => mem_image.2 ⟨_, hd, by ring⟩)
  doskaA := h.doskaB
  doskaB := h.doskaA
  razA := h.razB
  razB := h.razA
  razS := h.razS
  razD := card_image_le.trans h.razD
  chetS := h.chetS
  chetD := fun r => by
    refine le_trans ?_ (h.chetD r)
    rw [filter_image]
    refine card_image_le.trans (card_le_card fun d hd => ?_)
    have hd' := mem_filter.1 hd
    exact mem_filter.2 ⟨hd'.1, by have := hd'.2; omega⟩

/-- Пустых мест от перестановки столько же. -/
lemma pustye_perestanovka (k : ℕ) (A B : Finset ℤ) (a₁ a₂ b₁ b₂ : ℤ) :
    pustye k B A b₁ b₂ a₁ a₂ = pustye k A B a₁ a₂ b₁ b₂ := Nat.add_comm _ _

/-! ## Подсчёт клеток на прямой -/

/-- Клетки (f i, g i) при 0 ≤ i ≤ m: свободные дают разные числа `h i` из `T`,
каждое пустое место из `P` или `Q` портит не больше одной. -/
private lemma gruppa (A B P Q T : Finset ℤ) (m : ℤ) (f g h : ℤ → ℤ)
    (hf : f.Injective) (hg : g.Injective) (hh : h.Injective)
    (hP : ∀ i, 0 ≤ i → i ≤ m → f i ∈ P) (hQ : ∀ i, 0 ≤ i → i ≤ m → g i ∈ Q)
    (hT : ∀ i, 0 ≤ i → i ≤ m → f i ∈ A → g i ∈ B → h i ∈ T) :
    m + 1 ≤ (T.card : ℤ) + (P \ A).card + (Q \ B).card := by
  have h0 : Icc 0 m ⊆ ((Icc 0 m).filter fun i => f i ∈ A ∧ g i ∈ B) ∪
      ((Icc 0 m).filter fun i => f i ∉ A) ∪ ((Icc 0 m).filter fun i => g i ∉ B) := by
    intro i hi
    simp only [mem_union, mem_filter, hi, true_and]
    tauto
  have h1 : ((Icc 0 m).filter fun i => f i ∈ A ∧ g i ∈ B).card ≤ T.card := by
    refine card_le_card_of_injOn h (fun i hi => ?_) hh.injOn
    obtain ⟨hi, hA, hB⟩ := mem_filter.1 hi
    exact hT i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2 hA hB
  have h2 : ((Icc 0 m).filter fun i => f i ∉ A).card ≤ (P \ A).card := by
    refine card_le_card_of_injOn f (fun i hi => ?_) hf.injOn
    obtain ⟨hi, hA⟩ := mem_filter.1 hi
    exact mem_sdiff.2 ⟨hP i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2, hA⟩
  have h3 : ((Icc 0 m).filter fun i => g i ∉ B).card ≤ (Q \ B).card := by
    refine card_le_card_of_injOn g (fun i hi => ?_) hg.injOn
    obtain ⟨hi, hB⟩ := mem_filter.1 hi
    exact mem_sdiff.2 ⟨hQ i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2, hB⟩
  have h4 := (card_le_card h0).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [Int.card_Icc] at h4
  omega

/-- Две незанятые суммы одной чётности, на `u` выше правого нижнего угла и на `v` ниже левого
верхнего (можно одну и ту же): почти все их клетки у углов дают разности одной чётности. -/
private lemma dve_summy {k : ℕ} {A B S D : Finset ℤ} {a₁ a₂ b₁ b₂ u v : ℤ}
    (hN : Nakryto A B S D) (hD : ∀ r : ℤ, (D.filter (· % 2 = r)).card ≤ k + 2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hWH : 4 * (k : ℤ) < (a₂ - a₁) + (b₂ - b₁) + u + v)
    (hr : (a₂ + b₁ + u) % 2 = (a₁ + b₂ - v) % 2)
    (hsu : a₂ + b₁ + u ∉ S) (hsv : a₁ + b₂ - v ∉ S) :
    (k : ℤ) ≤ u + v + pustye k A B a₁ a₂ b₁ b₂ := by
  set T := D.filter (· % 2 = (a₂ + b₁ + u) % 2) with hTdef
  have g1 := gruppa A B (Icc (a₂ - k) a₂) (Icc b₁ (b₁ + k))
    (T.filter (· ≤ b₁ - a₂ + 2 * k - u)) (k - u)
    (fun i => a₂ - i) (fun i => b₁ + i + u) (fun i => b₁ - a₂ + 2 * i + u)
    (fun i j e => by simp only at e; omega) (fun i j e => by simp only at e; omega)
    (fun i j e => by simp only at e; omega)
    (fun i h0 h1 => mem_Icc.2 (by constructor <;> omega))
    (fun i h0 h1 => mem_Icc.2 (by constructor <;> omega))
    (fun i h0 h1 hA hB => by
      have hd := (hN _ hA _ hB).resolve_left (fun hs => hsu (by convert hs using 1; ring))
      have e : b₁ + i + u - (a₂ - i) = b₁ - a₂ + 2 * i + u := by ring
      rw [e] at hd
      exact mem_filter.2 ⟨mem_filter.2 ⟨hd, by omega⟩, by omega⟩)
  have g2 := gruppa A B (Icc a₁ (a₁ + k)) (Icc (b₂ - k) b₂)
    (T.filter (¬ · ≤ b₁ - a₂ + 2 * k - u)) (k - v)
    (fun i => a₁ + i) (fun i => b₂ - i - v) (fun i => b₂ - a₁ - 2 * i - v)
    (fun i j e => by simp only at e; omega) (fun i j e => by simp only at e; omega)
    (fun i j e => by simp only at e; omega)
    (fun i h0 h1 => mem_Icc.2 (by constructor <;> omega))
    (fun i h0 h1 => mem_Icc.2 (by constructor <;> omega))
    (fun i h0 h1 hA hB => by
      have hd := (hN _ hA _ hB).resolve_left (fun hs => hsv (by convert hs using 1; ring))
      have e : b₂ - i - v - (a₁ + i) = b₂ - a₁ - 2 * i - v := by ring
      rw [e] at hd
      exact mem_filter.2 ⟨mem_filter.2 ⟨hd, by omega⟩, by omega⟩)
  have g3 := card_filter_add_card_filter_not (s := T) (· ≤ b₁ - a₂ + 2 * (k : ℤ) - u)
  have g4 : T.card ≤ k + 2 := hD _
  unfold pustye pustyeKraya
  clear_value T
  push_cast
  omega

/-! ## Выбор незанятых сумм -/

/-- Три разные суммы внутри зазора не могут быть заняты все, если занятых там не больше двух. -/
private lemma ne_vse_tri {S : Finset ℤ} {p q : ℤ}
    (h : (S.filter fun s => p < s ∧ s < q).card ≤ 2) (x y z : ℤ) (h1 : x ∈ S) (h2 : y ∈ S)
    (h3 : z ∈ S) (hx : p < x) (hx' : x < q) (hy : p < y) (hy' : y < q) (hz : p < z) (hz' : z < q)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have h4 : ({x, y, z} : Finset ℤ) ⊆ S.filter fun s => p < s ∧ s < q := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_filter.2 ⟨h1, hx, hx'⟩
    · exact mem_filter.2 ⟨h2, hy, hy'⟩
    · exact mem_filter.2 ⟨h3, hz, hz'⟩
  have h5 := card_le_card h4
  rw [card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at h5
  omega

/-- В зазоре (p, q) шириной от 4 найдутся незанятые суммы одной чётности у обоих концов. -/
private lemma vybor {S : Finset ℤ} {p q : ℤ} (hpq : p + 4 ≤ q)
    (h : (S.filter fun s => p < s ∧ s < q).card ≤ 2) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 8 ∧ (p + u) % 2 = (q - v) % 2 ∧ p + u ∉ S ∧ q - v ∉ S := by
  have hT := ne_vse_tri h
  by_contra hno
  push Not at hno
  have hP : ∀ u v : ℤ, 0 ≤ u → 0 ≤ v → u + v ≤ 8 → (p + u) % 2 = (q - v) % 2 →
      p + u ∈ S ∨ q - v ∈ S := fun u v h1 h2 h3 h4 => by
    by_cases h5 : p + u ∈ S
    · exact Or.inl h5
    · exact Or.inr (hno u v h1 h2 h3 h4 h5)
  by_cases hG : q ≤ p + 8
  · -- узкий зазор: одна сумма из трёх, u + v = q - p
    have hO : ∀ u : ℤ, 0 ≤ u → u ≤ 3 → p + u ∈ S := fun u h1 h2 => by
      have h3 := hP u (q - p - u) h1 (by omega) (by omega) (by congr 1; ring)
      have e : q - (q - p - u) = p + u := by ring
      rw [e] at h3
      exact h3.elim id id
    exact hT _ _ _ (hO 1 (by omega) (by omega)) (hO 2 (by omega) (by omega))
      (hO 3 (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · -- широкий зазор: три непересекающиеся пары, в каждой занята хотя бы одна
    have hR : ∀ v₁ v₂ v₃ : ℤ, 1 ≤ v₁ → 1 ≤ v₂ → 1 ≤ v₃ → v₁ ≤ 4 → v₂ ≤ 4 → v₃ ≤ 4 →
        v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ → (p + 1 ∈ S ∨ q - v₁ ∈ S) → (p + 2 ∈ S ∨ q - v₂ ∈ S) →
        (p + 3 ∈ S ∨ q - v₃ ∈ S) → False := by
      intro v₁ v₂ v₃ l₁ l₂ l₃ m₁ m₂ m₃ n₁ n₂ n₃ c₁ c₂ c₃
      rcases c₁ with c₁ | c₁ <;> rcases c₂ with c₂ | c₂ <;> rcases c₃ with c₃ | c₃ <;>
        exact hT _ _ _ c₁ c₂ c₃ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
    rcases Int.emod_two_eq_zero_or_one (q - p) with hc | hc
    · exact hR 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (hP 1 1 (by omega) (by omega) (by omega) (by omega))
        (hP 2 2 (by omega) (by omega) (by omega) (by omega))
        (hP 3 3 (by omega) (by omega) (by omega) (by omega))
    · exact hR 2 1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (hP 1 2 (by omega) (by omega) (by omega) (by omega))
        (hP 2 1 (by omega) (by omega) (by omega) (by omega))
        (hP 3 4 (by omega) (by omega) (by omega) (by omega))

/-! ## Сама лемма -/

/-- Высота не больше ширины плюс 3. -/
private lemma ne_vyshe (h6 : LemmaZazor) {k : ℕ} {A B S D : Finset ℤ} {a₁ a₂ b₁ b₂ : ℤ}
    (hL : Linii k A B S D) (hA : Kraya A a₁ a₂) (hB : Kraya B b₁ b₂)
    (hE : pustye k A B a₁ a₂ b₁ b₂ + 9 ≤ k) : (b₂ - b₁) - (a₂ - a₁) ≤ 3 := by
  by_contra hc
  have hW : (A.card : ℤ) ≤ a₂ - a₁ + 1 := by
    have h1 := card_le_card (fun x hx => mem_Icc.2 (hA.mezhdu x hx) : A ⊆ Icc a₁ a₂)
    have h2 := (hA.mezhdu a₁ hA.levyj).2
    rw [Int.card_Icc] at h1
    omega
  have h1 := h6 A B S D a₁ a₂ b₁ b₂ hL.nakryto hA hB (by omega)
  have hrA := hL.razA
  have hrS := hL.razS
  have hrD := hL.razD
  obtain ⟨u, v, hu, hv, huv, hr, hsu, hsv⟩ :=
    vybor (S := S) (p := a₂ + b₁) (q := a₁ + b₂) (by omega) (by omega)
  have h2 := dve_summy hL.nakryto hL.chetD hu hv (by omega) hr hsu hsv
  omega

/-- Лемма 7 (почти квадрат). -/
theorem lemma_kvadrat (h : LemmaZazor) : LemmaKvadrat := by
  intro k A B S D a₁ a₂ b₁ b₂ hL hA hB hE
  have h1 := ne_vyshe h hL hA hB hE
  have h2 := ne_vyshe h (linii_perestanovka hL) hB hA (by rwa [pustye_perestanovka])
  exact abs_le.2 ⟨by omega, by omega⟩

#print axioms lemma_kvadrat

end Granica.Porog
