import Granica.Porog.Osnova3

/-!
# Порог: теорема K' (коллапс) и следствие о середине

Текст для людей: `dokazatelstva/porog2m.md`, раздел 2, и `porog7.md`, раздел 2.
Утверждение об одной оси (`os_itog`) доказано для произвольных множеств и применено дважды:
к столбцам и, после перестановки `A <-> B`, `D -> -D`, к строкам.
-/

namespace Granica.Porog

open Finset

/-! ## Счёт пустых мест -/

private theorem raz_kraya {A : Finset ℤ} {a b : ℤ} (h : Kraya A a b) : (A.card : ℤ) ≤ b - a + 1 := by
  have h1 : A ⊆ Icc a b := fun x hx => mem_Icc.2 (h.mezhdu x hx)
  have h2 := card_le_card h1
  have h3 := h.mezhdu _ h.levyj
  rw [Int.card_Icc] at h2
  omega

/-- Пустых мест между крайними ровно столько, сколько не хватает до полного отрезка. -/
private theorem pusto_vnutri {A : Finset ℤ} {a b : ℤ} (h : Kraya A a b) :
    ((Icc a b \ A).card : ℤ) = b - a + 1 - A.card := by
  have h1 : A ⊆ Icc a b := fun x hx => mem_Icc.2 (h.mezhdu x hx)
  have h2 := card_sdiff_add_card_eq_card h1
  have h3 := h.mezhdu _ h.levyj
  rw [Int.card_Icc] at h2
  omega

/-- Пустые места отрезка через занятые. -/
private theorem pusto_otrezok (A : Finset ℤ) (p : ℤ) (k : ℕ) :
    (Icc p (p + k) \ A).card + (Icc p (p + k) ∩ A).card = k + 1 := by
  rw [card_sdiff_add_card_inter, Int.card_Icc]
  omega

/-- Края перекрываются, только когда пустых мест почти нет. -/
private theorem kraya_cherez_vnutri {k : ℕ} {A : Finset ℤ} {a b : ℤ} (h : Kraya A a b)
    (hk : 1 ≤ k) (hA : 2 * k ≤ A.card) : pustyeKraya k A a b ≤ (Icc a b \ A).card + 2 := by
  have h1 := raz_kraya h
  have h2 := pusto_vnutri h
  have hL : Icc a (a + k) \ A ⊆ Icc a b \ A :=
    sdiff_subset_sdiff (Icc_subset_Icc le_rfl (by omega)) (Subset.refl _)
  have hR : Icc (b - k) b \ A ⊆ Icc a b \ A :=
    sdiff_subset_sdiff (Icc_subset_Icc (by omega) le_rfl) (Subset.refl _)
  unfold pustyeKraya
  by_cases hW : 2 * (k : ℤ) < b - a
  · have hd : Disjoint (Icc a (a + k) \ A) (Icc (b - k) b \ A) := by
      rw [disjoint_left]
      intro x hx hy
      have hx' := mem_Icc.1 (mem_sdiff.1 hx).1
      have hy' := mem_Icc.1 (mem_sdiff.1 hy).1
      omega
    have := card_le_card (union_subset hL hR)
    rw [card_union_of_disjoint hd] at this
    omega
  · have h3 := card_le_card hL
    have h4 := card_le_card hR
    omega

/-- Пустых мест в краях мало, если всё множество лежит в двух кусках длины не больше k + 14. -/
private theorem kraya_dva_kuska {k : ℕ} {A : Finset ℤ} {a b v w : ℤ} (h : Kraya A a b)
    (hA : 2 * k ≤ A.card) (hv : v - a ≤ k + 13) (hw : b - w ≤ k + 13)
    (hav : a ≤ v) (hwb : w ≤ b) (hvw : ∀ x ∈ A, x ≤ v ∨ w ≤ x) : pustyeKraya k A a b ≤ 56 := by
  have hL : A ⊆ (Icc a (a + k) ∩ A) ∪ (Ioc (a + k) (a + k + 13) ∪ Icc w b) := by
    intro x hx
    have h1 := h.mezhdu x hx
    have h2 := hvw x hx
    simp only [mem_union, mem_inter, mem_Icc, mem_Ioc, hx, and_true]
    omega
  have hR : A ⊆ (Icc (b - k) (b - k + k) ∩ A) ∪ (Ico (b - k - 13) (b - k) ∪ Icc a v) := by
    intro x hx
    have h1 := h.mezhdu x hx
    have h2 := hvw x hx
    simp only [mem_union, mem_inter, mem_Icc, mem_Ico, hx, and_true]
    omega
  have h1 := (card_le_card hL).trans (card_union_le _ _)
  have h2 := (card_le_card hR).trans (card_union_le _ _)
  have h3 := card_union_le (Ioc (a + (k : ℤ)) (a + k + 13)) (Icc w b)
  have h4 := card_union_le (Ico (b - (k : ℤ) - 13) (b - k)) (Icc a v)
  rw [Int.card_Ioc, Int.card_Icc] at h3
  rw [Int.card_Ico, Int.card_Icc] at h4
  have h5 := pusto_otrezok A a k
  have h6 := pusto_otrezok A (b - k) k
  unfold pustyeKraya
  rw [show b - (k : ℤ) + k = b by ring] at h2 h6
  clear hL hR hvw h
  omega

/-- Пустых мест в краях не больше 2 + m_A. -/
private theorem kraya_cherez_seredinu {k : ℕ} {A : Finset ℤ} {a b : ℤ} (h : Kraya A a b)
    (hA : 2 * k ≤ A.card) : pustyeKraya k A a b ≤ 2 + (seredina k A a b).card := by
  have hP : A ⊆ (Icc a (a + k) ∩ A) ∪ ((Icc (b - k) (b - k + k) ∩ A) ∪ seredina k A a b) := by
    intro x hx
    have h1 := h.mezhdu x hx
    simp only [mem_union, mem_inter, mem_Icc, seredina, mem_filter, hx, and_true, true_and]
    omega
  have h1 := (card_le_card hP).trans (card_union_le _ _)
  have h2 := card_union_le (Icc (b - (k : ℤ)) (b - k + k) ∩ A) (seredina k A a b)
  have h5 := pusto_otrezok A a k
  have h6 := pusto_otrezok A (b - k) k
  unfold pustyeKraya
  rw [show b - (k : ℤ) + k = b by ring] at h1 h2 h6
  omega

/-! ## Одна ось -/

/-- Условия на одну ось: `[a,b]` её края, `c` нижняя строка, у обоих нижних углов диагонали заняты. -/
private structure Os (k : ℕ) (A B S D : Finset ℤ) (a b c t : ℤ) : Prop where
  nakryto : Nakryto A B S D
  krA : Kraya A a b
  krB : Kraya B c t
  razA : 2 * k ≤ A.card
  razB : 2 * k ≤ B.card
  razS : S.card ≤ 2 * k + 1
  razD : D.card ≤ 2 * k + 1
  bolshoe : 100000 ≤ k
  ugol : ∀ i : ℤ, 1 ≤ i → i ≤ 34 → c + i - a ∈ D ∧ b + c + i ∈ S

private theorem otkl_neotr {A B S D : Finset ℤ} {c : ℤ} (h : Nakryto A B S D) (hc : c ∈ B) (x : ℤ) :
    0 ≤ otkl A S D c x := by
  unfold otkl ind
  by_cases hx : x ∈ A
  · rcases h x hx c hc with h1 | h1
    · rw [ite_eq_left h1, ite_eq_left hx]
      split_ifs <;> norm_num
    · rw [ite_eq_left h1, ite_eq_left hx]
      split_ifs <;> norm_num
  · rw [ite_eq_right hx]
    split_ifs <;> norm_num

/-- Чистое место накрыто ровно столько раз, сколько нужно. -/
private theorem chistoe {A S D : Finset ℤ} {c x : ℤ} (h : otkl A S D c x = 0) :
    (x ∈ A → (x + c ∈ S ∧ c - x ∉ D) ∨ (x + c ∉ S ∧ c - x ∈ D)) ∧ (x ∉ A → x + c ∉ S ∧ c - x ∉ D) := by
  unfold otkl ind at h
  by_cases h1 : x + c ∈ S <;> by_cases h2 : c - x ∈ D <;> by_cases h3 : x ∈ A <;>
    simp [h1, h2, h3] at h ⊢

private theorem Os.zapas_le {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (h : Os k A B S D a b c t) :
    zapas A B S D ≤ 4 := by
  have h1 := h.razA
  have h2 := h.razB
  have h3 := h.razS
  have h4 := h.razD
  unfold zapas
  omega

/-- Отступы от левого края. -/
private def ots (A : Finset ℤ) (a : ℤ) : Finset ℤ := A.image (· - a)

private theorem mem_ots {A : Finset ℤ} {a u : ℤ} : u ∈ ots A a ↔ a + u ∈ A := by
  unfold ots
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [show a + (x - a) = x by ring]
  · intro h
    exact ⟨a + u, h, by ring⟩

/-- Лемма 13 для оси: занятые строки `H` и места с потерями `N`. -/
private theorem Os.poteri {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (h : Os k A B S D a b c t) :
    2 * (((Icc (1 : ℤ) 34).filter fun i => c + i ∉ B).card : ℤ)
      + ((Icc 0 (b - a)).filter fun u => otkl A S D c (a + u) ≠ 0).card ≤ 2 * zapas A B S D := by
  have h1 := raz_kraya h.krA
  have h2 := raz_kraya h.krB
  have h3 := h.razA
  have h4 := h.razB
  have h5 := h.bolshoe
  have h6 := hU A B S D a b c t 34 h.nakryto h.krA h.krB (by omega) (by norm_num) (by omega) h.ugol
  have h7 : (((Icc 0 (b - a)).filter fun u => otkl A S D c (a + u) ≠ 0).card : ℤ)
      ≤ ∑ x ∈ Icc a b, otkl A S D c x := by
    calc (((Icc 0 (b - a)).filter fun u => otkl A S D c (a + u) ≠ 0).card : ℤ)
        ≤ ((Icc a b).filter fun x => otkl A S D c x ≠ 0).card := by
          apply Nat.cast_le.2
          apply card_le_card_of_injOn (fun u => a + u)
          · intro u hu
            have hu' := mem_filter.1 (mem_coe.1 hu)
            have hu'' := mem_Icc.1 hu'.1
            exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩, hu'.2⟩)
          · intro u _ v _ huv
            exact add_left_cancel huv
      _ = ∑ x ∈ (Icc a b).filter (fun x => otkl A S D c x ≠ 0), 1 := by simp
      _ ≤ ∑ x ∈ (Icc a b).filter (fun x => otkl A S D c x ≠ 0), otkl A S D c x := by
          apply sum_le_sum
          intro x hx
          have hx1 := (mem_filter.1 hx).2
          have hx2 := otkl_neotr h.nakryto h.krB.levyj x
          omega
      _ ≤ ∑ x ∈ Icc a b, otkl A S D c x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun x _ _ => otkl_neotr h.nakryto h.krB.levyj x
  omega

private theorem Os.zapas_neotr {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (h : Os k A B S D a b c t) : 0 ≤ zapas A B S D := by
  have := h.poteri hU
  omega

/-- Условия лемм 14' и 15'' для отступов. -/
private theorem Os.usloviya {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (h : Os k A B S D a b c t) : ∃ H N : Finset ℤ, 2 * H.card + N.card ≤ 8 ∧
      (∀ u, 0 ≤ u → u ≤ b - a → u ∉ N →
        (u ∈ ots A a → (a + c + u ∈ S ∧ ¬c - a - u ∈ D) ∨ (¬a + c + u ∈ S ∧ c - a - u ∈ D)) ∧
        (u ∉ ots A a → ¬a + c + u ∈ S ∧ ¬c - a - u ∈ D)) ∧
      (∀ u ∈ ots A a, ∀ i, 1 ≤ i → i ≤ 34 → i ∉ H → a + c + (u + i) ∈ S ∨ c - a - (u - i) ∈ D) := by
  refine ⟨(Icc (1 : ℤ) 34).filter fun i => c + i ∉ B,
    (Icc 0 (b - a)).filter fun u => otkl A S D c (a + u) ≠ 0, ?_, ?_, ?_⟩
  · have h1 := h.poteri hU
    have h2 := h.zapas_le
    omega
  · intro u hu0 hu1 hu
    have h0 : otkl A S D c (a + u) = 0 := by
      by_contra hne
      exact hu (mem_filter.2 ⟨mem_Icc.2 ⟨hu0, hu1⟩, hne⟩)
    have h1 := chistoe h0
    rw [mem_ots, show a + c + u = a + u + c by ring, show c - a - u = c - (a + u) by ring]
    exact h1
  · intro u hu i hi1 hi2 hi
    have h0 : c + i ∈ B := by
      by_contra hne
      exact hi (mem_filter.2 ⟨mem_Icc.2 ⟨hi1, hi2⟩, hne⟩)
    rw [show a + c + (u + i) = a + u + (c + i) by ring, show c - a - (u - i) = c + i - (a + u) by ring]
    exact h.nakryto _ (mem_ots.1 hu) _ h0

/-- Разностей не выше левого нижнего угла не больше k + 5. -/
private theorem Os.polovina {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hP : LemmaPolovina)
    (h : Os k A B S D a b c t) : (D.filter (· ≤ c - a)).card ≤ k + 5 := by
  have h0 := (hP A B S D a b c t h.nakryto h.krA h.krB).1
  have h1 := h.razA
  have h2 := h.razB
  have h3 := h.razS
  have h4 := h.razD
  unfold zapas at h0
  omega

/-- Лемма 14': левый конец промежутка в 34 места не дальше k + 13 от края. -/
private theorem Os.levyj {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (hG : LemmaPromezhutok) (hP : LemmaPolovina) (h : Os k A B S D a b c t) {v : ℤ} (hv : v ∈ A)
    (hvb : v + 34 ≤ b) (hpusto : ∀ j, 1 ≤ j → j ≤ 34 → v + j ∉ A) : v - a ≤ k + 13 := by
  obtain ⟨H, N, h1, h2, h3⟩ := h.usloviya hU
  have hva := (h.krA.mezhdu v hv).1
  have h4 := hG (b - a) (v - a) (ots A a) H N (fun u => a + c + u ∈ S) (fun u => c - a - u ∈ D)
    h1 h2 h3 (by rw [mem_ots, show a + (v - a) = v by ring]; exact hv) (by omega) (by omega)
    (by
      intro j hj1 hj2
      rw [mem_ots, show a + (v - a + j) = v + j by ring]
      exact hpusto j hj1 hj2)
  have h5 : ((Ico 0 (v - a)).filter fun p => c - a - p ∈ D).card ≤ (D.filter (· ≤ c - a)).card := by
    apply card_le_card_of_injOn (fun p => c - a - p)
    · intro p hp
      have hp' := mem_filter.1 (mem_coe.1 hp)
      have hp'' := mem_Ico.1 hp'.1
      exact mem_coe.2 (mem_filter.2 ⟨hp'.2, by dsimp only; omega⟩)
    · intro p _ q _ hpq
      exact sub_right_injective hpq
  have h6 := h.polovina hP
  have h7 := card_filter_add_card_filter_not (s := Ico 0 (v - a)) (fun p => c - a - p ∈ D)
  rw [Int.card_Ico] at h7
  clear h2 h3 hpusto
  omega

/-! ## Отражение x -> -x -/

private def otrazh (A : Finset ℤ) : Finset ℤ := A.image fun x => -x

private theorem mem_otrazh {A : Finset ℤ} {x : ℤ} : x ∈ otrazh A ↔ -x ∈ A := by
  unfold otrazh
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [neg_neg]
  · intro h
    exact ⟨-x, h, neg_neg x⟩

private theorem card_otrazh (A : Finset ℤ) : (otrazh A).card = A.card :=
  card_image_of_injective _ neg_injective

/-- Отражение меняет местами суммы и разности, нижняя строка та же. -/
private theorem Os.otr {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (h : Os k A B S D a b c t) :
    Os k (otrazh A) B D S (-b) (-a) c t where
  nakryto := by
    intro x hx y hy
    rcases h.nakryto _ (mem_otrazh.1 hx) y hy with h1 | h1
    · right
      rwa [show y - x = -x + y by ring]
    · left
      rwa [show x + y = y - -x by ring]
  krA := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_otrazh, neg_neg]; exact h.krA.pravyj
    · rw [mem_otrazh, neg_neg]; exact h.krA.levyj
    · intro x hx
      have := h.krA.mezhdu _ (mem_otrazh.1 hx)
      omega
  krB := h.krB
  razA := by rw [card_otrazh]; exact h.razA
  razB := h.razB
  razS := h.razD
  razD := h.razS
  bolshoe := h.bolshoe
  ugol := by
    intro i h1 h2
    obtain ⟨h3, h4⟩ := h.ugol i h1 h2
    refine ⟨?_, ?_⟩
    · rwa [show c + i - -b = b + c + i by ring]
    · rwa [show -a + c + i = c + i - a by ring]

/-- То же для правого конца промежутка. -/
private theorem Os.pravyj {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (hG : LemmaPromezhutok) (hP : LemmaPolovina) (h : Os k A B S D a b c t) {w : ℤ} (hw : w ∈ A)
    (hwa : a + 34 ≤ w) (hpusto : ∀ j, 1 ≤ j → j ≤ 34 → w - j ∉ A) : b - w ≤ k + 13 := by
  have := h.otr.levyj hU hG hP (v := -w) (by rw [mem_otrazh, neg_neg]; exact hw) (by omega)
    (by
      intro j hj1 hj2
      rw [mem_otrazh, show -(-w + j) = w - j by ring]
      exact hpusto j hj1 hj2)
  omega

/-- Соседние элементы вокруг пустого отрезка `[p, q]`. -/
private theorem sosedi {A : Finset ℤ} {a b p q : ℤ} (h : Kraya A a b) (hap : a ≤ p) (hpq : p ≤ q)
    (hqb : q ≤ b) (hpusto : ∀ x ∈ A, x < p ∨ q < x) : ∃ v ∈ A, ∃ w ∈ A, v < p ∧ q < w ∧
      ∀ x ∈ A, x ≤ v ∨ w ≤ x := by
  have ha := hpusto a h.levyj
  have hb := hpusto b h.pravyj
  have hL : (A.filter (· < p)).Nonempty := ⟨a, mem_filter.2 ⟨h.levyj, by omega⟩⟩
  have hR : (A.filter (q < ·)).Nonempty := ⟨b, mem_filter.2 ⟨h.pravyj, by omega⟩⟩
  have h1 := mem_filter.1 (max'_mem _ hL)
  have h2 := mem_filter.1 (min'_mem _ hR)
  refine ⟨_, h1.1, _, h2.1, h1.2, h2.2, ?_⟩
  intro x hx
  rcases hpusto x hx with h3 | h3
  · exact Or.inl (le_max' _ _ (mem_filter.2 ⟨hx, h3⟩))
  · exact Or.inr (min'_le _ _ (mem_filter.2 ⟨hx, h3⟩))

/-- Итог для одной оси: либо края почти полны, либо пустых мест мало на всей оси. -/
private theorem Os.itog {k : ℕ} {A B S D : Finset ℤ} {a b c t : ℤ} (hU : LemmaUgol)
    (hG : LemmaPromezhutok) (hZ : LemmaBezPromezhutka) (hP : LemmaPolovina)
    (h : Os k A B S D a b c t) : pustyeKraya k A a b ≤ 56 ∨ (Icc a b \ A).card ≤ 2000 := by
  by_cases hdyra : ∀ v, 0 ≤ v → v + 33 ≤ b - a → ∃ j, 0 ≤ j ∧ j ≤ 33 ∧ v + j ∈ ots A a
  · right
    obtain ⟨H, N, h1, h2, h3⟩ := h.usloviya hU
    have h4 := hZ (b - a) (ots A a) H N (fun u => a + c + u ∈ S) (fun u => c - a - u ∈ D) h1 h2 h3 hdyra
    refine le_trans ?_ h4
    apply card_le_card_of_injOn (fun x => x - a)
    · intro x hx
      have hx' := mem_sdiff.1 (mem_coe.1 hx)
      have hx'' := mem_Icc.1 hx'.1
      refine mem_coe.2 (mem_sdiff.2 ⟨mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩)
      rw [mem_ots, show a + (x - a) = x by ring]
      exact hx'.2
    · intro x _ y _ hxy
      exact sub_left_injective hxy
  · left
    push Not at hdyra
    obtain ⟨u, hu0, hu1, hu⟩ := hdyra
    have hpusto : ∀ x ∈ A, x < a + u ∨ a + u + 33 < x := by
      intro x hx
      by_contra hne
      refine hu (x - a - u) (by omega) (by omega) ?_
      rw [mem_ots, show a + (u + (x - a - u)) = x by ring]
      exact hx
    obtain ⟨v, hv, w, hw, hvp, hqw, hvw⟩ :=
      sosedi h.krA (by omega) (by omega) (by omega) hpusto
    have hv1 := (h.krA.mezhdu v hv).1
    have hw1 := (h.krA.mezhdu w hw).2
    have h1 := h.levyj hU hG hP hv (by omega) (by
      intro j hj1 hj2 hj
      have := hvw _ hj
      omega)
    have h2 := h.pravyj hU hG hP hw (by omega) (by
      intro j hj1 hj2 hj
      have := hvw _ hj
      omega)
    exact kraya_dva_kuska h.krA h.razA h1 h2 hv1 hw1 hvw

/-! ## Две оси вместе -/

/-- Обе оси дают E ≤ 5000. -/
private theorem dve_osi {k : ℕ} {A B : Finset ℤ} {a₁ a₂ b₁ b₂ : ℤ} (hk : 100000 ≤ k)
    (hA : Kraya A a₁ a₂) (hB : Kraya B b₁ b₂) (rA : 2 * k ≤ A.card) (rB : 2 * k ≤ B.card)
    (rAB : A.card + B.card ≤ 4 * k + 4) (hkv : |(a₂ - a₁) - (b₂ - b₁)| ≤ 3)
    (h1 : pustyeKraya k A a₁ a₂ ≤ 56 ∨ (Icc a₁ a₂ \ A).card ≤ 2000)
    (h2 : pustyeKraya k B b₁ b₂ ≤ 56 ∨ (Icc b₁ b₂ \ B).card ≤ 2000) :
    pustye k A B a₁ a₂ b₁ b₂ ≤ 5000 := by
  have h3 := kraya_cherez_vnutri hA (by omega) rA
  have h4 := kraya_cherez_vnutri hB (by omega) rB
  have h5 := pusto_vnutri hA
  have h6 := pusto_vnutri hB
  have h7 := abs_le.1 hkv
  unfold pustye
  clear hA hB hkv
  omega

/-- Теорема K' (коллапс). -/
theorem teorema_kollaps (h1 : Svedenie2) (h2 : LemmaKvadrat) (h3 : LemmaDyra) (h4 : LemmaUgol)
    (h5 : LemmaPromezhutok) (h6 : LemmaBezPromezhutka) (h7 : LemmaPolovina) (h8 : LemmaZakon) :
    TeoremaKollaps := by
  intro k C a₁ a₂ b₁ b₂ hk hC hA hB hE
  have L := h1 k C (by omega) hC.1 hC.2.1 hC.2.2
  refine h8 k C a₁ a₂ b₁ b₂ hk hC hA hB ?_
  generalize svobStolbtsy k C = A at *
  generalize svobStroki k C = B at *
  generalize zanSummy k C = S at *
  generalize zanRaznosti C = D at *
  have hkv := h2 k A B S D a₁ a₂ b₁ b₂ L hA hB (by omega)
  obtain ⟨hS, hD⟩ := h3 k A B S D a₁ a₂ b₁ b₂ L hA hB (by omega) hkv
  have hkv' := abs_le.1 hkv
  -- ось столбцов
  have o1 : Os k A B S D a₁ a₂ b₁ b₂ :=
    { nakryto := L.nakryto, krA := hA, krB := hB, razA := L.razA, razB := L.razB, razS := L.razS
      razD := L.razD, bolshoe := hk
      ugol := by
        intro i hi1 hi2
        refine ⟨hD _ ?_, hS _ ?_⟩
        · rw [abs_lt]; constructor <;> omega
        · rw [abs_lt]; constructor <;> omega }
  -- ось строк: A <-> B, D -> -D
  have o2 : Os k B A S (otrazh D) b₁ b₂ a₁ a₂ :=
    { nakryto := by
        intro y hy x hx
        rcases L.nakryto x hx y hy with h | h
        · left
          rwa [add_comm]
        · right
          rwa [mem_otrazh, neg_sub]
      krA := hB, krB := hA, razA := L.razB, razB := L.razA, razS := L.razS
      razD := by rw [card_otrazh]; exact L.razD
      bolshoe := hk
      ugol := by
        intro i hi1 hi2
        refine ⟨mem_otrazh.2 (hD _ ?_), hS _ ?_⟩
        · rw [abs_lt]; constructor <;> omega
        · rw [abs_lt]; constructor <;> omega }
  have hz := o1.zapas_neotr h4
  have rAB : A.card + B.card ≤ 4 * k + 4 := by
    have r1 := L.razS
    have r2 := L.razD
    unfold zapas at hz
    omega
  exact dve_osi hk hA hB L.razA L.razB rAB hkv (o1.itog h4 h5 h6 h7) (o2.itog h4 h5 h6 h7)

/-- Следствие: в середине не меньше k - 46 свободных столбцов и строк вместе. -/
theorem teorema_seredina (h1 : Svedenie2) (h : TeoremaKollaps) : TeoremaSeredina := by
  intro k C a₁ a₂ b₁ b₂ hk hC hA hB
  by_contra hne
  have L := h1 k C (by omega) hC.1 hC.2.1 hC.2.2
  refine h k C a₁ a₂ b₁ b₂ hk hC hA hB ?_
  have e1 := kraya_cherez_seredinu hA L.razA
  have e2 := kraya_cherez_seredinu hB L.razB
  unfold pustye
  omega

end Granica.Porog

#print axioms Granica.Porog.teorema_kollaps
#print axioms Granica.Porog.teorema_seredina
