import Granica.Porog.UgolSploshnoj3

/-!
# Форма прямоугольника свободных линий (`dokazatelstva/kraj-bez-progressij.md`, раздел 7, теоремы 4 и 5)

Здесь годится любое накрытие доски 4k+1 с помощью 2k+1 ферзей: условие чётности не участвует, k любое.
W ширина, H высота прямоугольника между крайними свободными линиями.

* `ne_malo_u_ugla` (теорема 4): на масштабе min(W, H) у каждого угла не меньше (k-3)/2 свободных столбцов и строк;
* `malo_u_kraya` (теорема 5): если W > H, то ближе W-H к столбцу `a`, и к столбцу `b`, не больше шести свободных столбцов.
-/

namespace Granica.Porog

open Finset

/-- Размеры набора линий: строк и столбцов не меньше 2k, сумм и разностей вместе не больше 4k+2, всё на доске. -/
structure Razmery4 (k : ℤ) (E F U V : Finset ℤ) (a b c t : ℤ) : Prop where
  nak : Nakryto E F U V
  kE : Kraya E a b
  kF : Kraya F c t
  razE : 2 * k ≤ E.card
  razF : 2 * k ≤ F.card
  razUV : (U.card : ℤ) + V.card ≤ 4 * k + 2
  shir : b - a ≤ 4 * k
  vys : t - c ≤ 4 * k

/-- Суммы, не задевающие столбцов `x₁` и `x₂` на строках от `c` до `t`. -/
private def mimoU (U : Finset ℤ) (c t x₁ x₂ : ℤ) : Finset ℤ :=
  U.filter fun u => ¬ (c ≤ u - x₁ ∧ u - x₁ ≤ t) ∧ ¬ (c ≤ u - x₂ ∧ u - x₂ ≤ t)

/-- Разности, не задевающие столбцов `x₁` и `x₂` на строках от `c` до `t`. -/
private def mimoV (V : Finset ℤ) (c t x₁ x₂ : ℤ) : Finset ℤ :=
  V.filter fun v => ¬ (c ≤ v + x₁ ∧ v + x₁ ≤ t) ∧ ¬ (c ≤ v + x₂ ∧ v + x₂ ≤ t)

/-- **Мимо двух далёких столбцов идёт не больше двух прямых.** Если столбцы дальше друг от друга, чем высота, то каждая
прямая задевает не больше одного из них, а свободных клеток на них 2|F|. -/
private theorem mimo_dvuh {k : ℤ} {E F U V : Finset ℤ} {a b c t x₁ x₂ : ℤ} (h : Razmery4 k E F U V a b c t) (h1 : x₁ ∈ E)
    (h2 : x₂ ∈ E) (hd : t - c < x₂ - x₁) : ((mimoU U c t x₁ x₂).card : ℤ) + (mimoV V c t x₁ x₂).card ≤ 2 := by
  have fm := fun y (hy : y ∈ F) => h.kF.mezhdu y hy
  have s1 := card_filter_add_card_filter_not (s := F) fun y => x₁ + y ∈ U
  have s2 := card_filter_add_card_filter_not (s := F) fun y => x₂ + y ∈ U
  have u1 : ((F.filter fun y => x₁ + y ∈ U).card + (F.filter fun y => x₂ + y ∈ U).card) + (mimoU U c t x₁ x₂).card ≤ U.card := by
    rw [← card_image_of_injective (F.filter fun y => x₁ + y ∈ U) (add_right_injective x₁),
      ← card_image_of_injective (F.filter fun y => x₂ + y ∈ U) (add_right_injective x₂),
      ← card_union_of_disjoint (disjoint_left.2 fun u p q => ?_), ← card_union_of_disjoint (disjoint_left.2 fun u p q => ?_)]
    · refine card_le_card fun u hu => ?_
      rcases mem_union.1 hu with p | p
      · rcases mem_union.1 p with p | p <;> obtain ⟨y, hy, rfl⟩ := mem_image.1 p <;> exact (mem_filter.1 hy).2
      · exact (mem_filter.1 p).1
    · have q := (mem_filter.1 q).2
      rcases mem_union.1 p with p | p <;> obtain ⟨y, hy, rfl⟩ := mem_image.1 p <;> have := fm y (mem_filter.1 hy).1 <;> omega
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 p
      obtain ⟨z, hz, e⟩ := mem_image.1 q
      have := fm y (mem_filter.1 hy).1
      have := fm z (mem_filter.1 hz).1
      omega
  have v1 : ((F.filter fun y => ¬ x₁ + y ∈ U).card + (F.filter fun y => ¬ x₂ + y ∈ U).card) + (mimoV V c t x₁ x₂).card ≤ V.card := by
    rw [← card_image_of_injective (F.filter fun y => ¬ x₁ + y ∈ U) (sub_left_injective (b := x₁)),
      ← card_image_of_injective (F.filter fun y => ¬ x₂ + y ∈ U) (sub_left_injective (b := x₂)),
      ← card_union_of_disjoint (disjoint_left.2 fun u p q => ?_), ← card_union_of_disjoint (disjoint_left.2 fun u p q => ?_)]
    · refine card_le_card fun u hu => ?_
      rcases mem_union.1 hu with p | p
      · rcases mem_union.1 p with p | p <;> obtain ⟨y, hy, rfl⟩ := mem_image.1 p <;> obtain ⟨y1, y2⟩ := mem_filter.1 hy
        · exact (h.nak x₁ h1 y y1).resolve_left y2
        · exact (h.nak x₂ h2 y y1).resolve_left y2
      · exact (mem_filter.1 p).1
    · have q := (mem_filter.1 q).2
      rcases mem_union.1 p with p | p <;> obtain ⟨y, hy, rfl⟩ := mem_image.1 p <;> have := fm y (mem_filter.1 hy).1 <;> omega
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 p
      obtain ⟨z, hz, e⟩ := mem_image.1 q
      have := fm y (mem_filter.1 hy).1
      have := fm z (mem_filter.1 hz).1
      omega
  have := h.razF
  have := h.razUV
  omega

/-! ## Отражения -/

private lemma Razmery4.otr_x {k : ℤ} {E F U V : Finset ℤ} {a b c t : ℤ} (h : Razmery4 k E F U V a b c t) :
    Razmery4 k (otr E) F V U (-b) (-a) c t :=
  ⟨otr_nakryto h.nak, otr_kraya h.kE, h.kF, by rw [otr_card]; exact h.razE, h.razF, by rw [add_comm]; exact h.razUV,
    by have := h.shir; omega, h.vys⟩

private lemma Razmery4.obmen {k : ℤ} {E F U V : Finset ℤ} {a b c t : ℤ} (h : Razmery4 k E F U V a b c t) :
    Razmery4 k F E U (otr V) c t a b :=
  ⟨nakryto_obmen h.nak, h.kF, h.kE, h.razF, h.razE, by rw [otr_card]; exact h.razUV, h.vys, h.shir⟩

private lemma otr_filter_card (A : Finset ℤ) (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ x, P (-x) ↔ Q x) :
    ((otr A).filter P).card = (A.filter Q).card := by
  rw [← otr_card (A.filter Q)]
  congr 1; ext x
  simp only [mem_filter, otr_mem]
  exact and_congr_right fun _ => by rw [← h, neg_neg]

/-! ## Теорема 5 -/

private theorem malo_sleva {k : ℤ} {E F U V : Finset ℤ} {a b c t : ℤ} (h : Razmery4 k E F U V a b c t)
    (hW : t - c < b - a) : (E.filter fun x => x < a + ((b - a) - (t - c))).card ≤ 6 := by
  obtain ⟨x₁, hx, hmax⟩ := exists_max_image (E.filter fun x => x < a + ((b - a) - (t - c))) id
    ⟨a, mem_filter.2 ⟨h.kE.levyj, by omega⟩⟩
  obtain ⟨x1, x2⟩ := mem_filter.1 hx
  have m1 := mimo_dvuh h x1 h.kE.pravyj (by omega)
  have m2 := mimo_dvuh h h.kE.levyj h.kE.pravyj (by omega)
  have hs : (E.filter fun x => x < a + ((b - a) - (t - c))) ⊆ insert a (insert x₁
      (((mimoU U c t x₁ b).image fun u => u - c) ∪ (mimoV V c t a b).image fun v => c - v)) := fun x hx' => by
    obtain ⟨y1, y2⟩ := mem_filter.1 hx'
    have y3 := h.kE.mezhdu x y1
    have y4 : x ≤ x₁ := hmax x hx'
    rcases eq_or_ne x a with r | r
    · exact mem_insert.2 (Or.inl r)
    rcases eq_or_ne x x₁ with r1 | r1
    · exact mem_insert_of_mem (mem_insert.2 (Or.inl r1))
    refine mem_insert_of_mem (mem_insert_of_mem (mem_union.2 ?_))
    rcases h.nak x y1 c h.kF.levyj with u | v
    · exact Or.inl (mem_image.2 ⟨x + c, mem_filter.2 ⟨u, by omega, by omega⟩, by ring⟩)
    · exact Or.inr (mem_image.2 ⟨c - x, mem_filter.2 ⟨v, by omega, by omega⟩, by ring⟩)
  have c1 := (card_le_card hs).trans (card_insert_le _ _)
  have c2 := card_insert_le x₁ (((mimoU U c t x₁ b).image fun u => u - c) ∪ (mimoV V c t a b).image fun v => c - v)
  have c3 := card_union_le ((mimoU U c t x₁ b).image fun u => u - c) ((mimoV V c t a b).image fun v => c - v)
  have c4 : ((mimoU U c t x₁ b).image fun u => u - c).card ≤ _ := card_image_le
  have c5 : ((mimoV V c t a b).image fun v => c - v).card ≤ _ := card_image_le
  omega

/-- **Теорема 5.** Если W > H, то ближе W-H к столбцу `a` не больше шести свободных столбцов, к столбцу `b` тоже. -/
theorem malo_u_kraya {k : ℤ} {E F U V : Finset ℤ} {a b c t : ℤ} (h : Razmery4 k E F U V a b c t) (hW : t - c < b - a) :
    (E.filter fun x => x - a < (b - a) - (t - c)).card ≤ 6 ∧ (E.filter fun x => b - x < (b - a) - (t - c)).card ≤ 6 := by
  constructor
  · refine le_trans (card_le_card fun x hx => ?_) (malo_sleva h hW)
    have := mem_filter.1 hx; exact mem_filter.2 ⟨this.1, by omega⟩
  · have := malo_sleva h.otr_x (by omega)
    rwa [otr_filter_card E _ (fun x => b - x < (b - a) - (t - c)) fun x => by constructor <;> intro _ <;> omega] at this

/-! ## Теорема 4 -/

private theorem dostatochno_sleva {k : ℤ} {E F U V : Finset ℤ} {a b c t : ℤ} (h : Razmery4 k E F U V a b c t)
    (hk : 2 ≤ k) (hW : t - c < b - a) : k - 3 ≤ 2 * (E.filter fun x => x - a ≤ t - c).card := by
  have m := mimo_dvuh h h.kE.levyj h.kE.pravyj (by omega)
  have rF := h.razF
  have rE := h.razE
  have shir := h.shir
  have hH : F.card ≤ (Icc c t).card := card_le_card fun y hy => mem_Icc.2 (h.kF.mezhdu y hy)
  rw [Int.card_Icc] at hH
  -- далёкий от a свободный столбец стоит у самого края b
  have dal : ∀ x ∈ E, t - c < x - a → b - x ≤ t - c + 2 - k := fun x hx hxa => by
    by_contra hc
    have hx' := h.kE.mezhdu x hx
    -- свободные строки, клетки которых накрыты прямыми мимо a и b
    have r : ((F.filter fun y => (x - a) - ((b - a) - (t - c)) < y - c ∧ y - c < b - x).card : ℤ) ≤ 2 := by
      have hs : (F.filter fun y => (x - a) - ((b - a) - (t - c)) < y - c ∧ y - c < b - x) ⊆
          ((mimoU U c t a b).image fun u => u - x) ∪ (mimoV V c t a b).image fun v => v + x := fun y hy => by
        obtain ⟨y1, y2, y3⟩ := mem_filter.1 hy
        have y4 := h.kF.mezhdu y y1
        rcases h.nak x hx y y1 with u | v
        · exact mem_union_left _ (mem_image.2 ⟨x + y, mem_filter.2 ⟨u, by omega, by omega⟩, by ring⟩)
        · exact mem_union_right _ (mem_image.2 ⟨y - x, mem_filter.2 ⟨v, by omega, by omega⟩, by ring⟩)
      have c1 := (card_le_card hs).trans (card_union_le _ _)
      have c2 : ((mimoU U c t a b).image fun u => u - x).card ≤ _ := card_image_le
      have c3 : ((mimoV V c t a b).image fun v => v + x).card ≤ _ := card_image_le
      omega
    have s := card_filter_add_card_filter_not (s := F) fun y => (x - a) - ((b - a) - (t - c)) < y - c ∧ y - c < b - x
    -- остальных строк мало: они вне этого промежутка
    have q : (F.filter fun y => ¬ ((x - a) - ((b - a) - (t - c)) < y - c ∧ y - c < b - x)) ⊆
        Icc c (c + (x - a) - ((b - a) - (t - c))) ∪ Icc (c + (b - x)) t := fun y hy => by
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      have y4 := h.kF.mezhdu y y1
      rw [mem_union, mem_Icc, mem_Icc]; omega
    have c1 := (card_le_card q).trans (card_union_le _ _)
    rw [Int.card_Icc, Int.card_Icc] at c1
    omega
  have s := card_filter_add_card_filter_not (s := E) fun x => x - a ≤ t - c
  have q1 : (E.filter fun x => ¬ x - a ≤ t - c) ⊆ Icc (b - (t - c + 2 - k)) b := fun x hx => by
    obtain ⟨x1, x2⟩ := mem_filter.1 hx
    have := dal x x1 (by omega)
    have := h.kE.mezhdu x x1
    exact mem_Icc.2 (by omega)
  have q2 : (E.filter fun x => ¬ x - a ≤ t - c) ⊆ Icc (a + (t - c) + 1) b := fun x hx => by
    obtain ⟨x1, x2⟩ := mem_filter.1 hx
    have := h.kE.mezhdu x x1
    exact mem_Icc.2 (by omega)
  have c1 := card_le_card q1
  have c2 := card_le_card q2
  rw [Int.card_Icc] at c1 c2
  omega

/-- **Теорема 4: редких углов нет.** На масштабе m = min(W, H) у каждого из четырёх углов не меньше (k-3)/2 свободных
столбцов и не меньше (k-3)/2 свободных строк. -/
theorem ne_malo_u_ugla {k : ℤ} {E F U V : Finset ℤ} {a b c t : ℤ} (h : Razmery4 k E F U V a b c t) (hk : 2 ≤ k) :
    k - 3 ≤ 2 * (E.filter fun x => x - a ≤ min (b - a) (t - c)).card ∧
    k - 3 ≤ 2 * (E.filter fun x => b - x ≤ min (b - a) (t - c)).card ∧
    k - 3 ≤ 2 * (F.filter fun y => y - c ≤ min (b - a) (t - c)).card ∧
    k - 3 ≤ 2 * (F.filter fun y => t - y ≤ min (b - a) (t - c)).card := by
  have para : ∀ {E F U V : Finset ℤ} {a b c t : ℤ}, Razmery4 k E F U V a b c t →
      k - 3 ≤ 2 * (E.filter fun x => x - a ≤ min (b - a) (t - c)).card ∧
      k - 3 ≤ 2 * (E.filter fun x => b - x ≤ min (b - a) (t - c)).card := fun {E F U V a b c t} h => by
    have rE := h.razE
    rcases lt_or_ge (t - c) (b - a) with hW | hW
    · rw [min_eq_right hW.le]
      refine ⟨dostatochno_sleva h hk hW, ?_⟩
      have := dostatochno_sleva h.otr_x hk (by omega)
      rwa [otr_filter_card E _ (fun x => b - x ≤ t - c) fun x => by constructor <;> intro _ <;> omega] at this
    · rw [min_eq_left hW]
      rw [filter_true_of_mem fun x hx => by have := h.kE.mezhdu x hx; omega,
        filter_true_of_mem fun x hx => by have := h.kE.mezhdu x hx; omega]
      omega
  have h1 := para h
  have h2 := para h.obmen
  rw [min_comm] at h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! ## Доска -/

/-- Набор линий любого накрытия 2k+1 ферзями. -/
theorem razmery_doski {k : ℕ} {C : Finset (ℤ × ℤ)} (hC : C.card = 2 * k + 1) (hN : Nakryvaet (4 * k + 1) C) {a b c t : ℤ}
    (hA : Kraya (svobStolbtsy k C) a b) (hB : Kraya (svobStroki k C) c t) :
    Razmery4 k (svobStolbtsy k C) (svobStroki k C) (zanSummy k C) (zanRaznosti C) a b c t where
  nak := svob_nakryto k C hN
  kE := hA
  kF := hB
  razE := by exact_mod_cast svob_razmer k C _ hC
  razF := by exact_mod_cast svob_razmer k C _ hC
  razUV := by
    have h1 : (zanSummy k C).card ≤ C.card := card_image_le
    have h2 : (zanRaznosti C).card ≤ C.card := card_image_le
    omega
  shir := by
    have h1 := mem_Icc.1 (mem_sdiff.1 hA.levyj).1
    have h2 := mem_Icc.1 (mem_sdiff.1 hA.pravyj).1
    omega
  vys := by
    have h1 := mem_Icc.1 (mem_sdiff.1 hB.levyj).1
    have h2 := mem_Icc.1 (mem_sdiff.1 hB.pravyj).1
    omega

/-- **Теорема 4 для доски.** 2k+1 ферзей накрывают доску 4k+1, k ≥ 2, `a`, `b` крайние свободные столбцы, `c`, `t` крайние
свободные строки, m = min(b-a, t-c). Тогда не дальше m от каждой из четырёх крайних линий не меньше (k-3)/2 свободных
линий того же направления.
English: if 2k+1 queens dominate the (4k+1)-board, then within distance min(W, H) of each of the four outermost empty lines
there are at least (k-3)/2 empty lines of the same direction. -/
theorem net_redkih_uglov (k : ℕ) (C : Finset (ℤ × ℤ)) (hk : 2 ≤ k) (hC : C.card = 2 * k + 1) (hN : Nakryvaet (4 * k + 1) C)
    (a b c t : ℤ) (hA : Kraya (svobStolbtsy k C) a b) (hB : Kraya (svobStroki k C) c t) :
    (k : ℤ) - 3 ≤ 2 * ((svobStolbtsy k C).filter fun x => x - a ≤ min (b - a) (t - c)).card ∧
    (k : ℤ) - 3 ≤ 2 * ((svobStolbtsy k C).filter fun x => b - x ≤ min (b - a) (t - c)).card ∧
    (k : ℤ) - 3 ≤ 2 * ((svobStroki k C).filter fun y => y - c ≤ min (b - a) (t - c)).card ∧
    (k : ℤ) - 3 ≤ 2 * ((svobStroki k C).filter fun y => t - y ≤ min (b - a) (t - c)).card :=
  ne_malo_u_ugla (razmery_doski hC hN hA hB) (by exact_mod_cast hk)

/-- **Теорема 5 для доски.** Если прямоугольник свободных линий шире, чем выше, на s = (b-a)-(t-c) > 0, то ближе s к каждому
из двух крайних столбцов не больше шести свободных столбцов. Если он выше, чем шире, то же верно для строк. -/
theorem dlinnaya_storona (k : ℕ) (C : Finset (ℤ × ℤ)) (hC : C.card = 2 * k + 1) (hN : Nakryvaet (4 * k + 1) C)
    (a b c t : ℤ) (hA : Kraya (svobStolbtsy k C) a b) (hB : Kraya (svobStroki k C) c t) :
    (t - c < b - a → ((svobStolbtsy k C).filter fun x => x - a < (b - a) - (t - c)).card ≤ 6 ∧
      ((svobStolbtsy k C).filter fun x => b - x < (b - a) - (t - c)).card ≤ 6) ∧
    (b - a < t - c → ((svobStroki k C).filter fun y => y - c < (t - c) - (b - a)).card ≤ 6 ∧
      ((svobStroki k C).filter fun y => t - y < (t - c) - (b - a)).card ≤ 6) :=
  ⟨fun h => malo_u_kraya (razmery_doski hC hN hA hB) h, fun h => malo_u_kraya (razmery_doski hC hN hA hB).obmen h⟩

end Granica.Porog

#print axioms Granica.Porog.net_redkih_uglov
#print axioms Granica.Porog.dlinnaya_storona
