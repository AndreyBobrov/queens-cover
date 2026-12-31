import Granica.Porog.Osnova13
import Granica.Porog.PoteriKraya
import Granica.Porog.PolovinaSil
import Granica.Porog.Otrazhenie9

/-!
# Почти сплошной край: четыре стороны, цена дыры, заход за углы (`dokazatelstva/pochti.md`, раздел 4)
-/

namespace Granica.Porog

open Finset

/-! ## Четыре стороны -/

/-- Прямые, не задевающие край, стоят по 2. -/
private theorem mimo4 (W : Finset ℤ) (h : ℤ → ℤ) (l r : ℤ) (h2 : ∀ s, h s ≤ 2)
    (h0 : ∀ s, s < l ∨ r < s → h s = 0) :
    2 * ((W.filter fun u => u < l ∨ r < u).card : ℤ) ≤ ∑ s ∈ W, (2 - h s) := by
  have e : 2 * ((W.filter fun u => u < l ∨ r < u).card : ℤ) = ∑ s ∈ W.filter fun u => u < l ∨ r < u, (2 - h s) := by
    rw [sum_congr rfl fun s hs => by rw [h0 s (mem_filter.1 hs).2], sum_const, nsmul_eq_mul]
    ring
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ => by linarith [h2 s]

/-- Потери строки `y` из `F` как сумма по точкам. -/
private theorem str_tochki {E F U V : Finset ℤ} {a b y : ℤ} (hy : y ∈ F) :
    ∑ P ∈ (Icc a b).image (fun x => ((x, y) : ℤ × ℤ)), poterya E F U V P = potStr E U V a b y := by
  rw [sum_image fun x _ z _ h => congrArg Prod.fst h]
  exact sum_congr rfl fun x _ => poterya_stroka hy x

/-- Потери столбца `x` из `E` как сумма по точкам. -/
private theorem stolb_tochki {E F U V : Finset ℤ} {c t x : ℤ} (hx : x ∈ E) :
    ∑ P ∈ (Icc c t).image (fun y => ((x, y) : ℤ × ℤ)), poterya E F U V P = potStolb F U V c t x := by
  rw [sum_image fun y _ z _ h => congrArg Prod.snd h]
  refine sum_congr rfl fun y _ => ?_
  have : ind E x = 1 := ite_eq_left hx
  simp only [poterya, this, one_mul]

theorem lemma_chetyre_storony : LemmaChetyreStorony := by
  intro E F U V a b c t hN hE hF hab hct
  have hb := kray_ravenstvo E F U V a b c t hE hF hab hct
  set R₁ := (Icc a b).image (fun x => ((x, c) : ℤ × ℤ)) with hR₁
  set R₂ := (Icc a b).image (fun x => ((x, t) : ℤ × ℤ)) with hR₂
  set S₁ := (Icc (c + 1) (t - 1)).image (fun y => ((a, y) : ℤ × ℤ)) with hS₁
  set S₂ := (Icc (c + 1) (t - 1)).image (fun y => ((b, y) : ℤ × ℤ)) with hS₂
  have mR : ∀ y : ℤ, ∀ P ∈ (Icc a b).image (fun x => ((x, y) : ℤ × ℤ)), (a ≤ P.1 ∧ P.1 ≤ b) ∧ P.2 = y := by
    intro y P hP
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hP
    exact ⟨mem_Icc.1 hx, rfl⟩
  have mS : ∀ x : ℤ, ∀ P ∈ (Icc (c + 1) (t - 1)).image (fun y => ((x, y) : ℤ × ℤ)),
      P.1 = x ∧ c + 1 ≤ P.2 ∧ P.2 ≤ t - 1 := by
    intro x P hP
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hP
    exact ⟨rfl, mem_Icc.1 hy⟩
  have d1 : Disjoint R₁ R₂ := disjoint_left.2 fun P h1 h2 => by
    have := mR c P h1; have := mR t P h2; omega
  have d2 : Disjoint (R₁ ∪ R₂) S₁ := disjoint_left.2 fun P h1 h2 => by
    have := mS a P h2
    rcases mem_union.1 h1 with h | h
    · have := mR c P h; omega
    · have := mR t P h; omega
  have d3 : Disjoint (R₁ ∪ R₂ ∪ S₁) S₂ := disjoint_left.2 fun P h1 h2 => by
    have := mS b P h2
    rcases mem_union.1 h1 with h | h
    · rcases mem_union.1 h with h | h
      · have := mR c P h; omega
      · have := mR t P h; omega
    · have := mS a P h; omega
  have hs : R₁ ∪ R₂ ∪ S₁ ∪ S₂ ⊆ granitsa a b c t := by
    rintro ⟨x, y⟩ hP
    rw [v_granitse]
    rcases mem_union.1 hP with h | h
    · rcases mem_union.1 h with h | h
      · rcases mem_union.1 h with h | h
        · have := mR c _ h; dsimp only at this; omega
        · have := mR t _ h; dsimp only at this; omega
      · have := mS a _ h; dsimp only at this; omega
    · have := mS b _ h; dsimp only at this; omega
  have h1 := sum_le_sum_of_subset_of_nonneg hs fun P _ _ => poterya_neotr hN P
  rw [sum_union d3, sum_union d2, sum_union d1, str_tochki hF.levyj, str_tochki hF.pravyj,
    stolb_tochki hE.levyj, stolb_tochki hE.pravyj] at h1
  have pS := fun s => (popadaniya a b c t s hab hct).1
  have pD := fun s => (popadaniya a b c t s hab hct).2
  have hU := mimo4 U (popadS a b c t) (a + c) (b + t) (fun s => by rw [pS]; split_ifs <;> norm_num)
    fun s hs => by rw [pS, ite_eq_left hs]
  have hV := mimo4 V (popadD a b c t) (c - b) (t - a) (fun s => by rw [pD]; split_ifs <;> norm_num)
    fun s hs => by rw [pD, ite_eq_left hs]
  linarith

/-! ## Цена дыры -/

/-- На столбце `x` из `E` все дыры у краёв накрыты: каждая стоит единицы. -/
private theorem dyry_stolb {E F U V : Finset ℤ} {c t m i x : ℤ} (hN : Nakryto E F U V) (hx : x ∈ E)
    (hm : 2 * m < t - c) (h1 : ∀ r, i ≤ r → r ≤ m → x + (c + r) ∈ U ∨ c + r - x ∈ V)
    (h2 : ∀ r, i ≤ r → r ≤ m → x + (t - r) ∈ U ∨ t - r - x ∈ V) :
    (dyryVverh F c i m : ℤ) + dyryVniz F t i m ≤ potStolb F U V (c + i) (t - i) x := by
  set A := ((Icc i m).filter fun r => c + r ∉ F).image fun r => c + r with hA
  set B := ((Icc i m).filter fun r => t - r ∉ F).image fun r => t - r with hB
  have cA : A.card = dyryVverh F c i m := card_image_of_injective _ fun _ _ h => by simpa using h
  have cB : B.card = dyryVniz F t i m := card_image_of_injective _ fun _ _ h => by simpa using h
  have mA : ∀ y ∈ A, (c + i ≤ y ∧ y ≤ c + m) ∧ y ∉ F ∧ (x + y ∈ U ∨ y - x ∈ V) := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hy
    obtain ⟨h3, h4⟩ := mem_filter.1 hr
    obtain ⟨h5, h6⟩ := mem_Icc.1 h3
    exact ⟨by omega, h4, h1 r h5 h6⟩
  have mB : ∀ y ∈ B, (t - m ≤ y ∧ y ≤ t - i) ∧ y ∉ F ∧ (x + y ∈ U ∨ y - x ∈ V) := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hy
    obtain ⟨h3, h4⟩ := mem_filter.1 hr
    obtain ⟨h5, h6⟩ := mem_Icc.1 h3
    exact ⟨by omega, h4, h2 r h5 h6⟩
  have hd : Disjoint A B := disjoint_left.2 fun y h3 h4 => by
    have := (mA y h3).1; have := (mB y h4).1; omega
  have hs : A ∪ B ⊆ Icc (c + i) (t - i) := by
    intro y hy
    rw [mem_Icc]
    rcases mem_union.1 hy with h | h
    · have := (mA y h).1; omega
    · have := (mB y h).1; omega
  have h0 : ∀ y, 0 ≤ ind U (x + y) + ind V (y - x) - ind F y := by
    intro y
    have h := poterya_neotr hN (x, y)
    have e : ind E x = 1 := ite_eq_left hx
    simpa only [poterya, e, one_mul] using h
  have h3 : ∀ y ∈ A ∪ B, (1 : ℤ) ≤ ind U (x + y) + ind V (y - x) - ind F y := by
    intro y hy
    obtain ⟨h4, h5⟩ : y ∉ F ∧ (x + y ∈ U ∨ y - x ∈ V) :=
      (mem_union.1 hy).elim (fun h => (mA y h).2) fun h => (mB y h).2
    unfold ind
    rw [ite_eq_right h4]
    rcases h5 with h | h <;> rw [ite_eq_left h] <;> split_ifs <;> norm_num
  have h4 := sum_le_sum h3
  rw [sum_const, nsmul_eq_mul, mul_one, card_union_of_disjoint hd, cA, cB] at h4
  have h5 := sum_le_sum_of_subset_of_nonneg hs fun y _ _ => h0 y
  unfold potStolb
  push_cast at h4
  linarith

/-- Цена дыры на отрезке строк от `c + i` до `t - i`: при `i = 1` это `LemmaCenaDyry`. -/
theorem cena_dyry_i : ∀ (E F U V : Finset ℤ) (a b c t m i : ℤ) (s₁ t₁ s₂ t₂ : ℤ → ℤ),
    Nakryto E F U V → Kraya E a b → Kraya F c t → a < b → 1 ≤ i → 0 ≤ m → 2 * m < t - c → t - c ≤ b - a →
    Kusok U (a + c) (b + t) (a + t) (b + c) s₁ t₁ → Kusok V (c - b) (t - a) (t - b) (c - a) s₂ t₂ →
    (∀ π, π = 0 ∨ π = 1 → b + c + m ≤ t₁ π ∧ c - a + m ≤ t₂ π ∧ s₁ π ≤ a + t - m ∧ s₂ π ≤ t - b - m) →
    ((dyryVverh F c i m : ℤ) + dyryVniz F t i m ≤ potStolb F U V (c + i) (t - i) a) ∧
    ((dyryVverh F c i m : ℤ) + dyryVniz F t i m ≤ potStolb F U V (c + i) (t - i) b) := by
  intro E F U V a b c t m i s₁ t₁ s₂ t₂ hN hE _ _ _ _ hm hW kU kV hz
  have inU : ∀ u, a + t - m ≤ u → u ≤ b + c + m → u ∈ U := fun u h1 h2 => by
    have h := hz (u % 2) (by omega)
    exact kU.polno u (by omega) (by omega)
  have inV : ∀ v, t - b - m ≤ v → v ≤ c - a + m → v ∈ V := fun v h1 h2 => by
    have h := hz (v % 2) (by omega)
    exact kV.polno v (by omega) (by omega)
  exact ⟨dyry_stolb hN hE.levyj hm (fun r _ _ => Or.inr (inV _ (by omega) (by omega)))
      fun r _ _ => Or.inl (inU _ (by omega) (by omega)),
    dyry_stolb hN hE.pravyj hm (fun r _ _ => Or.inl (inU _ (by omega) (by omega)))
      fun r _ _ => Or.inr (inV _ (by omega) (by omega))⟩

theorem lemma_cena_dyry : LemmaCenaDyry := fun E F U V a b c t m s₁ t₁ s₂ t₂ hN hE hF hab h0 =>
  cena_dyry_i E F U V a b c t m 1 s₁ t₁ s₂ t₂ hN hE hF hab le_rfl h0

/-! ## Заход за углы -/

/-- Лемма 5 для повёрнутого прямоугольника: прямых по одну сторону угла не больше половины и ещё немного. -/
private theorem polovina_pov {E F U V : Finset ℤ} {a b c t : ℤ} (hN : Nakryto E F U V) (hE : Kraya E a b)
    (hF : Kraya F c t) (hW : t - c ≤ b - a) :
    2 * ((V.filter (c - a ≤ ·)).card : ℤ) ≤ V.card + zapas E F U V + 1 ∧
    2 * ((U.filter (· ≤ a + t)).card : ℤ) ≤ U.card + zapas E F U V + 1 := by
  have hN' : Nakryto F E U (otr V) := fun y hy x hx => (hN x hx y hy).imp (fun h => by rwa [add_comm])
    fun h => otr_mem.2 (by rwa [neg_sub])
  obtain ⟨h1, h2⟩ := (lemma_polovina_sil F E U (otr V) c t a b hN' hF hE).1 hW
  have e : (otr V).filter (· ≤ a - c) = otr (V.filter (c - a ≤ ·)) := by
    ext v
    rw [mem_filter, otr_mem, otr_mem, mem_filter]
    exact and_congr_right fun _ => by omega
  have z : zapas F E U (otr V) = zapas E F U V := by
    unfold zapas; rw [otr_card]; ring
  rw [e, otr_card, otr_card, z] at h1
  rw [z] at h2
  exact ⟨h1, h2⟩

/-- Чисел одной чётности от `p` до `q` не больше (q - p)/2 + 1. -/
private theorem chet_verh (S : Finset ℤ) (p q π : ℤ) (hpq : p ≤ q + 1)
    (h : ∀ x ∈ S, p ≤ x ∧ x ≤ q ∧ x % 2 = π) : 2 * (S.card : ℤ) ≤ q - p + 2 := by
  have h1 : S.image (fun x => (x - p) / 2) ⊆ Icc 0 ((q - p) / 2) := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    have := h x hx
    rw [mem_Icc]
    omega
  have h2 := card_le_card h1
  rw [card_image_of_injOn, Int.card_Icc] at h2
  · omega
  · intro x hx y hy hxy
    have := h x hx
    have := h y hy
    dsimp only at hxy
    omega

/-- Число из `W` лишнее или лежит в куске своей чётности. -/
private theorem na_chasti (W Q : Finset ℤ) (s t : ℤ → ℤ) (hQ : Q ⊆ W) :
    Q.card ≤ (lishnie W s t).card + (Q.filter fun u => u % 2 = 0 ∧ s 0 ≤ u ∧ u ≤ t 0).card
      + (Q.filter fun u => u % 2 = 1 ∧ s 1 ≤ u ∧ u ≤ t 1).card := by
  refine (card_le_card fun u hu => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  simp only [mem_union, lishnie, mem_filter]
  rcases Int.emod_two_eq_zero_or_one u with h | h <;> rw [h] <;> have := hQ hu <;> by_cases h1 : u < s (u % 2) <;>
    by_cases h2 : t (u % 2) < u <;> rw [h] at h1 h2 <;> simp_all

/-- Чисел из `W` не ниже `p`: лишние и два хвоста кусков. -/
private theorem hvost_verh {W : Finset ℤ} {l r p' p : ℤ} {s t : ℤ → ℤ} (h : Kusok W l r p' p s t) :
    2 * ((W.filter (p ≤ ·)).card : ℤ) ≤ 2 * (lishnie W s t).card + (t 0 - p) + (t 1 - p) + 4 := by
  have h0 := na_chasti W (W.filter (p ≤ ·)) s t (filter_subset _ _)
  have k0 := h.kon 0 (Or.inl rfl)
  have k1 := h.kon 1 (Or.inr rfl)
  have h1 := chet_verh ((W.filter (p ≤ ·)).filter fun u => u % 2 = 0 ∧ s 0 ≤ u ∧ u ≤ t 0) p (t 0) 0 (by omega)
    fun x hx => by simp only [mem_filter] at hx; exact ⟨hx.1.2, hx.2.2.2, hx.2.1⟩
  have h2 := chet_verh ((W.filter (p ≤ ·)).filter fun u => u % 2 = 1 ∧ s 1 ≤ u ∧ u ≤ t 1) p (t 1) 1 (by omega)
    fun x hx => by simp only [mem_filter] at hx; exact ⟨hx.1.2, hx.2.2.2, hx.2.1⟩
  omega

/-- То же не выше `p`. -/
private theorem hvost_niz {W : Finset ℤ} {l r p q' : ℤ} {s t : ℤ → ℤ} (h : Kusok W l r p q' s t) :
    2 * ((W.filter (· ≤ p)).card : ℤ) ≤ 2 * (lishnie W s t).card + (p - s 0) + (p - s 1) + 4 := by
  have h0 := na_chasti W (W.filter (· ≤ p)) s t (filter_subset _ _)
  have k0 := h.nach 0 (Or.inl rfl)
  have k1 := h.nach 1 (Or.inr rfl)
  have h1 := chet_verh ((W.filter (· ≤ p)).filter fun u => u % 2 = 0 ∧ s 0 ≤ u ∧ u ≤ t 0) (s 0) p 0 (by omega)
    fun x hx => by simp only [mem_filter] at hx; exact ⟨hx.2.2.1, hx.1.2, hx.2.1⟩
  have h2 := chet_verh ((W.filter (· ≤ p)).filter fun u => u % 2 = 1 ∧ s 1 ≤ u ∧ u ≤ t 1) (s 1) p 1 (by omega)
    fun x hx => by simp only [mem_filter] at hx; exact ⟨hx.2.2.1, hx.1.2, hx.2.1⟩
  omega

/-- Строки столбца `x` накрыты частями `A` (суммы) и `B` (разности): их не меньше |F|. -/
private theorem stolb_nakryt {F A B : Finset ℤ} (x : ℤ) (h : ∀ y ∈ F, x + y ∈ A ∨ y - x ∈ B) :
    F.card ≤ A.card + B.card := by
  have hs : F ⊆ A.image (· - x) ∪ B.image (· + x) := by
    intro y hy
    rcases h y hy with h | h
    · exact mem_union_left _ (mem_image.2 ⟨_, h, by ring⟩)
    · exact mem_union_right _ (mem_image.2 ⟨_, h, by ring⟩)
  calc F.card ≤ _ := card_le_card hs
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add card_image_le card_image_le

theorem lemma_zahod : LemmaZahod := by
  intro E F U V a b c t N₁ N₂ δ s₁ t₁ s₂ t₂ hN hE hF _ _ hW kU kV hN₁ hN₂ ds₁ dt₁ ds₂ dt₂ π hπ
  -- половины у столбцов a и b (второй через отражение x ↦ -x)
  obtain ⟨p1, p2⟩ := polovina_pov hN hE hF hW
  obtain ⟨p3, p4⟩ := polovina_pov (otr_nakryto hN) (otr_kraya hE) hF (by omega)
  have z : zapas (otr E) F V U = zapas E F U V := by
    unfold zapas; rw [otr_card]; ring
  rw [z, sub_neg_eq_add, add_comm c b] at p3
  rw [z, neg_add_eq_sub] at p4
  -- каждый столбец накрыт целиком
  have ka : F.card ≤ (U.filter (· ≤ a + t)).card + (V.filter (c - a ≤ ·)).card :=
    stolb_nakryt a fun y hy => by
      have := hF.mezhdu y hy
      exact (hN a hE.levyj y hy).imp (fun h => mem_filter.2 ⟨h, by omega⟩) fun h => mem_filter.2 ⟨h, by omega⟩
  have kb : F.card ≤ (U.filter (b + c ≤ ·)).card + (V.filter (· ≤ t - b)).card :=
    stolb_nakryt b fun y hy => by
      have := hF.mezhdu y hy
      exact (hN b hE.pravyj y hy).imp (fun h => mem_filter.2 ⟨h, by omega⟩) fun h => mem_filter.2 ⟨h, by omega⟩
  have q1 := hvost_verh kU
  have q2 := hvost_niz kU
  have q3 := hvost_verh kV
  have q4 := hvost_niz kV
  rw [abs_le] at ds₁ dt₁ ds₂ dt₂
  rcases hπ with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Granica.Porog

#print axioms Granica.Porog.lemma_chetyre_storony
#print axioms Granica.Porog.lemma_cena_dyry
#print axioms Granica.Porog.cena_dyry_i
#print axioms Granica.Porog.lemma_zahod
