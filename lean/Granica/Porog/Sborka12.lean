import Granica.Porog.Osnova13
import Granica.Porog.Sborka11

/-!
# Почти сплошной край: сборка геометрии (`dokazatelstva/pochti.md`, разделы 1-4)

Два прохода: сначала лишних не больше 204, поэтому куски далеко заходят за углы и каждая дыра стоит двух потерь,
потом точный счёт, и лишних не больше 90 каждого вида.
-/

namespace Granica.Porog

open Finset

/-- Чисел одной чётности от `s` до `t` ровно (t - s)/2 + 1. -/
private theorem chetnyh (s t π : ℤ) (hs : s % 2 = π) (ht : t % 2 = π) (h : s ≤ t) :
    2 * (((Icc s t).filter fun u => u % 2 = π).card : ℤ) = t - s + 2 := by
  have e : ((Icc s t).filter fun u => u % 2 = π) = (Finset.range ((t - s) / 2 + 1).toNat).image fun i : ℕ => s + 2 * i := by
    ext u
    simp only [mem_filter, mem_Icc, mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨((u - s) / 2).toNat, by omega, by omega⟩
    · rintro ⟨i, h1, rfl⟩
      omega
  rw [e, card_image_of_injective _ fun i j h => by simpa using h, card_range]
  omega

/-- Размер куска: не больше, чем чисел этой чётности, и не меньше их без лишних. -/
private theorem dlina {U : Finset ℤ} {l r p q : ℤ} {s t : ℤ → ℤ} {N : ℕ} (h : Kusok U l r p q s t)
    (hN : (lishnie U s t).card ≤ N) {π : ℤ} (hπ : π = 0 ∨ π = 1) :
    t π - s π + 2 ≤ 2 * ((U.filter fun u => u % 2 = π).card : ℤ) ∧
    2 * ((U.filter fun u => u % 2 = π).card : ℤ) ≤ t π - s π + 2 + 2 * N := by
  have hc := chetnyh (s π) (t π) π (h.chS π hπ) (h.chT π hπ) (h.por π hπ)
  constructor
  · rw [← hc]
    have : ((Icc (s π) (t π)).filter fun u => u % 2 = π).card ≤ (U.filter fun u => u % 2 = π).card := by
      refine card_le_card fun u hu => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      obtain ⟨h3, h4⟩ := mem_Icc.1 h1
      exact mem_filter.2 ⟨h.polno u (by rw [h2]; exact h3) (by rw [h2]; exact h4), h2⟩
    omega
  · have : (U.filter fun u => u % 2 = π).card
        ≤ ((Icc (s π) (t π)).filter fun u => u % 2 = π).card + (lishnie U s t).card := by
      refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      by_cases h3 : s π ≤ u ∧ u ≤ t π
      · exact mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 h3, h2⟩)
      · refine mem_union_right _ (mem_filter.2 ⟨h1, ?_⟩)
        rw [h2]; omega
    omega

/-- Две чётности вместе дают всё. -/
private theorem po_chetnosti (U : Finset ℤ) :
    (U.filter fun u => u % 2 = 0).card + (U.filter fun u => u % 2 = 1).card = U.card := by
  rw [← card_filter_add_card_filter_not (s := U) fun u => u % 2 = 0]
  congr 2
  ext u
  simp only [mem_filter]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- Цена дыры на отрезке строк от `c + i` до `t - i`. -/
def CenaDyryI : Prop := ∀ (E F U V : Finset ℤ) (a b c t m i : ℤ) (s₁ t₁ s₂ t₂ : ℤ → ℤ),
  Nakryto E F U V → Kraya E a b → Kraya F c t → a < b → 1 ≤ i → 0 ≤ m → 2 * m < t - c → t - c ≤ b - a →
  Kusok U (a + c) (b + t) (a + t) (b + c) s₁ t₁ → Kusok V (c - b) (t - a) (t - b) (c - a) s₂ t₂ →
  (∀ π, π = 0 ∨ π = 1 → b + c + m ≤ t₁ π ∧ c - a + m ≤ t₂ π ∧ s₁ π ≤ a + t - m ∧ s₂ π ≤ t - b - m) →
  ((dyryVverh F c i m : ℤ) + dyryVniz F t i m ≤ potStolb F U V (c + i) (t - i) a) ∧
  ((dyryVverh F c i m : ℤ) + dyryVniz F t i m ≤ potStolb F U V (c + i) (t - i) b)

/-- Чётных и нечётных свободных линий поровну с точностью до 6. -/
def Chetnost6 : Prop := ∀ (k : ℕ) (A B S D : Finset ℤ), 4 ≤ k → Linii k A B S D →
  |((A.filter fun x => x % 2 = 0).card : ℤ) - (A.filter fun x => x % 2 = 1).card| ≤ 6 ∧
  |((B.filter fun x => x % 2 = 0).card : ℤ) - (B.filter fun x => x % 2 = 1).card| ≤ 6

/-- Верхняя строка: как `potStr_niz`. -/
theorem potStr_verh (h7 : LemmaPoteriKraya) {E F U V : Finset ℤ} (h : Nakryto E F U V) {a b c t : ℤ}
    (hA : Kraya E a b) (hB : Kraya F c t) (hab : a < b) (hct : c < t) :
    potStr E U V a b t ≤ 2 * zapas E F U V := by
  have := (h7 E F U V a b c t h hA hB hab hct).1
  have := potStr_neotr h a b hB.levyj
  omega

/-- Два столбца вместе (лемма о потерях края после перестановки осей). -/
theorem dva_stolbtsa (h7 : LemmaPoteriKraya) {E F U V : Finset ℤ} (h : Nakryto E F U V) {a b c t : ℤ}
    (hA : Kraya E a b) (hB : Kraya F c t) (hab : a < b) (hct : c < t) :
    potStolb F U V c t a + potStolb F U V c t b ≤ 2 * zapas E F U V := by
  have hN' : Nakryto F E U (V.image fun x => -x) := fun y hy x hx => by
    rcases h x hx y hy with h | h
    · exact Or.inl (by rwa [add_comm])
    · exact Or.inr (mem_image.2 ⟨_, h, by ring⟩)
  have e : ∀ x, potStr F U (V.image fun x => -x) c t x = potStolb F U V c t x := fun x => by
    refine sum_congr rfl fun y _ => ?_
    have : (x - y ∈ V.image fun x => -x) ↔ y - x ∈ V := by
      rw [mem_image]
      exact ⟨fun ⟨z, h1, h2⟩ => by rwa [show y - x = z by omega], fun h => ⟨_, h, by ring⟩⟩
    unfold otkl ind
    rw [add_comm y x]
    simp only [this]
  have q := (h7 F E U (V.image fun x => -x) c t a b hN' hB hA hct hab).1
  rw [e, e] at q
  have z : zapas F E U (V.image fun x => -x) = zapas E F U V := by
    unfold zapas; rw [card_image_of_injective _ neg_injective]; ring
  rw [z] at q
  omega

/-- Потери свободного столбца неотрицательны на любом отрезке строк. -/
theorem stolb_neotr {E F U V : Finset ℤ} (h : Nakryto E F U V) {x : ℤ} (hx : x ∈ E) (l r : ℤ) :
    0 ≤ potStolb F U V l r x := by
  refine sum_nonneg fun y _ => ?_
  have := fun hy => h x hx y hy
  unfold ind
  by_cases e1 : x + y ∈ U <;> by_cases e2 : y - x ∈ V <;> by_cases e3 : y ∈ F <;> simp_all

private theorem proizv {x y d₁ d₂ : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) :
    x * (1 + d₁) + y * (1 + d₂) ≤ (x + y) * (1 + (d₁ + d₂)) := by
  nlinarith [mul_nonneg hx h2, mul_nonneg hy h1]

/-- Второй проход в числах: `X`, `Y` потери двух крайних и двух соседних строк, `d` дыр, `o` прямых мимо. -/
private theorem vtoroj {X Y d g o o' : ℤ} (hd : 0 ≤ d) (hg : g ≤ 7) (ho : 0 ≤ o) (ho' : 0 ≤ o') (hX : 0 ≤ X)
    (h1 : X + 2 * d + 2 * o + 2 * o' ≤ 2 * g) (h2 : Y + 2 * d ≤ 2 * g + 4) :
    (X + Y + 2) * (1 + d) + o ≤ 90 := by
  have hd7 : d ≤ 7 := by omega
  interval_cases d <;> omega

set_option maxHeartbeats 400000 in
theorem pochti_geometriya (h1 : LemmaDyryNiz) (h2 : LemmaDyryVerh) (h3 : LemmaOtrezki) (h4 : LemmaSoglasovanie)
    (h5 : LemmaChetyreStorony) (h6 : CenaDyryI) (h7 : LemmaPoteriKraya) (h8 : LemmaZahod) (h9 : Chetnost6) :
    PochtiGeometriya := by
  intro k A B S D a b c₀ t₀ c t hk hL hA hB₀ hW₀ hP
  have razA := hL.razA
  have razB := hL.razB
  have razS := hL.razS
  have razD := hL.razD
  have hz4 := zapas_linii hL (by omega)
  -- строки от c до t
  obtain ⟨F, hF⟩ : ∃ F, F = B.filter fun y => c ≤ y ∧ y ≤ t := ⟨_, rfl⟩
  have mF : ∀ y, y ∈ F ↔ y ∈ B ∧ c ≤ y ∧ y ≤ t := fun y => by rw [hF, mem_filter]
  obtain ⟨p, hp, hp3⟩ : ∃ p : ℕ, F.card + p = B.card ∧ p ≤ 3 := by
    refine ⟨(B.filter fun y => ¬ (c ≤ y ∧ y ≤ t)).card, by rw [hF]; exact card_filter_add_card_filter_not _, ?_⟩
    refine (card_le_card fun y hy => ?_).trans hP.propusk
    obtain ⟨e1, e2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨e1, by omega⟩
  have hcF : c ∈ F := (mF c).2 ⟨hP.niz, le_rfl, hP.por.le⟩
  have htF : t ∈ F := (mF t).2 ⟨hP.verh, hP.por.le, le_rfl⟩
  have hB : Kraya F c t := ⟨hcF, htF, fun y hy => ((mF y).1 hy).2⟩
  have hN : Nakryto A F S D := fun x hx y hy => hL.nakryto x hx y ((mF y).1 hy).1
  have hab : a + 20 < b := by
    have := card_le_card fun x hx => mem_Icc.2 (hA.mezhdu x hx)
    rw [Int.card_Icc] at this; omega
  have hct : c + 100 < t := by
    have := card_le_card fun x hx => mem_Icc.2 (hB.mezhdu x hx)
    rw [Int.card_Icc] at this; omega
  have hW : t - c ≤ b - a := by
    have := hB₀.mezhdu c hP.niz; have := hB₀.mezhdu t hP.verh; omega
  have hc1 : c + 1 ∈ F := (mF _).2 ⟨hP.niz1, by omega, by omega⟩
  have hc2 : c + 2 ∈ F := (mF _).2 ⟨hP.niz2, by omega, by omega⟩
  have ht1 : t - 1 ∈ F := (mF _).2 ⟨hP.verh1, by omega, by omega⟩
  have ht2 : t - 2 ∈ F := (mF _).2 ⟨hP.verh2, by omega, by omega⟩
  have dn : dyryVverh F c 3 37 ≤ 5 := (card_le_card fun r hr => by
    obtain ⟨e1, e2⟩ := mem_filter.1 hr
    have := mem_Icc.1 e1
    exact mem_filter.2 ⟨e1, fun h => e2 ((mF _).2 ⟨h, by omega, by omega⟩)⟩).trans hP.dyryN
  have dv : dyryVniz F t 3 37 ≤ 5 := (card_le_card fun r hr => by
    obtain ⟨e1, e2⟩ := mem_filter.1 hr
    have := mem_Icc.1 e1
    exact mem_filter.2 ⟨e1, fun h => e2 ((mF _).2 ⟨h, by omega, by omega⟩)⟩).trans hP.dyryV
  -- запас и потери
  obtain ⟨g, hg⟩ : ∃ g, g = zapas A F S D := ⟨_, rfl⟩
  have hgp : g ≤ 4 + p ∧ 0 ≤ g := by rw [hg]; unfold zapas at hz4 ⊢; omega
  have r0 := h5 A F S D a b c t hN hA hB (by omega) (by omega)
  have r1 := (h7 A F S D a b c t hN hA hB (by omega) (by omega)).1
  have r2 := dva_stolbtsa h7 hN hA hB (by omega) (by omega)
  have b1 : potStr A S D a b (c + 1) ≤ 2 * (g + 1) := by
    have hB' : Kraya (F.erase c) (c + 1) t := ⟨mem_erase.2 ⟨by omega, hc1⟩, mem_erase.2 ⟨by omega, htF⟩, fun y hy => by
      obtain ⟨e1, e2⟩ := mem_erase.1 hy; have := hB.mezhdu y e2; omega⟩
    have := potStr_niz h7 (fun x hx y hy => hN x hx y (mem_of_mem_erase hy)) hA hB' (by omega) (by omega)
    have e := card_erase_of_mem hcF
    unfold zapas at this hg; omega
  have b2 : potStr A S D a b (t - 1) ≤ 2 * (g + 1) := by
    have hB' : Kraya (F.erase t) c (t - 1) := ⟨mem_erase.2 ⟨by omega, hcF⟩, mem_erase.2 ⟨by omega, ht1⟩, fun y hy => by
      obtain ⟨e1, e2⟩ := mem_erase.1 hy; have := hB.mezhdu y e2; omega⟩
    have := potStr_verh h7 (fun x hx y hy => hN x hx y (mem_of_mem_erase hy)) hA hB' (by omega) (by omega)
    have e := card_erase_of_mem htF
    unfold zapas at this hg; omega
  -- без крайних строк
  have hB2 : Kraya ((F.erase c).erase t) (c + 1) (t - 1) := by
    refine ⟨mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hc1⟩⟩, mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, ht1⟩⟩,
      fun x hx => ?_⟩
    obtain ⟨e1, hx⟩ := mem_erase.1 hx
    obtain ⟨e2, hx⟩ := mem_erase.1 hx
    have := hB.mezhdu x hx
    omega
  have hN2 : Nakryto A ((F.erase c).erase t) S D :=
    fun x hx y hy => hN x hx y (mem_of_mem_erase (mem_of_mem_erase hy))
  have r3 := h5 A _ S D a b (c + 1) (t - 1) hN2 hA hB2 (by omega) (by omega)
  have z2 : zapas A ((F.erase c).erase t) S D = g + 2 := by
    have e1 := card_erase_of_mem hcF
    have e2 := card_erase_of_mem (mem_erase.2 ⟨by omega, htF⟩ : t ∈ F.erase c)
    have := card_pos.2 ⟨c, hcF⟩
    rw [hg]; unfold zapas; omega
  have stolb2 : ∀ x, potStolb ((F.erase c).erase t) S D (c + 1 + 1) (t - 1 - 1) x = potStolb F S D (c + 2) (t - 2) x :=
    fun x => by
      rw [show c + 1 + 1 = c + 2 by ring, show t - 1 - 1 = t - 2 by ring]
      refine sum_congr rfl fun y hy => ?_
      have := mem_Icc.1 hy
      have e : y ∈ (F.erase c).erase t ↔ y ∈ F := by
        rw [mem_erase, mem_erase]; exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
      unfold ind; simp only [e]
  rw [z2, stolb2, stolb2] at r3
  rw [← hg] at r0 r1 r2
  have n1 := potStr_neotr hN a b hcF
  have n2 := potStr_neotr hN a b htF
  have n3 := potStr_neotr hN a b hc1
  have n4 := potStr_neotr hN a b ht1
  -- лишние
  obtain ⟨u1, v1⟩ := h1 A F S D a b c _ hN hA hcF hc1 hc2 le_rfl dn (by omega)
  obtain ⟨u2, v2⟩ := h2 A F S D a b t _ hN hA htF ht1 ht2 le_rfl dv (by omega)
  obtain ⟨d1, hd1⟩ : ∃ d : ℕ, d = dyryVverh F c 3 37 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d : ℕ, d = dyryVniz F t 3 37 := ⟨_, rfl⟩
  rw [← hd1] at u1 v1 dn
  rw [← hd2] at u2 v2 dv
  obtain ⟨Lc, hLc⟩ : ∃ x, x = potStr A S D a b c := ⟨_, rfl⟩
  obtain ⟨Lt, hLt⟩ : ∃ x, x = potStr A S D a b t := ⟨_, rfl⟩
  obtain ⟨Lc', hLc'⟩ : ∃ x, x = potStr A S D a b (c + 1) := ⟨_, rfl⟩
  obtain ⟨Lt', hLt'⟩ : ∃ x, x = potStr A S D a b (t - 1) := ⟨_, rfl⟩
  have summa : (Lc + Lc' + 1) * (1 + (d1 : ℤ)) + (Lt + Lt' + 1) * (1 + (d2 : ℤ))
      ≤ (Lc + Lt + (Lc' + Lt') + 2) * (1 + ((d1 : ℤ) + d2)) := by
    have := proizv (x := Lc + Lc' + 1) (y := Lt + Lt' + 1) (d₁ := d1) (d₂ := d2) (by omega) (by omega) (by omega) (by omega)
    rwa [show Lc + Lc' + 1 + (Lt + Lt' + 1) = Lc + Lt + (Lc' + Lt') + 2 by ring] at this
  have grubo1 : (Lc + Lc' + 1) * (1 + (d1 : ℤ)) ≤ (Lc + Lc' + 1) * 6 :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have grubo2 : (Lt + Lt' + 1) * (1 + (d2 : ℤ)) ≤ (Lt + Lt' + 1) * 6 :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [← hLc, ← hLc'] at u1 v1
  rw [← hLt, ← hLt'] at u2 v2
  rw [← hLc, ← hLt] at r0 r1
  rw [← hLc', ← hLt'] at r3
  rw [← hLc] at n1
  rw [← hLt] at n2
  rw [← hLc'] at n3 b1
  rw [← hLt'] at n4 b2
  obtain ⟨oS, hoS⟩ : ∃ x : ℕ, x = (S.filter fun u => u < a + c ∨ b + t < u).card := ⟨_, rfl⟩
  obtain ⟨oD, hoD⟩ : ∃ x : ℕ, x = (D.filter fun v => v < c - b ∨ t - a < v).card := ⟨_, rfl⟩
  rw [← hoS, ← hoD] at r0 r1
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℕ, n = (lishPravo S (a + c) (b + c)).card + (lishLevo S (a + t) (b + t)).card + oS := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n : ℕ, n = (lishPravo D (c - b) (c - a)).card + (lishLevo D (t - b) (t - a)).card + oD := ⟨_, rfl⟩
  have sN₁ : (n₁ : ℤ) ≤ (Lc + Lc' + 1) * (1 + (d1 : ℤ)) + (Lt + Lt' + 1) * (1 + (d2 : ℤ)) + oS := by omega
  have sN₂ : (n₂ : ℤ) ≤ (Lc + Lc' + 1) * (1 + (d1 : ℤ)) + (Lt + Lt' + 1) * (1 + (d2 : ℤ)) + oD := by omega
  have pr3 : 0 ≤ potStolb F S D (c + 2) (t - 2) a ∧ 0 ≤ potStolb F S D (c + 2) (t - 2) b :=
    ⟨stolb_neotr hN hA.levyj _ _, stolb_neotr hN hA.pravyj _ _⟩
  have grN₁ : n₁ ≤ 204 := by omega
  have grN₂ : n₂ ≤ 204 := by omega
  -- в каждой чётности много чисел
  have cS := po_chetnosti S
  have cD := po_chetnosti D
  have cS0 := hL.chetS 0
  have cS1 := hL.chetS 1
  have cD0 := hL.chetD 0
  have cD1 := hL.chetD 1
  have hSD : A.card + B.card ≤ S.card + D.card + 2 := by have := hz4.1; unfold zapas at this; omega
  obtain ⟨s₁, t₁, K₁, l₁⟩ := h3 S (a + c) (a + t) (b + c) (b + t) n₁ (by omega) (by omega) (by omega)
    (by rw [hn₁, hoS]) (by rintro π (rfl | rfl) <;> omega)
  obtain ⟨s₂, t₂, K₂, l₂⟩ := h3 D (c - b) (t - b) (c - a) (t - a) n₂ (by omega) (by omega) (by omega)
    (by rw [hn₂, hoD]) (by rintro π (rfl | rfl) <;> omega)
  have d10 := dlina K₁ l₁ (Or.inl rfl)
  have d11 := dlina K₁ l₁ (Or.inr rfl)
  have d20 := dlina K₂ l₂ (Or.inl rfl)
  have d21 := dlina K₂ l₂ (Or.inr rfl)
  -- середины
  have ch := h9 k A B S D (by omega) hL
  have chF : |((F.filter fun y => y % 2 = 0).card : ℤ) - (F.filter fun y => y % 2 = 1).card| ≤ 6 + p := by
    have e1 := po_chetnosti F
    have e2 := po_chetnosti B
    have e3 : (F.filter fun y => y % 2 = 0).card ≤ (B.filter fun y => y % 2 = 0).card :=
      card_le_card (filter_subset_filter _ fun y hy => ((mF y).1 hy).1)
    have e4 : (F.filter fun y => y % 2 = 1).card ≤ (B.filter fun y => y % 2 = 1).card :=
      card_le_card (filter_subset_filter _ fun y hy => ((mF y).1 hy).1)
    have := abs_le.1 ch.2
    rw [abs_le]; omega
  have m := h4 A F S D a b c t 6 (6 + p) n₁ n₂ (2 * g) (2 * g) s₁ t₁ s₂ t₂ hN hA hB (by omega) (by omega) hW ch.1 chF
    (by rw [← hLc, ← hLt]; omega) r2 K₁ K₂ (by exact_mod_cast l₁) (by exact_mod_cast l₂)
  obtain ⟨m1, m2⟩ := m
  have m1' := abs_le.1 m1
  have m2' := abs_le.1 m2
  -- куски заходят далеко
  have za := h8 A F S D a b c t n₁ n₂ 653 s₁ t₁ s₂ t₂ hN hA hB (by omega) (by omega) hW K₁ K₂ (by exact_mod_cast l₁)
    (by exact_mod_cast l₂) (abs_le.2 (by omega)) (abs_le.2 (by omega)) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  rw [← hg] at za
  have dy := fun i hi => h6 A F S D a b c t 37 i s₁ t₁ s₂ t₂ hN hA hB (by omega) hi (by norm_num) (by omega) hW K₁ K₂
    fun π hπ => by have := za π hπ; omega
  have dy1 := dy 1 le_rfl
  have dy2 := dy 2 (by norm_num)
  have vkl : ∀ i : ℤ, i ≤ 3 → d1 ≤ dyryVverh F c i 37 ∧ d2 ≤ dyryVniz F t i 37 := fun i hi => by
    rw [hd1, hd2]
    exact ⟨card_le_card (filter_subset_filter _ (Icc_subset_Icc hi le_rfl)),
      card_le_card (filter_subset_filter _ (Icc_subset_Icc hi le_rfl))⟩
  have w1 := vkl 1 (by norm_num)
  have w2 := vkl 2 (by norm_num)
  -- второй проход
  have q0 : Lc + Lt + 2 * ((d1 : ℤ) + d2) + 2 * oS + 2 * oD ≤ 2 * g := by omega
  have q1 : Lc' + Lt' + 2 * ((d1 : ℤ) + d2) ≤ 2 * g + 4 := by omega
  have f1 := vtoroj (X := Lc + Lt) (Y := Lc' + Lt') (d := (d1 : ℤ) + d2) (g := g) (o := oS) (o' := oD) (by omega) (by omega)
    (by omega) (by omega) (by omega) q0 q1
  have f2 := vtoroj (X := Lc + Lt) (Y := Lc' + Lt') (d := (d1 : ℤ) + d2) (g := g) (o := oD) (o' := oS) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) q1
  have k1 : n₁ ≤ 90 := by omega
  have k2 : n₂ ≤ 90 := by omega
  refine ⟨n₁, n₂, by omega, ⟨s₁, t₁, ?_, m1.trans (by omega), l₁⟩, ⟨s₂, t₂, ?_, m2.trans (by omega), l₂⟩⟩
  · rintro π (rfl | rfl)
    · exact ⟨K₁.chS 0 (Or.inl rfl), K₁.chT 0 (Or.inl rfl), K₁.por 0 (Or.inl rfl), by push_cast; omega⟩
    · exact ⟨K₁.chS 1 (Or.inr rfl), K₁.chT 1 (Or.inr rfl), K₁.por 1 (Or.inr rfl), by push_cast; omega⟩
  · rintro π (rfl | rfl)
    · exact ⟨K₂.chS 0 (Or.inl rfl), K₂.chT 0 (Or.inl rfl), K₂.por 0 (Or.inl rfl), by push_cast; omega⟩
    · exact ⟨K₂.chS 1 (Or.inr rfl), K₂.chT 1 (Or.inr rfl), K₂.por 1 (Or.inr rfl), by push_cast; omega⟩

/-- Теорема о почти сплошном крае из геометрии и финиша. -/
theorem pochti_587 (h1 : Svedenie2) (h2 : PochtiGeometriya) (h3 : PochtiFinish) : PochtiDo 587 := by
  intro k C a b c₀ t₀ c t hk hC hA hB hW hP
  obtain ⟨N₁, N₂, e1, e2, e3⟩ := h2 k _ _ _ _ a b c₀ t₀ c t hk (h1 k C (by omega) hC.1 hC.2.1 hC.2.2) hA hB hW hP
  exact h3 k C N₁ N₂ hk hC e1 e2 e3

end Granica.Porog

#print axioms Granica.Porog.pochti_geometriya
#print axioms Granica.Porog.pochti_587
