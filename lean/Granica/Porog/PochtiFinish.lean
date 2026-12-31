import Granica.Porog.Osnova13
import Granica.Porog.Potentsial
import Granica.Porog.Svedenie2
import Granica.Porog.Klassy16

/-!
# Почти сплошной край: финиш (`dokazatelstva/pochti.md`, раздел 5)

`pochti_finish`: два почти отрезка несовместимы с законом параллелограмма (как `splosh_587`, но лишних 180, R = 2k - 180).
`chetnost_stolbtsov`: чётных и нечётных свободных столбцов поровну с точностью до 6, строк тоже (`porog.md`, факт 3).
-/

namespace Granica.Porog

open Finset

/-! ## Финиш -/

/-- Арифметика финиша. `K` это k, `x`, `y`, `u`, `v` числа разных столбцов, строк, сумм и разностей, R = 2k - 180. -/
private theorem pochti_chisla {K R x y u v sX sY sU sV n₁ n₂ : ℚ} (hR : 994 ≤ R) (hK : 2 * K = R + 180)
    (hn : n₁ + n₂ ≤ 180)
    (v1 : R * (R + 1) * (2 * R + 1) / 24 + (x - R - 1) * R ^ 2 / 4 ≤ sX)
    (v2 : R * (R + 1) * (2 * R + 1) / 24 + (y - R - 1) * R ^ 2 / 4 ≤ sY)
    (u1 : sU ≤ 2 * ((K + 2) * ((K + 2) ^ 2 - 1) / 3) + 2 * (K + 2) * (211 / 2) ^ 2 + n₁ * R ^ 2)
    (u2 : sV ≤ 2 * ((K + 2) * ((K + 2) ^ 2 - 1) / 3) + 2 * (K + 2) * (211 / 2) ^ 2 + n₂ * R ^ 2)
    (f : 2 * sX + 2 * sY ≤ sU + sV + ((2 * K + 1 - u) + (2 * K + 1 - v)) * R ^ 2)
    (q1 : (4 * K + 2 - x - y) + (4 * K + 2 - u - v) ≤ 4) (q2 : 0 ≤ 4 * K + 2 - x - y) : False := by
  obtain rfl : K = (R + 180) / 2 := by linarith
  have hR2 : 0 ≤ R ^ 2 := by positivity
  have q3 := mul_le_mul_of_nonneg_right q1 hR2
  have q4 := mul_nonneg q2 hR2
  have q5 := mul_le_mul_of_nonneg_right hn hR2
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℚ, 0 ≤ z ∧ R = 994 + z := ⟨R - 994, by linarith, by ring⟩
  have h2 : 0 ≤ z ^ 2 := by positivity
  have h3 : 0 ≤ z ^ 3 := by positivity
  linarith

/-- **Раздел 5: финиш.** -/
theorem pochti_finish : PochtiFinish := by
  intro k C N₁ N₂ hk hC hN o1 o2
  have hL := svedenie2 k C (by omega) hC.1 hC.2.1 hC.2.2
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R + 180 = 2 * k := ⟨2 * k - 180, by omega⟩
  obtain ⟨s₀, u1⟩ := lemma_kuski _ _ _ _ (R : ℚ) o1
  obtain ⟨d₀, u2⟩ := lemma_kuski _ _ _ _ (R : ℚ) o2
  have f := lemma_ferzi C (2 * k) R s₀ d₀
  -- те же множества, что в наборе линий
  have eS : (C.image fun c => c.1 + c.2 - 2 * (2 * k : ℤ)) = zanSummy k C := by
    unfold zanSummy; congr 1; ext c; ring
  have eD : (C.image fun c => c.2 - c.1) = zanRaznosti C := rfl
  rw [eS, eD] at f
  set X := C.image fun c => c.1 - 2 * (k : ℤ) with hX
  set Y := C.image fun c => c.2 - 2 * (k : ℤ) with hY
  -- сколько разных столбцов и строк
  have hAc : 4 * k + 1 ≤ (svobStolbtsy k C).card + X.card := by
    have := le_card_sdiff X (Icc (-(2 * k : ℤ)) (2 * k))
    rw [Int.card_Icc] at this
    have e : svobStolbtsy k C = Icc (-(2 * k : ℤ)) (2 * k) \ X := rfl
    rw [e]; omega
  have hBc : 4 * k + 1 ≤ (svobStroki k C).card + Y.card := by
    have := le_card_sdiff Y (Icc (-(2 * k : ℤ)) (2 * k))
    rw [Int.card_Icc] at this
    have e : svobStroki k C = Icc (-(2 * k : ℤ)) (2 * k) \ Y := rfl
    rw [e]; omega
  have hXc : X.card ≤ 2 * k + 1 := card_image_le.trans hC.1.le
  have hYc : Y.card ≤ 2 * k + 1 := card_image_le.trans hC.1.le
  have hz := (zapas_linii hL (by omega)).1
  unfold zapas at hz
  have razS := hL.razS
  have razD := hL.razD
  have v1 := lemma_osi X ((s₀ - d₀) / 2) R (by omega)
  have v2 := lemma_osi Y ((s₀ + d₀) / 2) R (by omega)
  have hC1 : (C.card : ℚ) = 2 * k + 1 := by exact_mod_cast hC.1
  rw [hC1] at f
  -- повторов всего не больше четырёх
  have q1 : (4 * (k : ℚ) + 2 - X.card - Y.card) + (4 * k + 2 - (zanSummy k C).card - (zanRaznosti C).card) ≤ 4 := by
    have : (4 * (k : ℤ) + 2 - X.card - Y.card) + (4 * k + 2 - (zanSummy k C).card - (zanRaznosti C).card) ≤ 4 := by
      omega
    exact_mod_cast this
  have q2 : (0 : ℚ) ≤ 4 * (k : ℚ) + 2 - X.card - Y.card := by
    have : (0 : ℤ) ≤ 4 * (k : ℤ) + 2 - X.card - Y.card := by omega
    exact_mod_cast this
  have hRk : 2 * (k : ℚ) = R + 180 := by
    have : 2 * (k : ℤ) = R + 180 := by omega
    exact_mod_cast this
  have hR0 : (994 : ℚ) ≤ R := by exact_mod_cast (by omega : 994 ≤ R)
  have hN' : (N₁ : ℚ) + N₂ ≤ 180 := by exact_mod_cast hN
  push_cast at u1 u2 f
  exact pochti_chisla hR0 hRk hN' v1 v2 u1 u2 f q1 q2

/-! ## Чётность столбцов и строк -/

/-- Две чётности вместе дают всё. -/
private theorem dve_chetnosti (U : Finset ℤ) : (klass U 2 0).card + (klass U 2 1).card = U.card := by
  unfold klass
  rw [← card_filter_add_card_filter_not (s := U) fun u => u % 2 = 0]
  congr 2
  ext u
  simp only [mem_filter]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- Факт 3: чётных и нечётных свободных столбцов поровну с точностью до 6, строк тоже. -/
theorem chetnost_stolbtsov {k : ℕ} {A B S D : Finset ℤ} (hL : Linii k A B S D) (hk : 4 ≤ k) :
    |((A.filter fun x => x % 2 = 0).card : ℤ) - (A.filter fun x => x % 2 = 1).card| ≤ 6 ∧
    |((B.filter fun y => y % 2 = 0).card : ℤ) - (B.filter fun y => y % 2 = 1).card| ≤ 6 := by
  have cA := dve_chetnosti A
  have cB := dve_chetnosti B
  have cS := dve_chetnosti S
  have cD := dve_chetnosti D
  have razA := hL.razA
  have razB := hL.razB
  have razS := hL.razS
  have razD := hL.razD
  have s0 : (klass S 2 0).card ≤ k + 2 := hL.chetS 0
  have s1 : (klass S 2 1).card ≤ k + 2 := hL.chetS 1
  have d0 : (klass D 2 0).card ≤ k + 2 := hL.chetD 0
  have d1 : (klass D 2 1).card ≤ k + 2 := hL.chetD 1
  -- четыре пары классов; пустой класс оставляем как отдельный случай
  have z : ∀ r t : ℤ, (klass A 2 r).card = 0 ∨ (klass B 2 t).card = 0 ∨ 0 ≤ zapasKlassov A B S D 2 r t := by
    intro r t
    rcases Nat.eq_zero_or_pos (klass A 2 r).card with h | h
    · exact Or.inl h
    rcases Nat.eq_zero_or_pos (klass B 2 t).card with h' | h'
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr (zapas_nepustyh hL.nakryto (card_pos.1 h) (card_pos.1 h')))
  have z00 := z 0 0
  have z01 := z 0 1
  have z10 := z 1 0
  have z11 := z 1 1
  unfold zapasKlassov at z00 z01 z10 z11
  norm_num at z00 z01 z10 z11
  change |((klass A 2 0).card : ℤ) - (klass A 2 1).card| ≤ 6 ∧ |((klass B 2 0).card : ℤ) - (klass B 2 1).card| ≤ 6
  rw [abs_le, abs_le]
  simp only [← card_eq_zero] at z00 z01 z10 z11
  omega

end Granica.Porog

#print axioms Granica.Porog.pochti_finish
#print axioms Granica.Porog.chetnost_stolbtsov
