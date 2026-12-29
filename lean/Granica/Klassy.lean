import Granica.Naboru

/-!
# Лемма о пропусках для одного класса диагоналей (виды 11 и 10)

Класс `A`: номера диагоналей одной чётности π по модулю 2 (в виде 10 ещё и с одним остатком
по модулю 4), одинаковый для разностей D и сумм S. Клетка (D, S) стоит на доске, если
|D| + |S| <= 2N. Если она на свободных строке и столбце, то занята D или S; исключения `Ex`
это клетки на лишнем столбце или лишней строке.

`P D`: разность D занята, `R S`: сумма S занята.
-/

namespace Granica

open Finset

/-- Что известно про один класс. Заняты все разности из `K mD`, кроме `XD`, и все суммы из `K mS`,
кроме `XS`. Обычный тип: пропусков нет. Особый тип: ближайшие пропуски `D0`, `S0` встречаются
в клетке доски, и она исключение; все пропуски лежат в полосе ширины 2h у края. -/
structure Klass (K : ℕ → Finset ℤ) (N T : ℕ) (P R : ℤ → Prop) (Ex : ℤ → ℤ → Prop)
    (mD mS : ℕ) (XD XS : Finset ℤ) : Prop where
  zanD : ∀ D ∈ K mD, D ∉ XD → P D
  zanS : ∀ S ∈ K mS, S ∉ XS → R S
  subD : XD ⊆ K mD
  subS : XS ⊆ K mS
  netD : ∀ D ∈ XD, ¬P D
  netS : ∀ S ∈ XS, ¬R S
  tip : (XD = ∅ ∧ XS = ∅ ∧ mD + mS = T) ∨
    ∃ D0 ∈ XD, ∃ S0 ∈ XS, ∃ h : ℕ, |D0| + |S0| + 2 * h = 2 * (N : ℤ) ∧ mD + mS = T + h + 1 ∧
      2 * (mD : ℤ) + |S0| = 2 * N + 2 - |S0| % 2 ∧ 2 * (mS : ℤ) + |D0| = 2 * N + 2 - |D0| % 2 ∧
      (∀ D ∈ XD, Ex D S0 ∧ |D0| ≤ |D| ∧ |D| ≤ |D0| + 2 * h) ∧
      (∀ S ∈ XS, Ex D0 S ∧ |S0| ≤ |S| ∧ |S| ≤ |S0| + 2 * h)

theorem klass (A : ℤ → Prop) (K : ℕ → Finset ℤ) (π N T : ℕ) (hπ : π ≤ 1) (hT : T + π = N + 1)
    (hK : ∀ m z, z ∈ K m ↔ A z ∧ |z| < 2 * (m : ℤ)) (hA : ∀ z, A z → |z| % 2 = (π : ℤ))
    (P R : ℤ → Prop) (Ex : ℤ → ℤ → Prop)
    (hPR : ∀ D S, A D → A S → |D| + |S| ≤ 2 * (N : ℤ) → P D ∨ R S ∨ Ex D S) :
    ∃ mD mS XD XS, Klass K N T P R Ex mD mS XD XS := by
  classical
  have hex : ∃ d : ℕ, d = 2 * N + 1 ∨ ∃ D, A D ∧ |D| = (d : ℤ) ∧ ¬P D := ⟨2 * N + 1, Or.inl rfl⟩
  obtain ⟨d, hd, hdle, hdmin⟩ : ∃ d : ℕ, (d = 2 * N + 1 ∨ ∃ D, A D ∧ |D| = (d : ℤ) ∧ ¬P D) ∧
      d ≤ 2 * N + 1 ∧ ∀ D, A D → |D| < d → P D := by
    refine ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex (Or.inl rfl), fun D hD hlt => ?_⟩
    by_contra hP
    have h1 : D.natAbs < Nat.find hex := by rw [Int.abs_eq_natAbs] at hlt; omega
    exact Nat.find_min hex h1 (Or.inr ⟨D, hD, Int.abs_eq_natAbs D, hP⟩)
  by_cases hS : ∃ s : ℕ, ∃ S, A S ∧ |S| = (s : ℤ) ∧ s + d ≤ 2 * N ∧ ¬R S
  · -- особый тип
    obtain ⟨s, ⟨S0, aS0, eS0, hsd, nS0⟩, hsmin⟩ : ∃ s : ℕ,
        (∃ S, A S ∧ |S| = (s : ℤ) ∧ s + d ≤ 2 * N ∧ ¬R S) ∧ ∀ S, A S → |S| < s → R S := by
      refine ⟨Nat.find hS, Nat.find_spec hS, fun S hS1 hlt => ?_⟩
      by_contra hR
      have h1 : S.natAbs < Nat.find hS := by rw [Int.abs_eq_natAbs] at hlt; omega
      obtain ⟨_, _, _, h4, _⟩ := Nat.find_spec hS
      exact Nat.find_min hS h1 ⟨S, hS1, Int.abs_eq_natAbs S, by omega, hR⟩
    obtain ⟨D0, aD0, eD0, nD0⟩ := hd.resolve_left (by omega)
    have pD0 := hA D0 aD0
    have pS0 := hA S0 aS0
    -- mD, mS: сколько помещается напротив ближайшего пропуска
    obtain ⟨mD, hmD⟩ : ∃ mD : ℕ, 2 * mD + s + π = 2 * N + 2 := ⟨(2 * N + 2 - π - s) / 2, by omega⟩
    obtain ⟨mS, hmS⟩ : ∃ mS : ℕ, 2 * mS + d + π = 2 * N + 2 := ⟨(2 * N + 2 - π - d) / 2, by omega⟩
    refine ⟨mD, mS, (K mD).filter (fun D => ¬P D), (K mS).filter (fun S => ¬R S), ?_⟩
    refine ⟨?_, ?_, filter_subset _ _, filter_subset _ _, fun D hD => (mem_filter.mp hD).2,
      fun S hS => (mem_filter.mp hS).2, Or.inr ⟨D0, ?_, S0, ?_, (2 * N - d - s) / 2, ?_⟩⟩
    · intro D hD hn
      by_contra h; exact hn (mem_filter.mpr ⟨hD, h⟩)
    · intro S hS hn
      by_contra h; exact hn (mem_filter.mpr ⟨hS, h⟩)
    · exact mem_filter.mpr ⟨(hK _ _).mpr ⟨aD0, by omega⟩, nD0⟩
    · exact mem_filter.mpr ⟨(hK _ _).mpr ⟨aS0, by omega⟩, nS0⟩
    · refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
      · intro D hD
        obtain ⟨h1, h2⟩ := mem_filter.mp hD
        obtain ⟨h3, h4⟩ := (hK _ _).mp h1
        have h5 := hA D h3
        refine ⟨((hPR D S0 h3 aS0 (by omega)).resolve_left h2).resolve_left nS0, ?_, by omega⟩
        by_contra h; exact h2 (hdmin D h3 (by omega))
      · intro S hS
        obtain ⟨h1, h2⟩ := mem_filter.mp hS
        obtain ⟨h3, h4⟩ := (hK _ _).mp h1
        have h5 := hA S h3
        refine ⟨((hPR D0 S aD0 h3 (by omega)).resolve_left nD0).resolve_left h2, ?_, by omega⟩
        by_contra h; exact h2 (hsmin S h3 (by omega))
  · -- обычный тип
    have hdp : d % 2 = π ∨ d = 2 * N + 1 := by
      rcases hd with h | ⟨D, hD, h1, _⟩
      · exact Or.inr h
      · left; have := hA D hD; omega
    refine ⟨(d + 1 - π) / 2, T - (d + 1 - π) / 2, ∅, ∅, ?_, ?_, empty_subset _, empty_subset _,
      by simp, by simp, Or.inl ⟨rfl, rfl, by omega⟩⟩
    · intro D hD _
      obtain ⟨h1, h2⟩ := (hK _ _).mp hD
      have h3 := hA D h1
      exact hdmin D h1 (by omega)
    · intro S hS1 _
      obtain ⟨h1, h2⟩ := (hK _ _).mp hS1
      have h3 := hA S h1
      by_contra hR
      exact hS ⟨S.natAbs, S, h1, Int.abs_eq_natAbs S, by rw [Int.abs_eq_natAbs] at h2 h3; omega, hR⟩

/-! ## Счёт обязательных линий -/

theorem summa_bez (F X : Finset ℤ) (h : X ⊆ F) (g : ℤ → ℤ) :
    ∑ z ∈ F \ X, g z = ∑ z ∈ F, g z - ∑ z ∈ X, g z := by
  have := sum_sdiff (f := g) h; omega

end Granica
