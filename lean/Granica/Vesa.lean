import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat

/-!
# Лемма о весах (granica.md, раздел 2)

Веса линий заданы кусками парабол с точными дробями из `src/granica_dok.py`.
Доказано: у любой клетки сумма четырёх весов не больше 1, если обе её диагонали
из длинного класса или обе из короткого.
-/

namespace Granica

/-! ## Куски -/

def p0 (u : ℚ) : ℚ := 21419/10000 * u^2
def pH (u : ℚ) : ℚ := 1/4 - 12249/10000 * (u - 5484/10000)^2
def ps (u : ℚ) : ℚ := 1376/10000 + 21419/10000 * (u - 923/1000)^2
def qi (t : ℚ) : ℚ := 898/10000 + 12249/20000 * t^2
def qm (t : ℚ) : ℚ := 4312/10000 - 21419/20000 * (t - 923/1000)^2
def qo (t : ℚ) : ℚ := 4102/10000 + 12249/20000 * (t - 10968/10000)^2
def g1 (t : ℚ) : ℚ := 1/2 - 21419/20000 * t^2
def g2 (t : ℚ) : ℚ := 12249/20000 * (t - 10968/10000)^2

/-- Вес строки или столбца на расстоянии u от центра (в долях половины доски). -/
def vesOsi (u : ℚ) : ℚ := if u < 1/5 then p0 u else min (p0 u) (min (pH u) (ps u))

/-- Вес диагонали длинного класса. -/
def vesDl (t : ℚ) : ℚ :=
  if t < 3/5 then qi t else if t < 1 then min (qi t) (min (qm t) (qo t)) else qo t

/-- Вес диагонали короткого класса. -/
def vesKor (t : ℚ) : ℚ :=
  if t < 1 then max 0 (g1 t) else if t < 10968/10000 then 0 else g2 t

/-! ## Три тождества -/

theorem tozhdestvo1 (u v : ℚ) : pH u + pH v + qi (v - u) + qo (v + u) = 1 := by
  unfold pH qi qo; ring

theorem tozhdestvo2 (u v : ℚ) : p0 u + ps v + qm (v - u) + qm (v + u) = 1 := by
  unfold p0 ps qm; ring

theorem tozhdestvo3 (u v : ℚ) : p0 u + p0 v + g1 (v - u) + g1 (v + u) = 1 := by
  unfold p0 g1; ring

/-! ## Оценки кусков -/

theorem os_le_p0 (u : ℚ) : vesOsi u ≤ p0 u := by
  unfold vesOsi; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem os_le_pH {u : ℚ} (h : 132/1000 ≤ u) : vesOsi u ≤ pH u := by
  unfold vesOsi; split_ifs with h1
  · unfold p0 pH; nlinarith
  · exact (min_le_right _ _).trans (min_le_left _ _)

theorem os_le_ps {u : ℚ} (h : 1/5 ≤ u) : vesOsi u ≤ ps u := by
  unfold vesOsi; rw [ite_eq_right (not_lt.mpr h)]
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem os_le_chetvert {u : ℚ} (h : 0 ≤ u) : vesOsi u ≤ 1/4 := by
  rcases lt_or_ge u (132/1000) with h1 | h1
  · have := os_le_p0 u; unfold p0 at this; nlinarith
  · have := os_le_pH h1; unfold pH at this
    nlinarith [sq_nonneg (u - 5484/10000)]

theorem dl_le_qi {t : ℚ} (_h : 0 ≤ t) : vesDl t ≤ qi t := by
  unfold vesDl; split_ifs with h1 h2
  · exact le_rfl
  · exact min_le_left _ _
  · unfold qo qi; nlinarith

theorem dl_le_qo (t : ℚ) : vesDl t ≤ qo t := by
  unfold vesDl; split_ifs with h1 h2
  · unfold qo qi; nlinarith
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · exact le_rfl

theorem dl_le_qm {t : ℚ} (h1 : 5123/10000 ≤ t) (h2 : t ≤ 106/100) : vesDl t ≤ qm t := by
  unfold vesDl; split_ifs with h3 h4
  · unfold qi qm; nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3.le)]
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · unfold qo qm; nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp h4)) (sub_nonneg.mpr h2)]

theorem kor_le_polovina {t : ℚ} (h : t ≤ 1) : vesKor t ≤ 1/2 := by
  unfold vesKor; split_ifs with h1 h2
  · exact max_le (by norm_num) (by unfold g1; nlinarith [sq_nonneg t])
  · norm_num
  · exfalso; linarith

/-! ## Лемма: длинные диагонали -/

theorem lemma_dl {u v : ℚ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    vesOsi u + vesOsi v + vesDl (v - u) + vesDl (v + u) ≤ 1 := by
  have a1 := dl_le_qi (sub_nonneg.mpr huv)
  have a2 := dl_le_qo (v + u)
  rcases le_or_gt (132/1000) u with h | h
  · have := tozhdestvo1 u v
    linarith [os_le_pH h, os_le_pH (h.trans huv)]
  have b1 := os_le_p0 u
  have a3 := dl_le_qi (add_nonneg (hu.trans huv) hu)
  have hu2 : u^2 ≤ (132/1000)^2 := by nlinarith
  rcases lt_or_ge v (132/1000) with h1 | h1
  · have b2 := os_le_p0 v
    have hv2 : v^2 ≤ (132/1000)^2 := by nlinarith
    unfold p0 at b1 b2; unfold qi at a1 a3
    nlinarith
  have b2 := os_le_pH h1
  rcases lt_or_ge (v - u) (5123/10000) with h2 | h2
  · unfold p0 at b1; unfold pH at b2; unfold qi at a1 a3
    nlinarith
  rcases lt_or_ge (106/100) (v + u) with h3 | h3
  · have a4 := dl_le_qo (v - u)
    unfold p0 at b1; unfold pH at b2; unfold qo at a2 a4
    nlinarith
  · have := tozhdestvo2 u v
    linarith [os_le_ps (show 1/5 ≤ v by linarith), dl_le_qm h2 (by linarith),
      dl_le_qm (show 5123/10000 ≤ v + u by linarith) h3]

/-! ## Лемма: короткие диагонали -/

theorem lemma_kor {u v : ℚ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    vesOsi u + vesOsi v + vesKor (v - u) + vesKor (v + u) ≤ 1 := by
  have c1 := os_le_chetvert hu
  have c2 := os_le_chetvert (hu.trans huv)
  have s1 := kor_le_polovina (show v - u ≤ 1 by linarith)
  rcases lt_or_ge (v + u) 1 with h | h
  · have e2 : vesKor (v + u) = max 0 (g1 (v + u)) := ite_eq_left h
    rcases le_total (g1 (v + u)) 0 with h1 | h1
    · rw [e2, max_eq_left h1]; linarith
    · have h2 : g1 (v + u) ≤ g1 (v - u) := by unfold g1; nlinarith [mul_nonneg hu (hu.trans huv)]
      have e1 : vesKor (v - u) = g1 (v - u) := by
        unfold vesKor; rw [ite_eq_left (by linarith), max_eq_right (h1.trans h2)]
      rw [e1, e2, max_eq_right h1]
      linarith [tozhdestvo3 u v, os_le_p0 u, os_le_p0 v]
  rcases lt_or_ge (v + u) (10968/10000) with h1 | h1
  · have e2 : vesKor (v + u) = 0 := by
      unfold vesKor; rw [ite_eq_right (not_lt.mpr h), ite_eq_left h1]
    rw [e2]; linarith
  have e2 : vesKor (v + u) = g2 (v + u) := by
    unfold vesKor; rw [ite_eq_right (not_lt.mpr h), ite_eq_right (not_lt.mpr h1)]
  rw [e2]
  rcases le_or_gt (132/1000) u with h2 | h2
  · have b1 := os_le_pH h2
    have b2 := os_le_pH (h2.trans huv)
    unfold pH at b1 b2; unfold g2
    nlinarith [sq_nonneg (v - u)]
  · have b1 := os_le_p0 u
    have e1 : vesKor (v - u) = 0 := by
      have h3 : g1 (v - u) ≤ 0 := by unfold g1; nlinarith
      unfold vesKor; rw [ite_eq_left (by linarith), max_eq_left h3]
    have h4 : g2 (v + u) ≤ 1/10 := by unfold g2; nlinarith
    rw [e1]; unfold p0 at b1; nlinarith

end Granica
