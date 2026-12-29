import Granica.Vesa

/-!
# Площади под кривыми весов (granica.md, раздел 3)

`FC` и `FL` это площади под `vesOsi` и `vesDl` от нуля. Точки смены кусков взяты рациональными,
рядом с настоящими корнями, поэтому везде есть запас `eta` = 1/4000000 на единицу длины.
Главное здесь `kletkaC` и `kletkaL`: площадь над отрезком [u-h, u+h] не больше 2h·вес(u)
плюс малая поправка порядка h³. Интегралы не нужны: всё проверяется на многочленах.
-/

namespace Granica

/-! ## Первообразные кусков -/

def P0 (t : ℚ) : ℚ := 21419/30000 * t^3
def PH (t : ℚ) : ℚ := 1/4 * t - 12249/30000 * (t - 5484/10000)^3
def PS (t : ℚ) : ℚ := 1376/10000 * t + 21419/30000 * (t - 923/1000)^3
def QI (t : ℚ) : ℚ := 898/10000 * t + 12249/60000 * t^3
def QM (t : ℚ) : ℚ := 4312/10000 * t - 21419/60000 * (t - 923/1000)^3
def QO (t : ℚ) : ℚ := 4102/10000 * t + 12249/60000 * (t - 10968/10000)^3

def eta : ℚ := 1/4000000

def u1 : ℚ := 267681/1000000
def u2 : ℚ := 756615/1000000
def u3 : ℚ := 816813/1000000
def t1 : ℚ := 662172/1000000
def t2 : ℚ := 912182/1000000

/-- Площадь под весом столбца от 0 до t. -/
def FC (t : ℚ) : ℚ :=
  if t ≤ u1 then P0 t - P0 0
  else if t ≤ u2 then PH t - PH u1 + (P0 u1 - P0 0)
  else if t ≤ u3 then PS t - PS u2 + (PH u2 - PH u1 + (P0 u1 - P0 0))
  else PH t - PH u3 + (PS u3 - PS u2 + (PH u2 - PH u1 + (P0 u1 - P0 0)))

/-- Площадь под весом длинной диагонали от 0 до t. -/
def FL (t : ℚ) : ℚ :=
  if t ≤ t1 then QI t - QI 0
  else if t ≤ t2 then QM t - QM t1 + (QI t1 - QI 0)
  else QO t - QO t2 + (QM t2 - QM t1 + (QI t1 - QI 0))

/-! ## Сравнение приростов -/

/-- Прирост F на [a, b] не больше прироста P (с запасом), если a, b в [lo, hi]. -/
def Rost (F P : ℚ → ℚ) (lo hi : ℚ) : Prop :=
  ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → F b - F a ≤ P b - P a + eta * (b - a)

/-- Склейка в точке τ. -/
theorem Rost.skleit {F P : ℚ → ℚ} {lo τ hi : ℚ} (h1 : Rost F P lo τ) (h2 : Rost F P τ hi) :
    Rost F P lo hi := by
  intro a b ha hab hb
  rcases le_total b τ with h | h
  · exact h1 a b ha hab h
  rcases le_total τ a with h' | h'
  · exact h2 a b h' hab hb
  · linarith [h1 a τ ha h' le_rfl, h2 τ b le_rfl h hb,
      show eta * (b - a) = eta * (b - τ) + eta * (τ - a) by ring]

/-- На отрезке F отличается от G на постоянную. -/
theorem Rost.zamena {F G P : ℚ → ℚ} {lo hi c : ℚ} (h : Rost G P lo hi)
    (hF : ∀ t, lo ≤ t → t ≤ hi → F t = G t + c) : Rost F P lo hi := by
  intro a b ha hab hb
  rw [hF a ha (hab.trans hb), hF b (ha.trans hab) hb]
  linarith [h a b ha hab hb]

theorem Rost.sam (P : ℚ → ℚ) (lo hi : ℚ) : Rost P P lo hi := by
  intro a b _ hab _
  have : 0 ≤ eta * (b - a) := mul_nonneg (by norm_num [eta]) (by linarith)
  linarith

/-- Правило Симпсона для кубических многочленов: если G' = g <= p = P' с запасом, приросты сравнимы. -/
theorem Rost.simpson {G P g p : ℚ → ℚ} {lo hi : ℚ}
    (hG : ∀ a b, G b - G a = (b - a) * ((g a + 4 * g ((a + b) / 2) + g b) / 6))
    (hP : ∀ a b, P b - P a = (b - a) * ((p a + 4 * p ((a + b) / 2) + p b) / 6))
    (h : ∀ t, lo ≤ t → t ≤ hi → g t ≤ p t + eta) : Rost G P lo hi := by
  intro a b ha hab hb
  rw [hG, hP]
  have h1 := h a ha (hab.trans hb)
  have h2 := h ((a + b) / 2) (by linarith) (by linarith)
  have h3 := h b (ha.trans hab) hb
  have h4 := mul_le_mul_of_nonneg_left
    (show (g a + 4 * g ((a + b) / 2) + g b) / 6 ≤ (p a + 4 * p ((a + b) / 2) + p b) / 6 + eta by
      linarith) (sub_nonneg.mpr hab)
  linarith

theorem s0 (a b : ℚ) : P0 b - P0 a = (b - a) * ((p0 a + 4 * p0 ((a + b) / 2) + p0 b) / 6) := by
  unfold P0 p0; ring
theorem sH (a b : ℚ) : PH b - PH a = (b - a) * ((pH a + 4 * pH ((a + b) / 2) + pH b) / 6) := by
  unfold PH pH; ring
theorem sS (a b : ℚ) : PS b - PS a = (b - a) * ((ps a + 4 * ps ((a + b) / 2) + ps b) / 6) := by
  unfold PS ps; ring
theorem sI (a b : ℚ) : QI b - QI a = (b - a) * ((qi a + 4 * qi ((a + b) / 2) + qi b) / 6) := by
  unfold QI qi; ring
theorem sM (a b : ℚ) : QM b - QM a = (b - a) * ((qm a + 4 * qm ((a + b) / 2) + qm b) / 6) := by
  unfold QM qm; ring
theorem sO (a b : ℚ) : QO b - QO a = (b - a) * ((qo a + 4 * qo ((a + b) / 2) + qo b) / 6) := by
  unfold QO qo; ring

/-! ## Куски FC и FL -/

theorem FC1 (t : ℚ) (_ : 0 ≤ t) (h : t ≤ u1) : FC t = P0 t + -P0 0 := by
  unfold FC; rw [ite_eq_left h]; ring
theorem FC2 (t : ℚ) (h1 : u1 ≤ t) (h : t ≤ u2) :
    FC t = PH t + (-PH u1 + (P0 u1 - P0 0)) := by
  unfold FC
  rcases eq_or_lt_of_le h1 with e | e
  · rw [← e, ite_eq_left le_rfl]; ring
  · rw [ite_eq_right (not_le.mpr e), ite_eq_left h]; ring
theorem FC3 (t : ℚ) (h1 : u2 ≤ t) (h : t ≤ u3) :
    FC t = PS t + (-PS u2 + (PH u2 - PH u1 + (P0 u1 - P0 0))) := by
  unfold FC
  have e1 : u1 < u2 := by norm_num [u1, u2]
  rcases eq_or_lt_of_le h1 with e | e
  · rw [← e, ite_eq_right (not_le.mpr e1), ite_eq_left le_rfl]; ring
  · rw [ite_eq_right (not_le.mpr (e1.trans e)), ite_eq_right (not_le.mpr e), ite_eq_left h]; ring
theorem FC4 (t : ℚ) (h1 : u3 ≤ t) (_ : t ≤ 1) :
    FC t = PH t + (-PH u3 + (PS u3 - PS u2 + (PH u2 - PH u1 + (P0 u1 - P0 0)))) := by
  unfold FC
  have e1 : u1 < u2 := by norm_num [u1, u2]
  have e2 : u2 < u3 := by norm_num [u2, u3]
  rcases eq_or_lt_of_le h1 with e | e
  · rw [← e, ite_eq_right (not_le.mpr (e1.trans e2)), ite_eq_right (not_le.mpr e2),
      ite_eq_left le_rfl]; ring
  · rw [ite_eq_right (not_le.mpr (e1.trans (e2.trans e))), ite_eq_right (not_le.mpr (e2.trans e)),
      ite_eq_right (not_le.mpr e)]; ring

theorem FL1 (t : ℚ) (_ : 0 ≤ t) (h : t ≤ t1) : FL t = QI t + -QI 0 := by
  unfold FL; rw [ite_eq_left h]; ring
theorem FL2 (t : ℚ) (h1 : t1 ≤ t) (h : t ≤ t2) :
    FL t = QM t + (-QM t1 + (QI t1 - QI 0)) := by
  unfold FL
  rcases eq_or_lt_of_le h1 with e | e
  · rw [← e, ite_eq_left le_rfl]; ring
  · rw [ite_eq_right (not_le.mpr e), ite_eq_left h]; ring
theorem FL3 (t : ℚ) (h1 : t2 ≤ t) (_ : t ≤ 3) :
    FL t = QO t + (-QO t2 + (QM t2 - QM t1 + (QI t1 - QI 0))) := by
  unfold FL
  have e1 : t1 < t2 := by norm_num [t1, t2]
  rcases eq_or_lt_of_le h1 with e | e
  · rw [← e, ite_eq_right (not_le.mpr e1), ite_eq_left le_rfl]; ring
  · rw [ite_eq_right (not_le.mpr (e1.trans e)), ite_eq_right (not_le.mpr e)]; ring

/-! ## FC растёт не быстрее каждого куска там, где кусок не меньше веса -/

theorem FC_p0 : Rost FC P0 0 1 := by
  refine Rost.skleit (τ := u1) ((Rost.sam P0 _ _).zamena FC1) ?_
  refine Rost.skleit (τ := u2) ((Rost.simpson sH s0 fun t h1 h2 => ?_).zamena FC2) ?_
  · unfold pH p0 eta; unfold u1 at h1; unfold u2 at h2; nlinarith
  refine Rost.skleit (τ := u3) ((Rost.simpson sS s0 fun t h1 h2 => ?_).zamena FC3)
    ((Rost.simpson sH s0 fun t h1 h2 => ?_).zamena FC4)
  · unfold ps p0 eta; unfold u2 at h1; nlinarith
  · unfold pH p0 eta; unfold u3 at h1; nlinarith

theorem FC_pH : Rost FC PH (132/1000) 1 := by
  refine Rost.skleit (τ := u1) ((Rost.simpson s0 sH fun t h1 h2 => ?_).zamena
    (fun t h => FC1 t (by linarith))) ?_
  · unfold pH p0 eta; unfold u1 at h2; nlinarith
  refine Rost.skleit (τ := u2) ((Rost.sam PH _ _).zamena FC2) ?_
  refine Rost.skleit (τ := u3) ((Rost.simpson sS sH fun t h1 h2 => ?_).zamena FC3)
    ((Rost.sam PH _ _).zamena FC4)
  unfold ps pH eta; unfold u2 at h1; unfold u3 at h2; nlinarith

theorem FC_ps : Rost FC PS (1/5) 1 := by
  refine Rost.skleit (τ := u1) ((Rost.simpson s0 sS fun t h1 h2 => ?_).zamena
    (fun t h => FC1 t (by linarith))) ?_
  · unfold ps p0 eta; unfold u1 at h2; nlinarith
  refine Rost.skleit (τ := u2) ((Rost.simpson sH sS fun t h1 h2 => ?_).zamena FC2) ?_
  · unfold ps pH eta; unfold u1 at h1; unfold u2 at h2; nlinarith
  refine Rost.skleit (τ := u3) ((Rost.sam PS _ _).zamena FC3)
    ((Rost.simpson sH sS fun t h1 h2 => ?_).zamena FC4)
  unfold ps pH eta; unfold u3 at h1; nlinarith

theorem FL_qi : Rost FL QI 0 (101/100) := by
  refine Rost.skleit (τ := t1) ((Rost.sam QI _ _).zamena FL1) ?_
  refine Rost.skleit (τ := t2) ((Rost.simpson sM sI fun t h1 h2 => ?_).zamena FL2)
    ((Rost.simpson sO sI fun t h1 h2 => ?_).zamena (fun t h1 h2 => FL3 t h1 (by linarith)))
  · unfold qm qi eta; unfold t1 at h1; unfold t2 at h2; nlinarith
  · unfold qo qi eta; unfold t2 at h1; nlinarith

theorem FL_qm : Rost FL QM (55/100) (105/100) := by
  refine Rost.skleit (τ := t1) ((Rost.simpson sI sM fun t h1 h2 => ?_).zamena
    (fun t h => FL1 t (by linarith))) ?_
  · unfold qm qi eta; unfold t1 at h2; nlinarith
  refine Rost.skleit (τ := t2) ((Rost.sam QM _ _).zamena FL2)
    ((Rost.simpson sO sM fun t h1 h2 => ?_).zamena (fun t h1 h2 => FL3 t h1 (by linarith)))
  unfold qo qm eta; unfold t2 at h1; nlinarith

theorem FL_qo : Rost FL QO 0 3 := by
  refine Rost.skleit (τ := t1) ((Rost.simpson sI sO fun t h1 h2 => ?_).zamena FL1) ?_
  · unfold qo qi eta; unfold t1 at h2; nlinarith
  refine Rost.skleit (τ := t2) ((Rost.simpson sM sO fun t h1 h2 => ?_).zamena FL2)
    ((Rost.sam QO _ _).zamena FL3)
  unfold qo qm eta; unfold t1 at h1; unfold t2 at h2; nlinarith

/-! ## Одна клетка суммы -/

/-- Площадь FC над [u-h, u+h] против веса в середине. -/
theorem kletkaC {u h : ℚ} (h0 : 0 ≤ h) (hh : h ≤ 1/500) (h1 : 0 ≤ u - h) (h2 : u + h ≤ 1) :
    FC (u + h) - FC (u - h) ≤ 2 * h * vesOsi u + 21419/15000 * h^3 + 2 * h * eta := by
  have h3 : 0 ≤ h^3 := by positivity
  have hab : u - h ≤ u + h := by linarith
  have hm : vesOsi u = p0 u ∨ (1/5 ≤ u ∧ vesOsi u = pH u) ∨ (1/5 ≤ u ∧ vesOsi u = ps u ∧ ps u ≤ p0 u) := by
    unfold vesOsi; split_ifs with h4
    · exact Or.inl rfl
    · rcases min_choice (p0 u) (min (pH u) (ps u)) with e | e
      · exact Or.inl e
      · rcases min_choice (pH u) (ps u) with e2 | e2
        · exact Or.inr (Or.inl ⟨not_lt.mp h4, by rw [e, e2]⟩)
        · refine Or.inr (Or.inr ⟨not_lt.mp h4, by rw [e, e2], ?_⟩)
          rw [← e2, ← e]; exact min_le_left _ _
  rcases hm with e | ⟨h4, e⟩ | ⟨h4, e, h5⟩
  · have := FC_p0 (u - h) (u + h) h1 hab h2
    rw [e]; unfold P0 at this; unfold p0; linarith
  · have := FC_pH (u - h) (u + h) (by linarith) hab h2
    rw [e]; unfold PH at this; unfold pH; linarith
  · have h6 : 2/5 ≤ u := by unfold ps p0 at h5; linarith
    have := FC_ps (u - h) (u + h) (by linarith) hab h2
    rw [e]; unfold PS at this; unfold ps; linarith

/-- Площадь FL над [t-h, t+h] против веса в середине. -/
theorem kletkaL {t h : ℚ} (h0 : 0 ≤ h) (hh : h ≤ 1/500) (h1 : 0 ≤ t - h) (h2 : t + h ≤ 3) :
    FL (t + h) - FL (t - h) ≤ 2 * h * vesDl t + 12249/30000 * h^3 + 2 * h * eta := by
  have h3 : 0 ≤ h^3 := by positivity
  have hab : t - h ≤ t + h := by linarith
  have hm : (t < 1 ∧ vesDl t = qi t) ∨ (3/5 ≤ t ∧ t < 1 ∧ vesDl t = qm t) ∨ vesDl t = qo t := by
    unfold vesDl; split_ifs with h4 h5
    · exact Or.inl ⟨by linarith, rfl⟩
    · rcases min_choice (qi t) (min (qm t) (qo t)) with e | e
      · exact Or.inl ⟨h5, e⟩
      · rcases min_choice (qm t) (qo t) with e2 | e2
        · exact Or.inr (Or.inl ⟨not_lt.mp h4, h5, by rw [e, e2]⟩)
        · exact Or.inr (Or.inr (by rw [e, e2]))
    · exact Or.inr (Or.inr rfl)
  rcases hm with ⟨h4, e⟩ | ⟨h4, h5, e⟩ | e
  · have := FL_qi (t - h) (t + h) h1 hab (by linarith)
    rw [e]; unfold QI at this; unfold qi; linarith
  · have := FL_qm (t - h) (t + h) (by linarith) hab (by linarith)
    rw [e]; unfold QM at this; unfold qm; linarith
  · have := FL_qo (t - h) (t + h) h1 hab h2
    rw [e]; unfold QO at this; unfold qo; linarith

end Granica
