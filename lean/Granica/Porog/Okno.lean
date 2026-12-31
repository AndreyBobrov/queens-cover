import Granica.Porog.Osnova11

/-!
# Чистое окно и угол без потерь (`dokazatelstva/okno.md`, `dokazatelstva/ugol.md`)

`dve_stroki` это лемма 1 из `okno.md`, `sosedi`, `granitsy`, `okno` теорема о чистом окне, `ugol` теорема 2 из `ugol.md`.
Кроме `granitsy`, нигде не нужно, чтобы доска была накрыта целиком: хватает нулевых потерь на указанных местах.
-/

namespace Granica.Porog

open Finset

/-- Лемма 1: на двух строках `y` и `y + t` число «разность минус сумма со сдвигом» меняется только на потерях. -/
theorem dve_stroki (E U V : Finset ℤ) (y t x : ℤ) :
    (ind V (y - x) - ind U (x + t + y)) - (ind V (y - (x - t)) - ind U (x + y))
      = otkl E U V y x - otkl E U V (y + t) x := by
  unfold otkl
  rw [show x + (y + t) = x + t + y by ring, show y + t - x = y - (x - t) by ring]
  ring

private theorem ind01 (A : Finset ℤ) (z : ℤ) : (z ∈ A ∧ ind A z = 1) ∨ (z ∉ A ∧ ind A z = 0) := by
  unfold ind
  by_cases h : z ∈ A <;> simp [h]

/-- Два соседних места класса: если на них у строк `y`, `y+t`, `y+2t` нет потерь, то столбцы оба свободны или оба
заняты. Длина окна не важна. -/
theorem sosedi {E U V : Finset ℤ} {y t x : ℤ}
    (h1 : otkl E U V y x = 0) (h2 : otkl E U V (y + t) x = 0) (h3 : otkl E U V (y + 2 * t) x = 0)
    (g1 : otkl E U V y (x + t) = 0) (g2 : otkl E U V (y + t) (x + t) = 0)
    (g3 : otkl E U V (y + 2 * t) (x + t) = 0) : x ∈ E ↔ x + t ∈ E := by
  unfold otkl at h1 h2 h3 g1 g2 g3
  rw [show x + (y + t) = x + t + y by ring] at h2
  rw [show x + (y + 2 * t) = x + 2 * t + y by ring] at h3
  rw [show x + t + (y + t) = x + 2 * t + y by ring, show y + t - (x + t) = y - x by ring] at g2
  rw [show x + t + (y + 2 * t) = x + 3 * t + y by ring, show y + 2 * t - (x + t) = y + t - x by ring] at g3
  have ch : ∀ (A : Finset ℤ) (w : ℤ), (w ∈ A ↔ ind A w = 1) ∧ 0 ≤ ind A w ∧ ind A w ≤ 1 := fun A w => by
    rcases ind01 A w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have q1 := (ch V (y - x)).2
  have q2 := (ch U (x + t + y)).2
  have q3 := (ch V (y + t - x)).2
  have q4 := (ch U (x + 2 * t + y)).2
  have q5 := (ch E x).2
  have q6 := (ch E (x + t)).2
  have q7 := (ch U (x + y)).2
  have q8 := (ch V (y - (x + t))).2
  have q9 := (ch V (y + 2 * t - x)).2
  have q10 := (ch U (x + 3 * t + y)).2
  have e : ind E x = ind E (x + t) := by omega
  rw [(ch E x).1, (ch E (x + t)).1, e]

/-- **Границы стоят потерь.** Пусть строки `y`, `y+t`, `y+2t` свободны. Мест, где из столбцов `x`, `x+t` ровно один
свободен, не больше удвоенных потерь этих трёх строк. При `t = 1`: свободные столбцы это немного сплошных отрезков. -/
theorem granitsy {E F U V : Finset ℤ} (hN : Nakryto E F U V) {y t : ℤ} (a b : ℤ) (ht : 0 ≤ t) (h0 : y ∈ F)
    (h1 : y + t ∈ F) (h2 : y + 2 * t ∈ F) :
    (((Icc a (b - t)).filter fun x => ¬ (x ∈ E ↔ x + t ∈ E)).card : ℤ)
      ≤ 2 * (potStr E U V a b y + potStr E U V a b (y + t) + potStr E U V a b (y + 2 * t)) := by
  have neo : ∀ z ∈ F, ∀ x, 0 ≤ otkl E U V z x := fun z hz x => by
    have := fun hx => hN x hx z hz
    unfold otkl ind
    by_cases h1 : x + z ∈ U <;> by_cases h2 : z - x ∈ V <;> by_cases h3 : x ∈ E <;> simp_all
  obtain ⟨p, hp⟩ : ∃ p : ℤ → ℤ, p = fun x => otkl E U V y x + otkl E U V (y + t) x + otkl E U V (y + 2 * t) x := ⟨_, rfl⟩
  have pn : ∀ x, 0 ≤ p x := fun x => by
    have := neo _ h0 x; have := neo _ h1 x; have := neo _ h2 x
    rw [hp]; dsimp only; omega
  have e : potStr E U V a b y + potStr E U V a b (y + t) + potStr E U V a b (y + 2 * t) = ∑ x ∈ Icc a b, p x := by
    rw [hp]; unfold potStr; rw [← sum_add_distrib, ← sum_add_distrib]
  have k1 : ∑ x ∈ Icc a (b - t), p x ≤ ∑ x ∈ Icc a b, p x :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega)) fun x _ _ => pn x
  have k2 : ∑ x ∈ Icc a (b - t), p (x + t) ≤ ∑ x ∈ Icc a b, p x := by
    rw [← sum_image (f := p) (g := fun x => x + t) fun x _ y _ h => by simpa using h]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => pn x
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    have := mem_Icc.1 hz
    exact mem_Icc.2 (by omega)
  have k3 : (((Icc a (b - t)).filter fun x => ¬ (x ∈ E ↔ x + t ∈ E)).card : ℤ) ≤ ∑ x ∈ Icc a (b - t), (p x + p (x + t)) := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun x _ => ?_
    have q1 := pn x
    have q2 := pn (x + t)
    split_ifs with h
    · omega
    · by_contra hc
      have z1 : p x = 0 := by omega
      have z2 : p (x + t) = 0 := by omega
      have := neo _ h0 x; have := neo _ h1 x; have := neo _ h2 x
      have := neo _ h0 (x + t); have := neo _ h1 (x + t); have := neo _ h2 (x + t)
      rw [hp] at z1 z2; dsimp only at z1 z2
      exact h (sosedi (U := U) (V := V) (y := y) (t := t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  rw [sum_add_distrib] at k3
  rw [e]; omega

/-- Три места подряд в одном классе. -/
private theorem trojka {E U V : Finset ℤ} {y t z : ℤ}
    (h : ∀ x, x = z ∨ x = z + t ∨ x = z + 2 * t →
      otkl E U V y x = 0 ∧ otkl E U V (y + t) x = 0 ∧ otkl E U V (y + 2 * t) x = 0) :
    ((z ∈ E ↔ z + t ∈ E) ∧ (z + t ∈ E ↔ z + 2 * t ∈ E)) ∧
      (y - z ∈ V ↔ y - (z + 2 * t) ∈ V) ∧ (z + y ∈ U ↔ z + 2 * t + y ∈ U) := by
  obtain ⟨a1, a2, a3⟩ := h z (by simp)
  obtain ⟨b1, b2, b3⟩ := h (z + t) (by simp)
  obtain ⟨c1, c2, c3⟩ := h (z + 2 * t) (by simp)
  unfold otkl at a1 a2 a3 b1 b2 b3 c1 c2 c3
  rw [show z + (y + t) = z + t + y by ring, show y + t - z = y - (z - t) by ring] at a2
  rw [show z + (y + 2 * t) = z + 2 * t + y by ring, show y + 2 * t - z = y - (z - 2 * t) by ring] at a3
  rw [show z + t + (y + t) = z + 2 * t + y by ring, show y + t - (z + t) = y - z by ring] at b2
  rw [show z + t + (y + 2 * t) = z + 3 * t + y by ring, show y + 2 * t - (z + t) = y - (z - t) by ring] at b3
  rw [show z + 2 * t + (y + t) = z + 3 * t + y by ring, show y + t - (z + 2 * t) = y - (z + t) by ring] at c2
  rw [show z + 2 * t + (y + 2 * t) = z + 4 * t + y by ring, show y + 2 * t - (z + 2 * t) = y - z by ring] at c3
  have ch : ∀ (A : Finset ℤ) (w : ℤ), (w ∈ A ↔ ind A w = 1) ∧ 0 ≤ ind A w ∧ ind A w ≤ 1 := fun A w => by
    rcases ind01 A w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have q1 := (ch V (y - (z - t))).2
  have q2 := (ch V (y - (z - 2 * t))).2
  have q3 := (ch V (y - (z + t))).2
  have q4 := (ch U (z + t + y)).2
  have q5 := (ch U (z + 3 * t + y)).2
  have q6 := (ch U (z + 4 * t + y)).2
  have g1 := (ch V (y - z)).2
  have g2 := (ch V (y - (z + 2 * t))).2
  have g3 := (ch U (z + y)).2
  have g4 := (ch U (z + 2 * t + y)).2
  have k1 := (ch E z).2
  have k2 := (ch E (z + t)).2
  have k3 := (ch E (z + 2 * t)).2
  have hu : ind U (z + y) = ind U (z + 2 * t + y) := by omega
  have hv : ind V (y - z) = ind V (y - (z + 2 * t)) := by omega
  have e1 : ind E z = ind E (z + t) := by omega
  have e2 : ind E (z + t) = ind E (z + 2 * t) := by omega
  exact ⟨⟨by rw [(ch E z).1, (ch E (z + t)).1, e1], by rw [(ch E (z + t)).1, (ch E (z + 2 * t)).1, e2]⟩,
    by rw [(ch V _).1, (ch V (y - (z + 2 * t))).1, hv], by rw [(ch U _).1, (ch U (z + 2 * t + y)).1, hu]⟩

/-- **Чистое окно.** Если на `3t` или больше местах подряд у строк `y`, `y+t`, `y+2t` нет потерь, то внутри этого
куска столбцы одного класса по модулю `t` или все свободны, или все заняты, а суммы и разности идут с периодом `2t`. -/
theorem okno (E U V : Finset ℤ) (y t p q : ℤ) (ht : 0 < t) (hd : p + 3 * t ≤ q + 1)
    (h : ∀ x, p ≤ x → x ≤ q → otkl E U V y x = 0 ∧ otkl E U V (y + t) x = 0 ∧ otkl E U V (y + 2 * t) x = 0) :
    (∀ x, p ≤ x → x + t ≤ q → (x ∈ E ↔ x + t ∈ E)) ∧
      ∀ x, p ≤ x → x + 2 * t ≤ q → (y - x ∈ V ↔ y - (x + 2 * t) ∈ V) ∧ (x + y ∈ U ↔ x + 2 * t + y ∈ U) := by
  have tr : ∀ z, p ≤ z → z + 2 * t ≤ q → _ := fun z h1 h2 => trojka (E := E) (U := U) (V := V) (y := y) (t := t)
    (z := z) fun x hx => h x (by rcases hx with r | r | r <;> omega) (by rcases hx with r | r | r <;> omega)
  refine ⟨fun x h1 h2 => ?_, fun x h1 h2 => (tr x h1 h2).2⟩
  by_cases h3 : x + 2 * t ≤ q
  · exact (tr x h1 h3).1.1
  · have := (tr (x - t) (by omega) (by omega)).1.2
    rwa [show x - t + t = x by ring, show x - t + 2 * t = x + t by ring] at this

/-- Теорема 2 из `ugol.md` на языке отступов: `S`, `T` свободные столбцы и строки, `P` суммы, `W` разности. -/
private theorem ugol_otstupy (S T P W : ℤ → Prop) (h : ℤ) (hh : 0 ≤ h) (s0 : S 0) (t0 : T 0) (w0 : W 0)
    (hr : ∀ y, 0 ≤ y → y ≤ 2 * h → T y → ∀ x, 0 ≤ x → x ≤ 2 * h →
      ((P (x + y) ∨ W (y - x)) ↔ S x) ∧ ¬ (P (x + y) ∧ W (y - x)))
    (hc : ∀ x, 0 ≤ x → x ≤ 2 * h → S x → ∀ y, 0 ≤ y → y ≤ 2 * h →
      ((P (x + y) ∨ W (y - x)) ↔ T y) ∧ ¬ (P (x + y) ∧ W (y - x))) :
    (∀ i, 0 ≤ i → i ≤ 2 * h → (S i ↔ T i)) ∧
      ∃ d N, 0 < d ∧ ∀ i, 0 ≤ i → i ≤ h → ((S i ∧ ¬ P i) ↔ (d ∣ i ∧ i ≤ N)) := by
  have st : ∀ i, 0 ≤ i → i ≤ 2 * h → (S i ↔ T i) := fun i h1 h2 =>
    ⟨fun hs => ((hc i h1 h2 hs i h1 h2).1).1 (Or.inr (by simpa using w0)),
      fun hs => ((hr i h1 h2 hs i h1 h2).1).1 (Or.inr (by simpa using w0))⟩
  have r0 : ∀ x, 0 ≤ x → x ≤ 2 * h → ((P x ∨ W (-x)) ↔ S x) ∧ ¬ (P x ∧ W (-x)) := fun x h1 h2 => by
    simpa using hr 0 le_rfl (by omega) t0 x h1 h2
  have c0 : ∀ y, 0 ≤ y → y ≤ 2 * h → ((P y ∨ W y) ↔ T y) ∧ ¬ (P y ∧ W y) := fun y h1 h2 => by
    simpa using hc 0 le_rfl (by omega) s0 y h1 h2
  -- разность влево или вправо даёт линию, накрытую разностью
  have dl : ∀ x, 0 ≤ x → x ≤ 2 * h → W (-x) → S x ∧ ¬ P x := fun x h1 h2 hw =>
    ⟨(r0 x h1 h2).1.1 (Or.inr hw), fun hp => (r0 x h1 h2).2 ⟨hp, hw⟩⟩
  have dp : ∀ x, 0 ≤ x → x ≤ 2 * h → W x → S x ∧ ¬ P x := fun x h1 h2 hw =>
    ⟨(st x h1 h2).2 ((c0 x h1 h2).1.1 (Or.inr hw)), fun hp => (c0 x h1 h2).2 ⟨hp, hw⟩⟩
  have net : ∀ n : ℕ, ∀ x y : ℤ, 0 < x → x ≤ y → x + y ≤ 2 * h → (x + y).toNat = n →
      (S x ∧ ¬ P x) → (S y ∧ ¬ P y) → ¬ P (x + y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hx hxy hs hn dx dy hp
      have tx := (st x (by omega) (by omega)).1 dx.1
      have ty := (st y (by omega) (by omega)).1 dy.1
      have nw : ¬ W (y - x) := fun hw => (hr y (by omega) (by omega) ty x (by omega) (by omega)).2 ⟨hp, hw⟩
      rcases eq_or_lt_of_le hxy with e | hlt
      · subst e; exact nw (by simpa using w0)
      have wx : W (-x) := by
        rcases (r0 x (by omega) (by omega)).1.2 dx.1 with q | q
        · exact absurd q dx.2
        · exact q
      have s2 : S (2 * x) := (hr x (by omega) (by omega) tx (2 * x) (by omega) (by omega)).1.1
        (Or.inr (by rwa [show x - 2 * x = -x by ring]))
      have t2 := (st _ (by omega) (by omega)).1 s2
      have se : S (y - x) := (hr (2 * x) (by omega) (by omega) t2 (y - x) (by omega) (by omega)).1.1
        (Or.inl (by rwa [show y - x + 2 * x = x + y by ring]))
      have pe : P (y - x) := by
        rcases (c0 (y - x) (by omega) (by omega)).1.2 ((st _ (by omega) (by omega)).1 se) with q | q
        · exact q
        · exact absurd q nw
      have we : W (x - (y - x)) := by
        rcases (hr x (by omega) (by omega) tx (y - x) (by omega) (by omega)).1.2 se with q | q
        · exact absurd (by rwa [show y - x + x = y by ring] at q) dy.2
        · exact q
      rcases lt_trichotomy x (y - x) with l | l | l
      · have dz := dl (y - x - x) (by omega) (by omega) (by rwa [show -(y - x - x) = x - (y - x) by ring])
        rcases le_total x (y - x - x) with m | m
        · exact ih _ (by omega) x (y - x - x) hx m (by omega) rfl dx dz (by rwa [show x + (y - x - x) = y - x by ring])
        · exact ih _ (by omega) (y - x - x) x (by omega) m (by omega) rfl dz dx
            (by rwa [show y - x - x + x = y - x by ring])
      · rw [← l] at pe; exact dx.2 pe
      · have dz := dp (x - (y - x)) (by omega) (by omega) we
        have tz := (st _ (by omega) (by omega)).1 dz.1
        have pz : P (x + (x - (y - x))) := by
          rcases (hr (x - (y - x)) (by omega) (by omega) tz x (by omega) (by omega)).1.2 dx.1 with q | q
          · exact q
          · exact absurd ⟨pe, by rwa [show x - (y - x) - x = -(y - x) by ring] at q⟩
              (r0 (y - x) (by omega) (by omega)).2
        exact ih _ (by omega) (x - (y - x)) x (by omega) (by omega) (by omega) rfl dz dx
          (by rwa [show x - (y - x) + x = x + (x - (y - x)) by ring])
  have d0 : S 0 ∧ ¬ P 0 := dp 0 le_rfl (by omega) w0
  have razn : ∀ x y, 0 ≤ x → x ≤ y → y ≤ h → (S x ∧ ¬ P x) → (S y ∧ ¬ P y) → S (y - x) ∧ ¬ P (y - x) := by
    intro x y h1 h2 h3 dx dy
    rcases eq_or_lt_of_le h1 with e | hx
    · subst e; simpa using dy
    have np := net _ x y hx h2 (by omega) rfl dx dy
    rcases (hr y (by omega) (by omega) ((st y (by omega) (by omega)).1 dy.1) x (by omega) (by omega)).1.2 dx.1 with q | q
    · exact absurd q np
    · exact dp _ (by omega) (by omega) q
  refine ⟨st, ?_⟩
  by_cases hD : ∃ i, 0 < i ∧ i ≤ h ∧ S i ∧ ¬ P i
  · obtain ⟨d, ⟨d1, d2, d3⟩, hm⟩ := Int.exists_least_of_bdd
      (P := fun i => 0 < i ∧ i ≤ h ∧ S i ∧ ¬ P i) ⟨0, fun z hz => hz.1.le⟩ hD
    obtain ⟨N, ⟨n1, n2, n3⟩, hM⟩ := Int.exists_greatest_of_bdd
      (P := fun i => 0 ≤ i ∧ i ≤ h ∧ S i ∧ ¬ P i) ⟨h, fun z hz => hz.2.1⟩ ⟨0, le_rfl, hh, d0⟩
    have del : ∀ n : ℕ, ∀ i : ℤ, 0 ≤ i → i ≤ h → i.toNat = n → S i ∧ ¬ P i → d ∣ i := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i h1 h2 hn di
        rcases eq_or_lt_of_le h1 with e | hi
        · subst e; exact dvd_zero d
        have hdi := hm i ⟨hi, h2, di⟩
        have := ih _ (by omega) (i - d) (by omega) (by omega) rfl (razn d i d1.le hdi h2 d3 di)
        simpa using dvd_add this (dvd_refl d)
    have vniz : ∀ l : ℕ, d * l ≤ N → S (N - d * l) ∧ ¬ P (N - d * l) := by
      intro l
      induction l with
      | zero => intro _; simpa using n3
      | succ l ih =>
        intro hl
        push_cast at hl ⊢
        have e : d * ((l : ℤ) + 1) = d * l + d := by ring
        have pl : 0 ≤ d * (l : ℤ) := by positivity
        rw [e] at hl ⊢
        have := razn d (N - d * l) d1.le (by omega) (by omega) d3 (ih (by omega))
        rwa [show N - (d * (l : ℤ) + d) = N - d * l - d by ring]
    refine ⟨d, N, d1, fun i h1 h2 => ⟨fun di => ⟨del _ i h1 h2 rfl di, hM i ⟨h1, h2, di⟩⟩, ?_⟩⟩
    rintro ⟨⟨j, rfl⟩, hiN⟩
    obtain ⟨m, hm'⟩ := del _ N n1 n2 rfl n3
    have hjm : j ≤ m := by
      by_contra hc'
      have : d * m < d * j := mul_lt_mul_of_pos_left (not_le.1 hc') d1
      omega
    have hl : ((m - j).toNat : ℤ) = m - j := Int.toNat_of_nonneg (by omega)
    have e : d * (((m - j).toNat : ℕ) : ℤ) = N - d * j := by rw [hl, hm']; ring
    have := vniz (m - j).toNat (by omega)
    rwa [e, show N - (N - d * j) = d * j by ring] at this
  · refine ⟨h + 1, 0, by omega, fun i h1 h2 => ⟨fun di => ?_, ?_⟩⟩
    · rcases eq_or_lt_of_le h1 with e | hi
      · subst e; exact ⟨dvd_zero _, le_rfl⟩
      · exact absurd ⟨i, hi, h2, di⟩ hD
    · rintro ⟨-, hi⟩
      have : i = 0 := by omega
      subst this; exact d0

/-- **Угол без потерь.** Пусть на глубину `2h` от угла `(a, c)` нет потерь ни на свободных строках, ни на свободных
столбцах, и сам угол накрыт разностью. Тогда свободные столбцы и строки стоят одинаково, а те из них, что накрыты у угла
разностями, на глубине до `h` это ровно кратные одного `d`, не большие `N`. Посторонних сумм может быть сколько угодно. -/
theorem ugol (E F U V : Finset ℤ) (a c h : ℤ) (hh : 0 ≤ h) (ha : a ∈ E) (hc : c ∈ F) (hv : c - a ∈ V)
    (hstr : ∀ y ∈ F, c ≤ y → y ≤ c + 2 * h → ∀ x, a ≤ x → x ≤ a + 2 * h → otkl E U V y x = 0)
    (hstolb : ∀ x ∈ E, a ≤ x → x ≤ a + 2 * h → ∀ y, c ≤ y → y ≤ c + 2 * h →
      ind U (x + y) + ind V (y - x) - ind F y = 0) :
    (∀ i, 0 ≤ i → i ≤ 2 * h → (a + i ∈ E ↔ c + i ∈ F)) ∧
      ∃ d N, 0 < d ∧ ∀ i, 0 ≤ i → i ≤ h → ((a + i ∈ E ∧ a + i + c ∉ U) ↔ (d ∣ i ∧ i ≤ N)) := by
  have raz : ∀ (A : Finset ℤ) (x y z : ℤ), ind U (x + y) + ind V (y - x) - ind A z = 0 →
      ((x + y ∈ U ∨ y - x ∈ V) ↔ z ∈ A) ∧ ¬ (x + y ∈ U ∧ y - x ∈ V) := by
    intro A x y z e
    rcases ind01 U (x + y) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases ind01 V (y - x) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rcases ind01 A z with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
      first
      | (exfalso; omega)
      | simp [h1, h2, h3]
  have := ugol_otstupy (fun i => a + i ∈ E) (fun i => c + i ∈ F) (fun i => a + i + c ∈ U) (fun i => c + i - a ∈ V)
    h hh (by simpa using ha) (by simpa using hc) (by simpa using hv)
    (fun y h1 h2 hy x h3 h4 => by
      have := raz E (a + x) (c + y) (a + x) (hstr _ hy (by omega) (by omega) _ (by omega) (by omega))
      rwa [show a + x + (c + y) = a + (x + y) + c by ring, show c + y - (a + x) = c + (y - x) - a by ring] at this)
    (fun x h1 h2 hx y h3 h4 => by
      have := raz F (a + x) (c + y) (c + y) (hstolb _ hx (by omega) (by omega) _ (by omega) (by omega))
      rwa [show a + x + (c + y) = a + (x + y) + c by ring, show c + y - (a + x) = c + (y - x) - a by ring] at this)
  exact this

end Granica.Porog

#print axioms Granica.Porog.dve_stroki
#print axioms Granica.Porog.granitsy
#print axioms Granica.Porog.okno
#print axioms Granica.Porog.ugol
