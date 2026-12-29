import Granica.Net11vmeste

/-!
# Вид 11: отражение строк и равенство β = ±α
-/

namespace Granica

open Finset

section
variable {k : ℕ} {Q : Finset Kletka} {α β : ℤ}

/-! ## Отражение строк -/

theorem Vid11.otrazitY (h : Vid11 k Q α β) : Vid11 k (Q.image (fun q => (q.1, -q.2))) α (-β) := by
  have inj : Function.Injective (fun q : Kletka => (q.1, -q.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (by omega)
  have hi : (Q.image (fun q => (q.1, -q.2))).val = Q.val.map (fun q => (q.1, -q.2)) :=
    image_val_of_injOn inj.injOn
  refine ⟨⟨?_, ?_, ?_⟩, h.modA, by rw [abs_neg]; exact h.modB, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, h.rasst.chislo]
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
    have := h.rasst.doska r hr
    exact ⟨this.1, by dsimp only; rw [abs_neg]; exact this.2⟩
  · intro x y hx hy
    obtain ⟨q, hq, hl⟩ := h.rasst.nakryto x (-y) hx (by rwa [abs_neg])
    refine ⟨(q.1, -q.2), mem_image_of_mem _ hq, ?_⟩
    dsimp only; omega
  · rw [hi, Multiset.map_map]; exact h.stolb
  · rw [hi, Multiset.map_map]
    have e1 : Q.val.map (Prod.snd ∘ fun q : Kletka => (q.1, -q.2)) = (Q.val.map Prod.snd).map (fun z => -z) := by
      rw [Multiset.map_map]; rfl
    have e2 : (nech k).val.map (fun z => -z) = (nech k).val := by
      have : (nech k).image (fun z => -z) = nech k := by
        ext z; simp only [mem_image, mem_nech]
        constructor
        · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨by omega, by rwa [abs_neg]⟩
        · rintro ⟨h1, h2⟩; exact ⟨-z, ⟨by omega, by rwa [abs_neg]⟩, by ring⟩
      conv_rhs => rw [← this]
      exact (image_val_of_injOn (fun x _ y _ hxy => by simpa using hxy)).symm
    rw [e1, h.strok, Multiset.map_add, e2, Multiset.map_singleton]

set_option maxHeartbeats 800000 in
/-- При трёх и четырёх лишних β = ±α. -/
theorem Vmeste.pm {a a' b b' : ℕ} {X X' Y Y' : Finset ℤ} {E G : Multiset ℤ} (hk : 587 ≤ k)
    (V : Vmeste k Q α β a a' b b' X X' Y Y' E G) : β = α ∨ β = -α := by
  have he := (V.net_vmeste hk).imp And.left And.left
  obtain ⟨δ0, δ1, C⟩ := V.chisla hk
  have m0 := C.m0
  have m1 := C.m1
  have r1 := C.r1
  have r2 := C.r2
  have key : ∀ {h x x' : ℕ}, h = 0 → (x = 2 → h = 0 → β = α) → (x' = 2 → h = 0 → β = -α) →
      x = 2 ∨ x' = 2 → β = α ∨ β = -α := by
    intro h x x' h0 f g hx
    rcases hx with e | e
    · exact Or.inl (f e h0)
    · exact Or.inr (g e h0)
  rcases propuski_chislo V.K0 with ⟨rfl, rfl, e0⟩ |
      ⟨D0, _, S0, _, h0, _, e2, _, _, _, c5, c6, c1, c2, _, _, c3, c4⟩ <;>
    rcases propuski_chislo V.K1 with ⟨rfl, rfl, f0⟩ |
      ⟨D1, _, S1, _, h1, _, f2, _, _, _, d5, d6, d1, d2, _, _, d3, d4⟩
  · simp only [card_empty] at r1 r2; omega
  · simp only [card_empty] at r1 r2
    exact key (h := h1) (by clear d3 d4; omega) (fun e => (d3 e).2.2) (fun e => (d4 e).2.2)
      (by clear d3 d4; omega)
  · simp only [card_empty] at r1 r2
    exact key (h := h0) (by clear c3 c4; omega) (fun e => (c3 e).2.2) (fun e => (c4 e).2.2)
      (by clear c3 c4; omega)
  · by_cases hh : h0 = 0 ∧ (X.card = 2 ∨ X'.card = 2)
    · exact key hh.1 (fun e => (c3 e).2.2) (fun e => (c4 e).2.2) hh.2
    · exact key (h := h1) (by clear c3 c4 d3 d4; omega) (fun e => (d3 e).2.2) (fun e => (d4 e).2.2)
        (by clear c3 c4 d3 d4; omega)

/-- Собрать `Vmeste` из `Vid11`. -/
theorem Vid11.vmeste (h : Vid11 k Q α β) (ha : α % 2 = 0) (hb : β % 2 = 0) (hq : (α, β) ∈ Q) :
    ∃ a a' b b' X X' Y Y' E G, Vmeste k Q α β a a' b b' X X' Y Y' E G := by
  obtain ⟨a, a', X, X', b, b', Y, Y', K0, K1, E, G, hE, hG, nE, nG, eg, sE, sG, sq⟩ := h.chetnye_vmeste ha hb hq
  exact ⟨a, a', b, b', X, X', Y, Y', E, G, h, ha, hb, hq, K0, K1, hE, hG, nE, nG, eg, sE, sG, sq⟩

end

end Granica
