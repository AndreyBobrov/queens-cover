import Granica.Porog.Osnova3

/-! # Леммы 19 и 20 в точке -/

namespace Granica.Porog

private theorem ind_01 (S : Finset ℤ) (x : ℤ) : ind S x = 0 ∨ ind S x = 1 := by
  unfold ind; split <;> simp

private theorem ind_v {S : Finset ℤ} {x : ℤ} (h : x ∈ S) : ind S x = 1 := by simp [ind, h]
private theorem ind_n {S : Finset ℤ} {x : ℤ} (h : x ∉ S) : ind S x = 0 := by simp [ind, h]

theorem tri_stroki : TriStroki := by
  intro A S D p q r x hx h0 h1 h2 h3
  have e1 : x - (q - p) + q = x + p := by ring
  have e2 : p - (x - (q - p)) = q - x := by ring
  simp only [razn, otkl, ind_v hx, e1, e2] at *
  rcases ind_01 S (x + p) with h | h <;> rcases ind_01 D (p - x) with h' | h' <;> omega

theorem trojka_uv : TrojkaUV := by
  intro A S D p u v x hx h0 hm hp
  have a1 : x - u + (p + u) = x + p := by ring
  have a2 : p - (x - u) = p + u - x := by ring
  have a3 : x - (u + v) + (p + u + v) = x + p := by ring
  have a4 : p - (x - (u + v)) = p + u + v - x := by ring
  have a5 : x - (u + v) + (p + v) = x - u + p := by ring
  have a6 : x + u + (p + v) = x + (p + u + v) := by ring
  have a7 : p - (x + u) = p - x - u := by ring
  have a8 : x + (p + u) = x + u + p := by ring
  constructor
  · intro hs g1 g2 g3
    simp only [razn, otkl, ind_v hx, ind_v hs, a1, a2, a3, a4, a5] at *
    rcases ind_01 A (x - u) with h | h <;> omega
  · intro hs g1 g2 g3
    simp only [razn, otkl, ind_v hx, ind_n hs, a6, a7, a8] at *
    rcases ind_01 A (x + u) with h | h <;> omega

#print axioms tri_stroki
#print axioms trojka_uv

end Granica.Porog
