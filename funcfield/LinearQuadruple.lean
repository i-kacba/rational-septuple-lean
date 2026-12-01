import Mathlib

/-!
Core of funcfield/REPORT.md §2.3 (tuples of degree-1 rational functions with a common pole).
For linear polynomials x_i = α_i (t + γ_i), the polynomial x_i x_j + 1 is a square iff its discriminant
vanishes, i.e. α_i α_j (γ_i - γ_j)^2 = 4.  Four such polynomials cannot exist (characteristic 0):
with P = (γ₁-γ₂)(γ₃-γ₄), Q = (γ₁-γ₃)(γ₂-γ₄), R = (γ₁-γ₄)(γ₂-γ₃) one has P - Q + R = 0, while the six
conditions force P² = Q² = R² ≠ 0, and ±s ± s ± s ≠ 0.
-/

namespace FuncField.LinearQuadruple

/-- No four pairs `(αᵢ, γᵢ)` satisfy `αᵢ αⱼ (γᵢ - γⱼ)^2 = 4` for all `i < j`. -/
theorem no_four {F : Type*} [Field F] [CharZero F] {a b c d u v w z : F}
    (h12 : a * b * (u - v) ^ 2 = 4) (h13 : a * c * (u - w) ^ 2 = 4) (h14 : a * d * (u - z) ^ 2 = 4)
    (h23 : b * c * (v - w) ^ 2 = 4) (h24 : b * d * (v - z) ^ 2 = 4) (h34 : c * d * (w - z) ^ 2 = 4) :
    False := by
  set P := (u - v) * (w - z) with hP
  set Q := (u - w) * (v - z) with hQ
  set R := (u - z) * (v - w) with hR
  have hid : P - Q + R = 0 := by simp only [hP, hQ, hR]; ring
  have habcd : a * b * c * d ≠ 0 := by
    intro h0
    have : a * b * (u - v) ^ 2 * (c * d * (w - z) ^ 2) = 16 := by rw [h12, h34]; norm_num
    have : a * b * c * d * ((u - v) ^ 2 * (w - z) ^ 2) = 16 := by linear_combination this
    rw [h0, zero_mul] at this; norm_num at this
  have eP : a * b * c * d * P ^ 2 = 16 := by
    have : a * b * (u - v) ^ 2 * (c * d * (w - z) ^ 2) = 16 := by rw [h12, h34]; norm_num
    simp only [hP]; linear_combination this
  have eQ : a * b * c * d * Q ^ 2 = 16 := by
    have : a * c * (u - w) ^ 2 * (b * d * (v - z) ^ 2) = 16 := by rw [h13, h24]; norm_num
    simp only [hQ]; linear_combination this
  have eR : a * b * c * d * R ^ 2 = 16 := by
    have : a * d * (u - z) ^ 2 * (b * c * (v - w) ^ 2) = 16 := by rw [h14, h23]; norm_num
    simp only [hR]; linear_combination this
  have hPQ : (P - Q) * (P + Q) = 0 := by
    have : a * b * c * d * ((P - Q) * (P + Q)) = 0 := by linear_combination eP - eQ
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h habcd
    · exact h
  have hRQ : (R - Q) * (R + Q) = 0 := by
    have : a * b * c * d * ((R - Q) * (R + Q)) = 0 := by linear_combination eR - eQ
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h habcd
    · exact h
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0] at eQ; norm_num at eQ
  rcases mul_eq_zero.mp hPQ with h1 | h1 <;> rcases mul_eq_zero.mp hRQ with h2 | h2
  · -- P = Q, R = Q
    exact hQ0 (by linear_combination hid - h1 - h2)
  · -- P = Q, R = -Q
    exact hQ0 (by linear_combination -hid + h1 + h2)
  · -- P = -Q, R = Q
    exact hQ0 (by linear_combination -hid + h1 + h2)
  · -- P = -Q, R = -Q : then -3Q = 0
    have h3 : (3 : F) * Q = 0 := by linear_combination -hid + h1 + h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h (by norm_num)
    · exact hQ0 h

end FuncField.LinearQuadruple
