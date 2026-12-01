import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Generic algebra behind regconf's fixed-product projection and its inverse
(`regconf/REPORT.md`, "Lean statements", common-fifth Piezas surface): the scaled
regular-quintuple polynomial `B_(V',z)`, the second root of the monic fifth quadratic, the norm
root `E = -R0/R1`, and the closure step through the resultant of two quadratics. The specific
division `R = T(E)g(E) + R0 + R1 E` for `P = 341/100`, `Q = 320/121`, and the PARI factor and
genus claims, are not formalized here. -/

namespace Septuple.ChartIDecoder

/-- regconf's `R5 = (σ₁ - σ₅)² - 4(1 + σ₂ + σ₄)` on five entries (as in `C0Census`). -/
def R5 (a b c d e : ℚ) : ℚ :=
  ((a + b + c + d + e) - a * b * c * d * e) ^ 2 -
    4 * (1 + (a * b + a * c + a * d + a * e + b * c + b * d + b * e + c * d + c * e + d * e) +
      (a * b * c * d + a * b * c * e + a * b * d * e + a * c * d * e + b * c * d * e))

/-- `B_(V',z)(T)` for `V' = (v₁, v₂, v₃, v₄)`. -/
def Bz (v₁ v₂ v₃ v₄ z T : ℚ) : ℚ :=
  z * ((v₁ + v₂ + v₃ + v₄) + (1 - z ^ 2 * (v₁ * v₂ * v₃ * v₄)) * T) ^ 2 -
    4 * (1 + z * (v₁ * v₂ + v₁ * v₃ + v₁ * v₄ + v₂ * v₃ + v₂ * v₄ + v₃ * v₄) +
      z ^ 2 * (v₁ * v₂ * v₃ * v₄) +
      (z * (v₁ + v₂ + v₃ + v₄) +
        z ^ 2 * (v₁ * v₂ * v₃ + v₁ * v₂ * v₄ + v₁ * v₃ * v₄ + v₂ * v₃ * v₄)) * T)

/-- With `a² = z`, `B_(V',z)(T)` is `R5` on the five entries `a·(V', T)`. -/
theorem bz_eq_R5 {a z v₁ v₂ v₃ v₄ T : ℚ} (ha : a ^ 2 = z) :
    Bz v₁ v₂ v₃ v₄ z T = R5 (a * v₁) (a * v₂) (a * v₃) (a * v₄) (a * T) := by
  subst ha
  unfold Bz R5
  ring

/-- `B_(V',z)` is quadratic in `T` with leading coefficient `z(1 - z²σ₄)²`; for the main board
`V = (1, u/z, Q/u, P/z)` this is `z(1 - PQ)²`. -/
theorem bz_quadratic (v₁ v₂ v₃ v₄ z T : ℚ) :
    Bz v₁ v₂ v₃ v₄ z T = z * (1 - z ^ 2 * (v₁ * v₂ * v₃ * v₄)) ^ 2 * T ^ 2 +
      (2 * z * (v₁ + v₂ + v₃ + v₄) * (1 - z ^ 2 * (v₁ * v₂ * v₃ * v₄)) -
        4 * (z * (v₁ + v₂ + v₃ + v₄) +
          z ^ 2 * (v₁ * v₂ * v₃ + v₁ * v₂ * v₄ + v₁ * v₃ * v₄ + v₂ * v₃ * v₄))) * T +
      (z * (v₁ + v₂ + v₃ + v₄) ^ 2 -
        4 * (1 + z * (v₁ * v₂ + v₁ * v₃ + v₁ * v₄ + v₂ * v₃ + v₂ * v₄ + v₃ * v₄) +
          z ^ 2 * (v₁ * v₂ * v₃ * v₄))) := by
  unfold Bz
  ring

theorem main_board_leading {u z P Q : ℚ} (hu : u ≠ 0) (hz : z ≠ 0) :
    z * (1 - z ^ 2 * (1 * (u / z) * (Q / u) * (P / z))) ^ 2 = z * (1 - P * Q) ^ 2 := by
  field_simp

/-- The second root of the monic quadratic `g(E) = E² + βE + γ`. -/
theorem second_root {β γ E : ℚ} (h : E ^ 2 + β * E + γ = 0) :
    (-β - E) ^ 2 + β * (-β - E) + γ = 0 := by
  linear_combination h

/-- The norm root: if `R1 ≠ 0` and `R0² - βR0R1 + γR1² = 0`, then `E = -R0/R1` solves `g(E) = 0`
and kills the remainder `R0 + R1 E` (so `R = T(E)g(E) + R0 + R1 E` vanishes there). -/
theorem norm_root {β γ R0 R1 : ℚ} (h1 : R1 ≠ 0) (hN : R0 ^ 2 - β * R0 * R1 + γ * R1 ^ 2 = 0) :
    (-R0 / R1) ^ 2 + β * (-R0 / R1) + γ = 0 ∧ R0 + R1 * (-R0 / R1) = 0 := by
  constructor
  · field_simp
    linear_combination hN
  · field_simp
    ring

/-- Closure inverse: with `L_c = AY - BX ≠ 0` and `W = -N_c/L_c`, the two quadratics take the
values `A R/L_c²` and `X R/L_c²`, `R = N_c² - L_c H_c`. -/
theorem closure_inverse {A B C X Y Z : ℚ} (hL : A * Y - B * X ≠ 0) :
    A * (-(A * Z - C * X) / (A * Y - B * X)) ^ 2 + B * (-(A * Z - C * X) / (A * Y - B * X)) + C =
        A * ((A * Z - C * X) ^ 2 - (A * Y - B * X) * (B * Z - C * Y)) / (A * Y - B * X) ^ 2 ∧
      X * (-(A * Z - C * X) / (A * Y - B * X)) ^ 2 + Y * (-(A * Z - C * X) / (A * Y - B * X)) +
          Z =
        X * ((A * Z - C * X) ^ 2 - (A * Y - B * X) * (B * Z - C * Y)) / (A * Y - B * X) ^ 2 := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = A * Y - B * X := ⟨_, rfl⟩
  rw [← hLdef] at hL ⊢
  constructor
  · field_simp
    subst hLdef
    ring
  · field_simp
    subst hLdef
    ring

/-- Conversely a common root `W` of the two quadratics forces `R = N_c² - L_c H_c = 0` (the
Sylvester resultant, with cofactors from the adjugate). -/
theorem closure_resultant {A B C X Y Z W : ℚ} (h₁ : A * W ^ 2 + B * W + C = 0)
    (h₂ : X * W ^ 2 + Y * W + Z = 0) :
    (A * Z - C * X) ^ 2 - (A * Y - B * X) * (B * Z - C * Y) = 0 := by
  linear_combination (A * W * X * Y - A * X * Z + A * Y ^ 2 - B * W * X ^ 2 - B * X * Y +
      C * X ^ 2) * h₁ +
    (-A ^ 2 * W * Y + A ^ 2 * Z + A * B * W * X - A * B * Y - A * C * X + B ^ 2 * X) * h₂

end Septuple.ChartIDecoder
