import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-!
# Facts from the `honest/` track

* `estar_shift_b`, `estar_shift_c`, `estar_point`: Dujella's quadruple curve
  `E* : t² = s (s + (b-a)(d-c)) (s + (c-a)(d-b))`. If `e` extends `{a,b,c,d}` (all `xe+1`
  squares, `ae+1 ≠ 0`), then `s = (de+1)(b-a)(c-a)/(ae+1)` is the abscissa of a rational point
  of `E*`. This is the basis of the extension search `qext.py`.
* `estar_inverse`: `e` is recovered from `s` linearly.
* `order4_identity`: the polynomial identity behind
  `2S' = (-ab, 0) ⟺ 1/r² = 1/s² + 1/t²` (order-four case, rStation papers 21/40).
* `diag_numerator`, `diag_numerator_at_e2`: the order-four diagonal function
  `X·x(T+A) + α²` with `A = (e₁,0)`, `α² = -e₁e₂e₃`.
* `dkp_quadruple_fifth_extension`: the quadruple
  `{11825/2016, 51200/693, 9163/92160, 497/990}` has the extension `40014926235/38308421536`.
-/

namespace HonestFacts

theorem estar_shift_b (a b c d e : ℚ) (hae : a * e + 1 ≠ 0) :
    (d * e + 1) * (b - a) * (c - a) / (a * e + 1) + (b - a) * (d - c)
      = (b - a) * (d - a) * (c * e + 1) / (a * e + 1) := by
  rw [div_add' _ _ _ hae]
  congr 1
  ring

theorem estar_shift_c (a b c d e : ℚ) (hae : a * e + 1 ≠ 0) :
    (d * e + 1) * (b - a) * (c - a) / (a * e + 1) + (c - a) * (d - b)
      = (c - a) * (d - a) * (b * e + 1) / (a * e + 1) := by
  rw [div_add' _ _ _ hae]
  congr 1
  ring

/-- If `e` extends the quadruple `{a,b,c,d}`, then `s = (de+1)(b-a)(c-a)/(ae+1)` gives a rational
point on `t² = s(s+(b-a)(d-c))(s+(c-a)(d-b))`. -/
theorem estar_point (a b c d e : ℚ) (hae : a * e + 1 ≠ 0)
    (h1 : IsSquare (a * e + 1)) (h2 : IsSquare (b * e + 1)) (h3 : IsSquare (c * e + 1))
    (h4 : IsSquare (d * e + 1)) :
    IsSquare ((d * e + 1) * (b - a) * (c - a) / (a * e + 1)
      * ((d * e + 1) * (b - a) * (c - a) / (a * e + 1) + (b - a) * (d - c))
      * ((d * e + 1) * (b - a) * (c - a) / (a * e + 1) + (c - a) * (d - b))) := by
  rw [estar_shift_b a b c d e hae, estar_shift_c a b c d e hae]
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  obtain ⟨w, hw⟩ := h3
  obtain ⟨z, hz⟩ := h4
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hae (by simpa using hu)
  refine ⟨z * v * w * (b - a) * (c - a) * (d - a) / (u * u * u), ?_⟩
  rw [hu, hv, hw, hz]
  have huu : u * u ≠ 0 := mul_ne_zero hu0 hu0
  field_simp

/-- Inverse map: from the abscissa `s` back to the extension `e`. -/
theorem estar_inverse (a b c d e s : ℚ) (hae : a * e + 1 ≠ 0)
    (hs : s = (d * e + 1) * ((b - a) * (c - a)) / (a * e + 1))
    (hden : a * s - d * ((b - a) * (c - a)) ≠ 0) :
    e = ((b - a) * (c - a) - s) / (a * s - d * ((b - a) * (c - a))) := by
  rw [eq_div_iff hden]
  have hS : s * (a * e + 1) = (d * e + 1) * ((b - a) * (c - a)) := by
    rw [hs]; exact div_mul_cancel₀ _ hae
  linear_combination hS

/-- The order-four identity: with `λ = (s²t²+r²t²+r²s²)/(2rst)`,
`λ² - s² - t² = (r²(s²+t²) - s²t²)² / (2rst)²`. -/
theorem order4_identity (r s t : ℚ) :
    (s ^ 2 * t ^ 2 + r ^ 2 * t ^ 2 + r ^ 2 * s ^ 2) ^ 2 - 4 * r ^ 2 * s ^ 2 * t ^ 2 * (s ^ 2 + t ^ 2)
      = (r ^ 2 * (s ^ 2 + t ^ 2) - s ^ 2 * t ^ 2) ^ 2 := by
  ring

/-- Order-four diagonal: `X·(e₁ + (e₁-e₂)(e₁-e₃)/(X-e₁)) - e₁e₂e₃ = N(X)/(X-e₁)`. -/
theorem diag_numerator (X e1 e2 e3 : ℚ) (hX : X - e1 ≠ 0) :
    X * (e1 + (e1 - e2) * (e1 - e3) / (X - e1)) - e1 * e2 * e3
      = (e1 * X ^ 2 + (e2 * e3 - e1 * e2 - e1 * e3 - e1 * e2 * e3) * X + e1 ^ 2 * e2 * e3)
        / (X - e1) := by
  field_simp
  ring

theorem diag_numerator_at_e2 (e1 e2 e3 : ℚ) :
    e1 * e2 ^ 2 + (e2 * e3 - e1 * e2 - e1 * e3 - e1 * e2 * e3) * e2 + e1 ^ 2 * e2 * e3
      = e2 * e3 * (e1 - 1) * (e1 - e2) := by
  ring

/-- A fifth extension of DKP's quadruple that extends to sextuples in three ways. -/
theorem dkp_quadruple_fifth_extension :
    IsSquare ((40014926235 / 38308421536 : ℚ) * (11825 / 2016) + 1) ∧
    IsSquare ((40014926235 / 38308421536 : ℚ) * (51200 / 693) + 1) ∧
    IsSquare ((40014926235 / 38308421536 : ℚ) * (9163 / 92160) + 1) ∧
    IsSquare ((40014926235 / 38308421536 : ℚ) * (497 / 990) + 1) := by
  refine ⟨⟨2357893 / 883232, by norm_num⟩, ⟨2684389 / 303611, by norm_num⟩,
    ⟨1060529 / 1009408, by norm_num⟩, ⟨428407 / 346984, by norm_num⟩⟩

end HonestFacts
