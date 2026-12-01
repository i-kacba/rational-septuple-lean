import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-!
Fact 1: a rational Diophantine tuple contains at most one "zero pair" `{a, -1/a}`
(a pair whose product plus one is `0`). Two zero pairs `{a, -1/a}`, `{b, -1/b}` with
`a ≠ b`, `a * b ≠ -1` would force `a * b` and `-(a * b)` to have the same sign as squares.
-/

namespace Septuple

/-- The four cross conditions between two zero pairs `{a, -1/a}` and `{b, -1/b}` are inconsistent. -/
theorem no_two_zero_pairs {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a * b ≠ -1)
    (h1 : IsSquare (a * b + 1)) (h2 : IsSquare (a * (-1 / b) + 1))
    (h3 : IsSquare ((-1 / a) * b + 1)) (h4 : IsSquare ((-1 / a) * (-1 / b) + 1)) : False := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h4
  obtain ⟨u, hu⟩ := h2
  obtain ⟨v, hv⟩ := h3
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  -- from h1 and h4: a*b + 1 = t^2 * (a*b), and a*b + 1 ≠ 0, hence a*b > 0
  have e1 : a * b + 1 = t * t * (a * b) := by
    have : (-1 / a) * (-1 / b) + 1 = 1 / (a * b) + 1 := by field_simp
    rw [this] at ht
    field_simp at ht
    linarith
  have hpos : 0 < a * b := by
    rcases lt_or_gt_of_ne hab0 with hneg | hpos
    · exfalso
      have hs0 : s * s ≠ 0 := by
        intro h0
        apply hab'
        linarith
      have : t * t * (a * b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg t) hneg.le
      have : s * s ≤ 0 := by linarith
      have : s * s = 0 := le_antisymm this (mul_self_nonneg s)
      exact hs0 this
    · exact hpos
  -- from h2 and h3: their product is -(a-b)^2/(a*b) < 0, but it is a product of squares
  have key : (a * (-1 / b) + 1) * ((-1 / a) * b + 1) = -((a - b) ^ 2) / (a * b) := by
    field_simp
    ring
  have hnonneg : 0 ≤ (a * (-1 / b) + 1) * ((-1 / a) * b + 1) := by
    rw [hu, hv]
    exact mul_nonneg (mul_self_nonneg u) (mul_self_nonneg v)
  have hneg : -((a - b) ^ 2) / (a * b) < 0 := by
    apply div_neg_of_neg_of_pos _ hpos
    have : 0 < (a - b) ^ 2 := by
      have : a - b ≠ 0 := sub_ne_zero.mpr hab
      positivity
    linarith
  rw [key] at hnonneg
  linarith

end Septuple
