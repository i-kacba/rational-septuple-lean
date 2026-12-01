import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-!
# Real-place obstructions (facts 5, 10 and the refl agent's pole argument)

* `mul_abs_le_one_of_neg`: if `y < 0` and `x y + 1` is a square then `x · |y| ≤ 1`.
* `mixed_sign`: in a rational Diophantine tuple, either every entry is `≤ 1` or every entry is
  `≥ -1`; i.e. in a mixed-sign tuple all entries of one sign lie in `[-1, 1]` (fact 5).
* `zero_pair_between`: an element compatible with both members of a zero pair `{a, b}`
  (`a b = -1`, `b < 0 < a`) lies in `[b, a]`, strictly inside unless it is `a` or `b`.
* `pole_not_compatible`: for the zero pair `a, b` with `a + b = 2τ`, `a b = -1`, the pole
  `y = -1/τ` of the reflection is compatible with at most one of `a, b`, because
  `(1 + a y)(1 + b y) = -1 - 1/τ² < 0`.
-/

namespace Septuple

open DiophantineTuple

/-- A negative entry `y` and any compatible entry `x` satisfy `x · |y| ≤ 1`. -/
theorem mul_abs_le_one_of_neg {x y : ℚ} (hy : y < 0) (h : IsSquare (x * y + 1)) :
    x * |y| ≤ 1 := by
  rw [abs_of_neg hy]
  have := h.nonneg
  linarith

/-- **Fact 5, real place.** In a rational Diophantine tuple all entries are `≤ 1` or all entries
are `≥ -1`: the entries of one sign of a mixed-sign tuple lie in `[-1, 1]`. -/
theorem mixed_sign {t : Finset ℚ} (ht : IsRationalDiophantineTuple t) :
    (∀ x ∈ t, x ≤ 1) ∨ (∀ y ∈ t, -1 ≤ y) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hx1⟩, ⟨y, hy, hy1⟩⟩ := hcon
  have hxy : x ≠ y := by
    intro h
    rw [h] at hx1
    linarith
  have := (ht.2 x hx y hy hxy).nonneg
  nlinarith

/-- **Zero pair.** If `a b = -1` with `a > 0` and `y` is compatible with both `a` and `b`, then
`b ≤ y ≤ a`; if moreover `y ∉ {a, b}`, then `b < y < a`. -/
theorem zero_pair_between {a b y : ℚ} (ha : 0 < a) (hab : a * b = -1)
    (h₁ : IsSquare (a * y + 1)) (h₂ : IsSquare (b * y + 1)) :
    b ≤ y ∧ y ≤ a ∧ (y ≠ a → y ≠ b → b < y ∧ y < a) := by
  have hb : b = -1 / a := by
    field_simp
    linarith
  have hb0 : b < 0 := by
    rw [hb]
    exact div_neg_of_neg_of_pos (by norm_num) ha
  have n₁ := h₁.nonneg
  have n₂ := h₂.nonneg
  have hby : b ≤ y := by
    rw [hb, div_le_iff₀ ha]
    linarith
  have hya : y ≤ a := by nlinarith
  refine ⟨hby, hya, fun hya' hyb' => ⟨lt_of_le_of_ne hby (Ne.symm hyb'), lt_of_le_of_ne hya hya'⟩⟩

/-- **Pole of the reflection.** For the zero pair `a, b` (`a + b = 2τ`, `a b = -1`, `τ ≠ 0`),
the pole `y = -1/τ` cannot be compatible with both `a` and `b`. -/
theorem pole_not_compatible {a b τ : ℚ} (hτ : τ ≠ 0) (hsum : a + b = 2 * τ) (hab : a * b = -1)
    (h₁ : IsSquare (a * (-1 / τ) + 1)) (h₂ : IsSquare (b * (-1 / τ) + 1)) : False := by
  have key : (a * (-1 / τ) + 1) * (b * (-1 / τ) + 1) = -1 - 1 / τ ^ 2 := by
    field_simp
    linear_combination (-τ) * hsum + hab
  have hnn : 0 ≤ (a * (-1 / τ) + 1) * (b * (-1 / τ) + 1) := mul_nonneg h₁.nonneg h₂.nonneg
  rw [key] at hnn
  have : 0 < 1 / τ ^ 2 := by positivity
  linarith

end Septuple
