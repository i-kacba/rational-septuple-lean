import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! The single matching square for the product scale of a signed sextuple. -/

namespace SignedScale

def J (a b c : ℚ) := 1+a*b+b*c+c*a
def N (a b c : ℚ) := a+b+c+a*b*c

theorem identities (a b c : ℚ) :
    (J a b c)^2 - (N a b c)^2 = (1-a^2)*(1-b^2)*(1-c^2) ∧
    J a b c - N a b c*a = (1-a^2)*(1+b*c) ∧
    J a b c*(1+a*b) - N a b c*(a+b) = (1-a^2)*(1-b^2) := by
  unfold J N
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem square_quotient {x j : ℚ} (hx : IsSquare x) (hx0 : x ≠ 0) (hj : j ≠ 0) :
    IsSquare (x/j) ↔ IsSquare j := by
  constructor
  · intro hh
    have h : x/(x/j) = j := by field_simp
    rw [← h]
    exact hx.div hh
  · exact fun hh => hx.div hh

/-- By permutation these account for the three singleton and three plus-pair scale tests. -/
theorem signed_matching (a b c : ℚ) (hj : J a b c ≠ 0)
    (ha : IsSquare (1-a^2)) (hb : IsSquare (1-b^2)) (hbc : IsSquare (1+b*c))
    (ha0 : 1-a^2 ≠ 0) (hb0 : 1-b^2 ≠ 0) (hbc0 : 1+b*c ≠ 0) :
    let l := -(N a b c)/(J a b c)
    (IsSquare (1+l*a) ↔ IsSquare (J a b c)) ∧
    (IsSquare (1+a*b+l*(a+b)) ↔ IsSquare (J a b c)) := by
  dsimp only
  obtain ⟨_, hs, hp⟩ := identities a b c
  have h₁ : 1 + -(N a b c)/(J a b c)*a = ((1-a^2)*(1+b*c))/(J a b c) := by
    field_simp
    linear_combination hs
  have h₂ : 1+a*b + -(N a b c)/(J a b c)*(a+b) = ((1-a^2)*(1-b^2))/(J a b c) := by
    field_simp
    linear_combination hp
  rw [h₁, h₂]
  exact ⟨square_quotient (ha.mul hbc) (mul_ne_zero ha0 hbc0) hj,
    square_quotient (ha.mul hb) (mul_ne_zero ha0 hb0) hj⟩

end SignedScale
