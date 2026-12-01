import Septuple.TorsionMidpoint

namespace ExceptionalZero

def G (a : ℚ) : Prop := IsSquare (2*(1+a^2))

theorem reciprocal (u : ℚ) (hu : u≠0) : G (1/u) ↔ G u := by
  unfold G
  have E : 2*(1+(1/u)^2)=2*(1+u^2)/u^2 := by field_simp [hu]; ring
  rw [E]; constructor
  · intro H; simpa [hu] using H.mul (IsSquare.sq u)
  · exact fun H => H.div (IsSquare.sq u)

theorem reciprocal_cross (a u : ℚ) (hu : u≠0) :
    let v := 1/u
    (G a ∧ G u ∧ G (a*u) ∧ G v ∧ G (a*v) ∧ G (a*u*v) ∧ G (u/v)) ↔
    (G a ∧ G u ∧ G (a*u) ∧ G (a/u) ∧ G (u^2)) := by
  dsimp only
  have h1 : a*u*(1/u)=a := by field_simp
  have h2 : u/(1/u)=u^2 := by field_simp
  rw [h1,h2,reciprocal _ hu]; rw [mul_one_div]; tauto

theorem reciprocal_collision (u : ℚ) (hu : u ≠ 0) (hg : G (u^2)) : u^2=1 := by
  obtain ⟨w, hw⟩ := hg
  apply TorsionSpec.twice_sq_quartic hu
  exact ⟨w/2, by nlinarith only [hw]⟩

end ExceptionalZero
