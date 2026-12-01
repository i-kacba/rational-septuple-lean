import Mathlib.Tactic

namespace FourMarkTorsion6

/-- On this plane the second edge forces the quartic to be a square class. -/
theorem edge_identity {r k s : ℚ} (plane : k*(r-1) = 4*r^3+r-1)
    (edge : s^2*(r-1)^2*k = (r-1)^2*k+2*r-1) :
    s^2*((r-1)*(4*r^3+r-1)) = (r*(2*r-1))^2 := by
  calc
    _ = s^2*(r-1)^2*k := by rw [← plane]; ring
    _ = _ := edge
    _ = _ := by linear_combination (r-1)*plane

/-- The only arithmetic hypothesis is the list of finite abscissae of the rank-zero target. -/
theorem no_ordinary {r k s : ℚ} (hr : r ≠ 0) (hm : r-1 ≠ 0) (ht : 2*r-1 ≠ 0)
    (plane : k*(r-1) = 4*r^3+r-1) (edge : s^2*(r-1)^2*k = (r-1)^2*k+2*r-1)
    (torsion_abscissae : ∀ X Y : ℚ, Y^2 = X^3+13*X^2+48*X+64 →
      X=0 ∨ X= -4 ∨ X= -8) : False := by
  have f := edge_identity plane edge
  have hs : s ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at f
    exact (pow_ne_zero 2 (mul_ne_zero hr ht)) f.symm
  let X := 4/(r-1)
  let Y := 4*(r*(2*r-1))/(s*(r-1)^2)
  have hx : X^3+13*X^2+48*X+64 = 16*((r-1)*(4*r^3+r-1))/(r-1)^4 := by
    dsimp [X]; field_simp [hm]; ring
  have he : Y^2 = X^3+13*X^2+48*X+64 := by
    rw [hx]
    dsimp [Y]
    rw [div_pow, mul_pow, ← f]
    field_simp [hm,hs] <;> ring
  rcases torsion_abscissae X Y he with h | h | h <;> dsimp [X] at h <;> field_simp [hm] at h
  · norm_num at h
  · apply hr; linarith
  · apply ht; linarith

end FourMarkTorsion6
