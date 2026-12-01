import Mathlib

/-! A smooth (3,3) model of the common genus-four quotient. -/
namespace Trigonal568

set_option maxHeartbeats 0

def plane (x y : ℚ) : ℚ :=
  (4*x^2*(x - 1)^2)*y^5 +
  (-2*(x - 1)^2*(2*x^2 + 2*x - 1))*y^4 +
  (x^2*(8*x^3 - 9*x^2 + 4*x - 2))*y^3 +
  (-x^2*(8*x^3 + 3*x^2 - 10*x + 2))*y^2 +
  (x^3*(5*x - 2))*y^1 +
  (-x^4)

def pencil (x y : ℚ) : ℚ :=
  (4*x^2*(x - 1)*(2*x - 1)^2)*y^4 +
  (-2*(2*x - 1)*(6*x^4 + 7*x^3 - 17*x^2 + 7*x - 1))*y^3 +
  (9*x^5 + 39*x^4 - 10*x^3 - 56*x^2 + 36*x - 6)*y^2 +
  (-x^5 - 10*x^4 - 16*x^3 + 4*x^2 + 18*x - 6)*y^1 +
  (x^4 + 2*x^3 + 2*x^2 - 2)

def adjA (x y : ℚ) : ℚ :=
  (2*x*(2*x - 1))*y^2 +
  (-x*(2*x + 1))*y^1 +
  (x*(x + 1))

def adjL (x y : ℚ) : ℚ :=
  (8*x*(x + 1)*(2*x - 1))*y^2 +
  (-4*x^2*(x + 5))*y^1 +
  (4*x*(x + 2))

def adjM (x y : ℚ) : ℚ :=
  (8*(2*x - 1)*(x^2 - 5*x + 1))*y^2 +
  (-4*(5*x^3 - 4*x^2 - 12*x + 4))*y^1 +
  (4*(x^3 - 2*x - 2))

def multiplier (x y : ℚ) : ℚ :=
  1024 * ((x))^3 * ((2*(2*x - 1))*y^2 +
  (-2*x - 1)*y^1 +
  (x + 1))^1 * ((8*(2*x - 1)^3*(4*x^5 - 9*x^4 - x^3 + 8*x^2 - 5*x + 1))*y^6 +
  (-4*(2*x - 1)^2*(32*x^6 + 3*x^5 - 138*x^4 + 93*x^3 + 20*x^2 - 34*x + 8))*y^5 +
  (2*(2*x - 1)*(88*x^7 + 207*x^6 - 369*x^5 - 446*x^4 + 691*x^3 - 199*x^2 - 44*x + 20))*y^4 +
  (-x*(112*x^7 + 513*x^6 + 92*x^5 - 1603*x^4 - 174*x^3 + 1932*x^2 - 1164*x + 208))*y^3 +
  (17*x^8 + 124*x^7 + 248*x^6 - 66*x^5 - 690*x^4 - 40*x^3 + 640*x^2 - 312*x + 40)*y^2 +
  (-x^8 - 10*x^7 - 36*x^6 - 61*x^5 + 14*x^4 + 160*x^3 + 36*x^2 - 120*x + 32)*y^1 +
  (2*(x^5 + 3*x^4 + x^3 - 7*x^2 - 4*x + 4)))^1

def canonical (k l d : ℚ) : ℚ :=
  3*k^3*l^2*d^1 + 84*k^3*l^1*d^2 + 576*k^3*l^0*d^3 + 1*k^2*l^3*d^1 + 4*k^2*l^2*d^2 + -576*k^2*l^1*d^3 + -6016*k^2*l^0*d^4 + -4*k^1*l^3*d^2 + -80*k^1*l^2*d^3 + 1024*k^1*l^1*d^4 + 20480*k^1*l^0*d^5 + -1024*k^0*l^1*d^5 + -24576*k^0*l^0*d^6

theorem pencil_map {x y : ℚ} (hy : y≠0) (hx : x+1≠0) (hf : plane x y=0) :
    pencil (x*(y+1)/(y*(x+1))) y=0 := by
  have eqn : (y*(x+1))^5 * pencil (x*(y+1)/(y*(x+1))) y = -y*(y+1)^3*plane x y := by
    unfold plane pencil
    field_simp
    ring
  rw [hf,mul_zero] at eqn
  exact (mul_eq_zero.mp eqn).resolve_left (pow_ne_zero _ (mul_ne_zero hy hx))


theorem canonical_identity (x y : ℚ) :
    canonical (adjL x y) (adjM x y) (adjA x y) = pencil x y * multiplier x y := by
  unfold canonical adjL adjM adjA pencil multiplier
  ring

theorem five_points : canonical (-8) (-16) 1=0 ∧ canonical 0 (-24) 1=0 ∧
    canonical 4 (-8) 1=0 ∧ canonical 4 (-4) 1=0 ∧ canonical 6 (-12) 1=0 := by
  norm_num [canonical]

end Trigonal568
