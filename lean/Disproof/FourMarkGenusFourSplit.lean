import Mathlib.Tactic

/-! The two genus-two models from the involution of the canonical genus-four curve. -/
namespace FourMarkGenusFourSplit

def U (x : ℚ) := 6*x^3-18*x^2+15*x-4
def V (x : ℚ) := -8*x^3+28*x^2-30*x+9
def W (x : ℚ) := 2*x^3-6*x^2+5*x-1
def F (x : ℚ) := 16*x^6-160*x^5+592*x^4-1048*x^3+936*x^2-400*x+65
def G (t : ℚ) := 4*t^6+56*t^5+204*t^4+172*t^3+56*t^2-24*t+1

def quad (x y z w : ℚ) := -4*x^2+10*x*y-5*y^2+z^2+4*z*w-w^2
def cub (x y z w : ℚ) := -44*x^3+94*x^2*y-15*x*y^2-45*y^3+
  x*(161*z^2-156*z*w+39*w^2)+y*(-71*z^2+216*z*w-29*w^2)

theorem involution (x y z w : ℚ) :
    quad x y (-z) (-w)=quad x y z w ∧ cub x y (-z) (-w)=cub x y z w := by
  constructor <;> simp only [quad, cub] <;> ring

/-- Eliminate the squared scale d² in the chart b≠0, d≠0. -/
theorem degree_two_quotient {x z d : ℚ} (hq : quad x 1 (z*d) d=0)
    (hc : cub x 1 (z*d) d=0) :
    U x*z^2+V x*z+W x=0 := by
  unfold quad at hq
  unfold cub at hc
  unfold U V W
  linear_combination ((z^2+4*z-1)*hc-(161*x*z^2-156*x*z+39*x-71*z^2+216*z-29)*hq)/100

theorem discriminant {x z : ℚ} (h : U x*z^2+V x*z+W x=0) :
    (2*U x*z+V x)^2=F x := by
  unfold U V W F at *
  linear_combination 4*(6*x^3-18*x^2+15*x-4)*h

theorem conic_param (t : ℚ) :
    let A := t^2+1
    let B := 1-2*t
    (A+t*B)^2=A^2+A*B-B^2 := by dsimp only; ring

theorem conjugate_scales (d e : ℚ) : (d+e)^2=d^2+e^2+2*(d*e) := by ring

/-- Homogeneous form of the Prym sextic, after parametrizing the norm conic. -/
theorem prym_sextic (t : ℚ) :
    let A := t^2+1
    let B := 1-2*t
    let K := A+t*B
    (2*A-B)*(20*A^3-80*A^2*B+102*A*B^2-37*B^3)+
      4*K*(6*A^3-18*A^2*B+15*A*B^2-4*B^3)=(2*t+1)^2*G t := by
  dsimp only
  unfold G
  ring

end FourMarkGenusFourSplit
