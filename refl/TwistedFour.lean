import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Rational identities for extensions of four half-angle labels. -/

namespace TwistedFour

theorem neighbour_cubic (a b c x : ℚ) :
    (-a*b*c*x+a*b)*(-a*b*c*x+a*c)*(-a*b*c*x+b*c) =
      (a*b*c)^2*(1-a*x)*(1-b*x)*(1-c*x) := by ring

theorem fixed_match (a b x r : ℚ) (hr : r*(1-a*b)=a-b) :
    1-a*(b+x)+b*x=(1-a*b)*(1-r*x) := by linear_combination x*hr

theorem moving_match (a b x r : ℚ) (hr : r*(1+a*b)=a+b) :
    1+a*b-x*(a+b)=(1+a*b)*(1-r*x) := by linear_combination x*hr

theorem rectangle_constant (a b c : ℚ) (hc : c*(1+a*b)=a+b) :
    (1-a*(b+c)+b*c)*(1+a*b)=(1-a^2)*(1+b^2) := by
  linear_combination (b-a)*hc

theorem regular_bonds (a b s r d : ℚ) (hs : s^2=1-a^2) (hr : r^2=1-b^2)
    (hd : d*(1-(a*b)^2)=2*s*r) :
    (1+a*d)*(1-(a*b)^2)=(s+a*r)^2 ∧
    (1-a*d)*(1-(a*b)^2)=(s-a*r)^2 ∧
    (1+b*d)*(1-(a*b)^2)=(r+b*s)^2 ∧
    (1-b*d)*(1-(a*b)^2)=(r-b*s)^2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination a*hd-hs-a^2*hr
  · linear_combination -a*hd-hs-a^2*hr
  · linear_combination b*hd-hr-b^2*hs
  · linear_combination -b*hd-hr-b^2*hs

theorem regular_matching (a b c d : ℚ) (hc : c*(1+a*b)=a+b) :
    1+a*b-a*d-b*d=(1+a*b)*(1-c*d) := by linear_combination d*hc

theorem two_sines (a b s r : ℚ) (hs : s^2=1-a^2) (hr : r^2=1-b^2) :
    (a+b)^2+(s*r)^2=(1+a*b)^2 ∧ (a-b)^2+(s*r)^2=(1-a*b)^2 := by
  constructor <;> linear_combination r^2*hs+(1-a^2)*hr

theorem angle_quotient (c k m v : ℚ) (h : c^2+k^2=1) (hv : v*c=k) :
    c^2*(1+v^2)=1 ∧ 1-(m*k)^2=c^2*(1+(1-m^2)*v^2) ∧
    1-c*m*k=c^2*(1-m*v+v^2) := by
  have hk : (v*c)^2=k^2 := by rw [hv]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h+hk
  · linear_combination -h+(m^2-1)*hk
  · linear_combination -h-hk+c*m*hv

theorem mate_edge (x y z q : ℚ) (hq : q*(1-y)=z-y) :
    (1-y)*(z-x*q)=z*(1-x-y)+x*y := by linear_combination -x*hq

theorem same_orbit (u z w : ℚ) (hw : w*(1-u)=z-u) :
    (1-u)*(z-u*w)=u^2-2*z*u+z := by linear_combination -u*hw

theorem translated_chord (u v w z d : ℚ) (h : u*v*w=d^2-z) :
    (z-u*v)*w=z*(w+1)-d^2 := by linear_combination -h

theorem twist_maps (d x w m r e : ℚ) (hw : w^2=d) (hm : m^2*d=2*x)
    (hr : r^2=1-x^2) (he : e^2=1-d^2) :
    (w*e)^2=(-d)^3-(-d) ∧ (2*m*w*r)^2=(-2*x)^3-4*(-2*x) := by
  constructor
  · linear_combination e^2*hw+d*he
  · linear_combination 4*m^2*r^2*hw+4*r^2*hm+8*x*hr

theorem swapped_sines (x y d : ℚ) (hs : x+y=d) (hf : y*(1+x)=1-x) :
    (x-y)^2=d^2+4*d-4 := by
  linear_combination (x+y+d+4)*hs-4*hf

theorem swapped_angle (u : ℚ) :
    (u^2-1)^2+4*(u^2-1)*(1+u^2)-4*(1+u^2)^2=u^4-10*u^2-7 := by ring

end TwistedFour
