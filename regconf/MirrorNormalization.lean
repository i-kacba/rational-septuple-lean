import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MirrorNormalization

theorem mate_spoke (t L a A : ℚ) (hL : L * (1+t^2) = 1)
    (ha : 1+t*a ≠ 0) (hm : a+A = t*(1-a*A)) :
    L*(1+t*A) = L/(L*(1+t*a)) := by
  have L0 : L ≠ 0 := by
    intro h
    simp [h] at hL
  have hprod : (1+t*a)*(1+t*A) = 1+t^2 := by
    linear_combination t * hm
  apply (eq_div_iff (mul_ne_zero L0 ha)).2
  calc
    L*(1+t*A)*(L*(1+t*a)) = L*L*((1+t*a)*(1+t*A)) := by ring
    _ = L := by rw [hprod, mul_assoc, hL, mul_one]

theorem axis_square_classes (t h : ℚ) (h0 : h ≠ 0)
    (hh : h^2 = 1+t^2) :
    (1/h)^2 = 1/h^2 ∧ (t/h)^2 = 1-1/h^2 := by
  constructor
  · ring
  · field_simp [h0]
    linarith

theorem scale_quad (s e1 e2 e4 : ℚ) :
    s^2*(s*e1)^2 - 4*(s^4+s^2*(s^2*e2)+s^4*e4)
      = s^4*(e1^2-4*(1+e2+e4)) := by
  ring

theorem scale_quint (s e1 e2 e4 e5 : ℚ) :
    ((s^2)^2*(s*e1) - s^5*e5)^2
      - 4*(s^2)^3*(s^4+s^2*(s^2*e2)+s^4*e4)
      = s^10*((e1-e5)^2-4*(1+e2+e4)) := by
  ring

theorem pair_radicand (t L b B : ℚ) (hL : L*(1+t^2)=1)
    (hm : b+B=t*(1-b*B)) :
    (1-L)*(1+b*B) = 2-L*(1+t*b)-L*(1+t*B) := by
  linear_combination (1-b*B)*hL + L*t*hm

theorem paired_quad (t p q : ℚ) :
    (t*(1-p)+t*(1-q))^2 - 4*(1+p+q+t*(1-p)*t*(1-q)+p*q)
      = t^2*(p-q)^2 - 4*(1+p)*(1+q) := by
  ring

theorem paired_ratio (l s t : ℚ) :
    (1-l^2)*(s-t)^2 - 4*l^2*s*t
      = ((1-l)*s-(1+l)*t)*((1+l)*s-(1-l)*t) := by
  ring

end MirrorNormalization
