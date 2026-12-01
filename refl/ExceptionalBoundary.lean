import Mathlib

namespace ExceptionalBoundary

theorem spoke (a d t : ℚ) (hd : 1+d*t ≠ 0) :
    1+t*(a*(1+(d+a/4)*t)/(1+d*t)^2)=((1+(d+a/2)*t)/(1+d*t))^2 := by
  rw [div_pow]; apply (eq_div_iff (pow_ne_zero 2 hd)).2
  rw [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 hd)]; ring

theorem affine_discriminant (a b : ℚ) :
    (a*b^2/4+b*a^2/4)^2-4*(a^2*b^2/16)*(1+a*b) = a^2*b^2*((a-b)^2-4)/16 := by ring

/-- Highest coefficient has been normalized to `d*e`. The cubic and linear coefficients
of the squared quadratic numerator constrain the sum of the two pole parameters. -/
theorem quadratic_pair (a b d e r B : ℚ) (hd : d≠0) (he : e≠0) (hr : r≠1)
    (h0 : r^2=1+a*b) (h3 : 2*(d*e)*B=2*(d*e)*(d+e))
    (h1 : 2*r*B=2*(d+e)+a*b*(d+e+(a+b)/4)) :
    (1-r)*(d+e)=(1+r)*(a+b)/4 := by
  have hB := mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℚ)≠0) (mul_ne_zero hd he)) h3
  rw [hB] at h1
  apply (mul_left_cancel₀ (a := r-1) (sub_ne_zero.mpr hr))
  linear_combination h1 - (d+e+(a+b)/4)*h0

def quint (a b c d z : ℚ) : ℚ :=
  (a+b+c+d+z-a*b*c*d*z)^2 - 4*(1+(a*b+a*c+a*d+b*c+b*d+c*d)+(a+b+c+d)*z +
  a*b*c*d+(a*b*c+a*b*d+a*c*d+b*c*d)*z)

theorem two_orbit_fifth (t a A b B z : ℚ) (ha : a+A=t*(1-a*A)) (hb : b+B=t*(1-b*B)) :
  quint a A b B z=((1-(a*A)*(b*B))*z-t*(2+a*A+b*B))^2-4*(1+t^2)*(1+a*A)*(1+b*B) := by
  have E : quint a A b B z = ((a+A)+(b+B)+z-(a*A)*(b*B)*z)^2-4*(1+(a*A+b*B+(a+A)*(b+B))+((a+A)+(b+B))*z+(a*A)*(b*B)+((a*A)*(b+B)+(b*B)*(a+A))*z) := by dsimp [quint]; ring
  rw [E,ha,hb]; ring

end ExceptionalBoundary
