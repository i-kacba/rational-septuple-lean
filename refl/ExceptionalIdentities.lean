import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Polynomial witnesses for mirror marks, rotations and weak regular fifths. -/
namespace ExceptionalIdentities

theorem refl_spoke (t x X h : ℚ) (hx : x+X=t*(1-x*X)) (hh : h^2=1+t^2) :
    IsSquare ((1+t*x)*(1+t*X)) := ⟨h,by linear_combination t*hx-hh⟩

theorem refl_parallel (t x X y Y h : ℚ) (hx : x+X=t*(1-x*X))
    (hy : y+Y=t*(1-y*Y)) (hh : h^2=1+t^2) :
    IsSquare ((1+x*y)*(1+X*Y)*(1+t*x)*(1+t*y)) := by
  have e₁ : X*(1+t*x)=t-x := by linear_combination hx
  have e₂ : Y*(1+t*y)=t-y := by linear_combination hy
  refine ⟨h*(1+x*y),?_⟩
  calc _ = (1+x*y)*((1+t*x)*(1+t*y)+(X*(1+t*x))*(Y*(1+t*y))) := by ring
       _ = _ := by rw [e₁,e₂]; linear_combination -(1+x*y)^2*hh

theorem refl_cross (t x X y Y : ℚ) (hx : x+X=t*(1-x*X)) (hy : y+Y=t*(1-y*Y)) :
    IsSquare ((1+x*Y)*(1+X*y)*(1+t*x)*(1+t*y)) := by
  have e₁ : (1+X*y)*(1+t*x)=1+t*(x+y)-x*y := by linear_combination y*hx
  have e₂ : (1+x*Y)*(1+t*y)=1+t*(x+y)-x*y := by linear_combination x*hy
  refine ⟨1+t*(x+y)-x*y,?_⟩
  calc _ = ((1+X*y)*(1+t*x))*((1+x*Y)*(1+t*y)) := by ring
       _ = _ := by rw [e₁,e₂]

theorem rotation (t x y : ℚ) (hx : 1+t*x ≠ 0) (hy : 1+t*y ≠ 0) :
    1+(x-t)/(1+t*x)*((y-t)/(1+t*y))=(1+t^2)*(1+x*y)/((1+t*x)*(1+t*y)) := by
  apply (eq_div_iff (mul_ne_zero hx hy)).2
  rw [add_mul,one_mul,div_mul_div_comm,div_mul_cancel₀ _ (mul_ne_zero hx hy)]; ring

theorem rotation_cycle (t a b c d : ℚ) (ha : 1+t*a ≠ 0) (hb : 1+t*b ≠ 0)
    (hc : 1+t*c ≠ 0) (hd : 1+t*d ≠ 0) :
    let m := fun x : ℚ => (x-t)/(1+t*x)
    let P := (1+a*b)*(1+b*c)*(1+c*d)*(1+d*a)
    IsSquare ((1+m a*m b)*(1+m b*m c)*(1+m c*m d)*(1+m d*m a)) ↔ IsSquare P := by
  dsimp only
  rw [rotation _ _ _ ha hb,rotation _ _ _ hb hc,rotation _ _ _ hc hd,rotation _ _ _ hd ha]
  let v := (1+t^2)^2/((1+t*a)*(1+t*b)*(1+t*c)*(1+t*d))
  have hv : v ≠ 0 := div_ne_zero (pow_ne_zero _ (by positivity)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)
  have eqn : (1+t^2)*(1+a*b)/((1+t*a)*(1+t*b))*((1+t^2)*(1+b*c)/((1+t*b)*(1+t*c)))*
       ((1+t^2)*(1+c*d)/((1+t*c)*(1+t*d)))*((1+t^2)*(1+d*a)/((1+t*d)*(1+t*a))) =
       ((1+a*b)*(1+b*c)*(1+c*d)*(1+d*a))*v^2 := by dsimp [v]; field_simp [ha,hb,hc,hd]
  rw [eqn]
  constructor
  · intro h; simpa [hv] using h.div (IsSquare.sq v)
  · exact fun h => h.mul (IsSquare.sq v)

theorem fifth_factor (a b c d z : ℚ) :
    let L := 1-a*b*c*d
    let N := (a+b+c+d)*(1+a*b*c*d)+2*(a*b*c+a*b*d+a*c*d+b*c*d)
    let R4 := (a+b+c+d)^2-4*(1+(a*b+a*c+a*d+b*c+b*d+c*d)+a*b*c*d)
    let R5 := (a+b+c+d+z-a*b*c*d*z)^2-4*(1+(a*b+a*c+a*d+b*c+b*d+c*d)+(a+b+c+d)*z+
      a*b*c*d+(a*b*c+a*b*d+a*c*d+b*c*d)*z)
    R5-R4=z*(L^2*z-2*N) := by dsimp only; ring

end ExceptionalIdentities
