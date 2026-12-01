import Mathlib

namespace ExceptionalCharts

def quad (a b c d : ℚ) := (a+b+c+d)^2-4*(1+(a*b+a*c+a*d+b*c+b*d+c*d)+a*b*c*d)
def F (x y : ℚ) := x^2*(1+2*y-y^2-x^2)

/-- One regular fourth gives the signed root for its outgoing coordinate. -/
theorem cycle_step (t h a A b x : ℚ) (hh : h^2=1+t^2) (h0 : h ≠ 0)
    (hm : a+A=t*(1-a*A)) (hx : h^2*x^2=1+t*a) (hq : quad t a A b=0) :
    let y := (2+t*b-t^2*(a*A))/(2*h^2)
    h^2*y^2=1+t*b ∧ F x y=1/h^2 := by
  let p := a*A
  have hs : a+A=t*(1-p) := hm
  have hQ : (t+(a+A)+b)^2-4*(1+t*(a+A)+t*b+p+(a+A)*b+t*p*b)=0 := by
    convert hq using 1 <;> dsimp [quad,p] <;> ring
  rw [hs] at hQ
  let y := (2+t*b-t^2*p)/(2*h^2)
  have hy : 2*h^2*y=2+t*b-t^2*p := by dsimp [y]; field_simp
  have square : h^2*y^2=1+t*b := by
    apply (mul_left_cancel₀ (a := 4*h^2) (by positivity))
    calc 4*h^2*(h^2*y^2) = (2*h^2*y)^2 := by ring
         _ = (2+t*b-t^2*p)^2 := by rw [hy]
         _ = 4*h^2*(1+t*b) := by rw [hh]; linear_combination t^2*hQ
  refine ⟨square, (eq_div_iff (pow_ne_zero _ h0)).2 ?_⟩
  change F x y * h^2 = 1
  have B : h^2*(1+2*y-y^2-x^2)=1+t*A := by
    linear_combination hh+hy-square-hx-t*hm
  have prod : (1+t*a)*(1+t*A)=h^2 := by linear_combination t*hm-hh
  apply (mul_left_cancel₀ (a := h^2) (pow_ne_zero _ h0))
  calc h^2*(F x y*h^2) = (h^2*x^2)*(h^2*(1+2*y-y^2-x^2)) := by dsimp [F]; ring
       _ = _ := by rw [hx,B,prod]; ring

def rot (t x : ℚ) := (x-t)/(1+t*x)

theorem rot_spoke (t x h : ℚ) (hh : h^2=1+t^2) (hx : 1+t*x ≠ 0) :
    IsSquare (1+rot t 0*rot t x) ↔ IsSquare (1+t*x) := by
  have h0 : h ≠ 0 := by intro H; rw [H] at hh; nlinarith [sq_nonneg t]
  have E : 1+rot t 0*rot t x = h^2/(1+t*x) := by
    dsimp [rot]; field_simp [hx]; linarith [hh]
  rw [E]
  constructor
  · intro H; have hhx := (IsSquare.sq h).div H; simpa [h0,hx] using hhx
  · exact fun H => (IsSquare.sq h).div H

theorem rot_pair (t x y h : ℚ) (hh : h^2=1+t^2) (hx : 1+t*x ≠ 0) (hy : 1+t*y ≠ 0)
    (sx : IsSquare (1+t*x)) (sy : IsSquare (1+t*y)) (sxy : IsSquare (1+x*y)) :
    IsSquare (1+rot t x*rot t y) := by
  have E : 1+rot t x*rot t y = h^2*(1+x*y)/((1+t*x)*(1+t*y)) := by
    dsimp [rot]; rw [hh]; apply (eq_div_iff (mul_ne_zero hx hy)).2
    rw [add_mul,one_mul,div_mul_div_comm,div_mul_cancel₀ _ (mul_ne_zero hx hy)]; ring
  rw [E]; exact ((IsSquare.sq h).mul sxy).div (sx.mul sy)

end ExceptionalCharts
