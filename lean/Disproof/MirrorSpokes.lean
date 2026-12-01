import Mathlib

namespace MirrorSpokes

/-- Either orientation of the multiplicity-eight line gives the same elliptic curve. -/
theorem linear_fibre {u v y r : ℚ} (hs : u+v=1+2*y-y^2) (hL : r^2=u*v)
    (hl : u=y ∨ v=y)
    (coords : ∀ X Y : ℚ, Y^2=X^3+X^2-X → X = -1 ∨ X=0 ∨ X=1) :
    y = -1 ∨ y=0 ∨ y=1 := by
  have h : r^2=(-y)^3+(-y)^2-(-y) := by
    rcases hl with h | h
    · subst u; linear_combination hL+y*hs
    · subst v; linear_combination hL+y*hs
  rcases coords _ _ h with h | h | h <;> grind

/-- A paired R4 conic in the signed square root of L forces a zero edge. -/
theorem vanishing_mate_bond {L v t a A : ℚ} (hv : v ≠ 0) (ht : t ≠ 0)
    (hLt : L*(1+t^2)=1) (ha : v=L*(1+t*a)) (hA : L/v=L*(1+t*A))
    (hc : L+v^2-2*v=0) : 1+a*A=0 := by
  have L0 : L ≠ 0 := by intro h; rw [h] at hLt; norm_num at hLt
  have e : L=L*(1+t*A)*v := (div_eq_iff hv).mp hA
  have f : v+L*(1+t*A)=2 := by apply mul_right_cancel₀ hv; linear_combination hc-e
  rw [ha] at e f
  have h : L*t^2*(1+a*A)=0 := by
    have prod : L*(1+t*A)*(1+t*a)=1 := by
      apply mul_left_cancel₀ L0; linear_combination -e
    linear_combination prod - f + hLt
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero L0 (pow_ne_zero _ ht))


def paired612 (x v : ℚ) := x^4+2*x^3+(-5*v+1)*x^2+(4*v^2-6*v)*x-4*v^3+8*v^2-v
def paired613 (x v : ℚ) := 4*x^4-4*v*x^3+(-v^3+5*v^2-8*v)*x^2+(-2*v^3+6*v^2)*x-v^3+v^2

/-- PARI gives rank zero and order-seven torsion, with affine abscissae 0 and ±8. -/
theorem paired612_no_lift {x v : ℚ} (hm : -1 < x) (hp : x < 1) (hv : 0 < v)
    (tors : ∀ X Y : ℚ, Y^2=X^3+9*X^2-16*X+64 → X=0 ∨ X= -8 ∨ X=8) :
    paired612 x v ≠ 0 := by
  intro h
  let t := v/(x+1)
  have ht : 0 < t := div_pos hv (by linarith)
  have h0 : x+1 ≠ 0 := by linarith
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hq : x^2+(-4*t^3+4*t^2-5*t)*x-4*t^3+8*t^2-t=0 := by
    dsimp [t]; field_simp [h0]; unfold paired612 at h; linear_combination (x+1)*h
  have half : t ≠ 1/2 := by
    intro he; rw [he] at hq; norm_num at hq; nlinarith [sq_pos_of_pos (sub_pos.mpr hp)]
  let b := -4*t^3+4*t^2-5*t
  have hd : (2*x+b)^2=(2*t-1)^2*t*(4*t^3-4*t^2+9*t+4) := by
    dsimp [b]; linear_combination 4*hq
  let Y := 4*(2*x+b)/((2*t-1)*t^2)
  have he : Y^2 = (4/t)^3+9*(4/t)^2-16*(4/t)+64 := by
    have hh : 2*t-1 ≠ 0 := by intro e; apply half; linarith
    dsimp [Y]; field_simp [ht0,hh]; linear_combination 16*hd
  have hX : 0 < 4/t := by positivity
  rcases tors _ _ he with hx | hx | hx
  · linarith
  · linarith
  · apply half; field_simp [ht0] at hx; linarith

theorem paired613_no_lift {x v : ℚ} (hm : -1 < x) (hp : x < 1) (hx : x ≠ 0) (hv : 0 < v)
    (tors : ∀ X Y : ℚ, Y^2=X^3+9*X^2-16*X+64 → X=0 ∨ X= -8 ∨ X=8) :
    paired613 x v ≠ 0 := by
  intro h
  apply paired612_no_lift hm hp (div_pos (sq_pos_of_ne_zero hx) hv) tors
  unfold paired612; field_simp [ne_of_gt hv]; unfold paired613 at h
  linear_combination -x^2*h

end MirrorSpokes
