import Disproof.RegularFourLinks

/-! The spanning hexagon of paper 164, §2. Distinct nonzero rational entries suffice. -/
namespace RegularFourHexagon

open FourLocalGeometry (quad)

private def first (u x U X p r : ℚ) := 3*x-2*u-X+2*U+4*p*r
private def second (u x U X p s t : ℚ) := 3*u-2*x-U+2*X+4*p*s*t

private theorem remainder {u x U X p r s t : ℚ} (h : x=u*r)
    (e : first u x U X p r=0) (f : second u x U X p s t=0)
    (a : U = -p*(r+s+t)) (b : X = -p*(r*s+r*t+s*t)) :
    p*((7*(r+s+t)-4*(r*s+r*t+s*t)-12)*r+
       (12*r*s*t+4*(r+s+t)-7*(r*s+r*t+s*t)))=0 := by
  unfold first at e
  unfold second at f
  linear_combination (2*r-3)*e+(3*r-2)*f+5*h-(r-4)*a-(4*r-1)*b

private theorem nonsplit (r s t : ℚ)
    (a : 11*(r+s+t) = 28+16*(r*s*t))
    (b : 11*(r*s+r*t+s*t) = 16+28*(r*s*t)) : False := by
  let T := r*s*t
  have I : ((r-s)*(r-t)*(s-t))^2 = (r+s+t)^2*(r*s+r*t+s*t)^2
      -4*(r*s+r*t+s*t)^3-4*(r+s+t)^3*T-27*T^2+18*(r+s+t)*(r*s+r*t+s*t)*T := by
    dsimp [T]; ring
  have A : r+s+t=(28+16*T)/11 := by dsimp [T]; linarith only [a]
  have B : r*s+r*t+s*t=(16+28*T)/11 := by dsimp [T]; linarith only [b]
  rw [A,B] at I
  have pos : 0<64*T^2-7*T+64 := by nlinarith [sq_nonneg (128*T-7)]
  apply (by decide +kernel : ¬ IsSquare (5:ℚ))
  refine ⟨121*((r-s)*(r-t)*(s-t))/(64*T^2-7*T+64),?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (ne_of_gt pos) (ne_of_gt pos))]
  linear_combination -14641*I

/-- Among six entries, the complementary pairs of six regular fours cannot form a
spanning six-cycle. The three opposite pairs are (a,x), (b,y), (c,z). -/
theorem no_hexagon {a b c x y z : ℚ} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (A : quad b c x y=0) (B : quad b c x z=0)
    (C : quad a c x y=0) (D : quad a c y z=0)
    (E : quad a b x z=0) (F : quad a b y z=0) : False := by
  let r := x/a
  let s := y/b
  let t := z/c
  obtain ⟨hx,hy,hz⟩ : x=a*r ∧ y=b*s ∧ z=c*t := by
    dsimp [r,s,t]; exact ⟨by field_simp, by field_simp, by field_simp⟩
  let p := a*b*c
  let U := a+b+c
  let X := x+y+z
  have nz : p≠0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have f1 : first a x U X p r=0 := by
    have H := RegularFourLinks.other_fourths (p:=b) (q:=c) (x:=x) hyz
      (by unfold quad at A ⊢; linear_combination A)
      (by unfold quad at B ⊢; linear_combination B)
    dsimp [first,p,U,X] at ⊢
    simp only [hx,hy,hz] at H ⊢
    linear_combination -H
  have f2 : first b y U X p s=0 := by
    have H := RegularFourLinks.other_fourths (p:=a) (q:=c) (x:=y) hxz
      (by unfold quad at C ⊢; linear_combination C)
      (by unfold quad at D ⊢; linear_combination D)
    dsimp [first,p,U,X] at ⊢
    simp only [hx,hy,hz] at H ⊢
    linear_combination -H
  have f3 : first c z U X p t=0 := by
    have H := RegularFourLinks.other_fourths (p:=a) (q:=b) (x:=z) hxy
      (by unfold quad at E ⊢; linear_combination E)
      (by unfold quad at F ⊢; linear_combination F)
    dsimp [first,p,U,X] at ⊢
    simp only [hx,hy,hz] at H ⊢
    linear_combination -H
  have s1 : second a x U X p s t=0 := by
    have H := RegularFourLinks.other_fourths (p:=y) (q:=z) (x:=a) hbc
      (by unfold quad at F ⊢; linear_combination F)
      (by unfold quad at D ⊢; linear_combination D)
    dsimp [second,p,U,X] at ⊢
    simp only [hx,hy,hz] at H ⊢
    linear_combination -H
  have s2 : second b y U X p r t=0 := by
    have H := RegularFourLinks.other_fourths (p:=x) (q:=z) (x:=b) hac
      (by unfold quad at E ⊢; linear_combination E)
      (by unfold quad at B ⊢; linear_combination B)
    dsimp [second,p,U,X] at ⊢
    simp only [hx,hy,hz] at H ⊢
    linear_combination -H
  have s3 : second c z U X p r s=0 := by
    have H := RegularFourLinks.other_fourths (p:=x) (q:=y) (x:=c) hab
      (by unfold quad at C ⊢; linear_combination C)
      (by unfold quad at A ⊢; linear_combination A)
    dsimp [second,p,U,X] at ⊢
    simp only [hx,hy,hz] at H ⊢
    linear_combination -H
  have u : U= -p*(r+s+t) := by
    unfold first at f1 f2 f3
    dsimp [U,X] at *
    linear_combination (f1+f2+f3)/4
  have v : X= -p*(r*s+r*t+s*t) := by
    unfold second at s1 s2 s3
    dsimp [U,X] at *
    linear_combination (s1+s2+s3)/4
  have rs : r≠s := by
    intro eq
    unfold first at f1 f2
    unfold second at s1 s2
    rw [eq] at f1 s2
    exact hab (by linarith only [f1,f2,s1,s2])
  have hr := (mul_eq_zero.mp (remainder hx f1 s1 u v)).resolve_left nz
  have hs := (mul_eq_zero.mp (remainder hy f2 s2 (by linear_combination u)
    (by linear_combination v))).resolve_left nz
  have lhs := (mul_eq_zero.mp (show (r-s)*(7*(r+s+t)-4*(r*s+r*t+s*t)-12)=0 by
    linear_combination hr-hs)).resolve_left (sub_ne_zero.mpr rs)
  have rhs : 12*r*s*t+4*(r+s+t)-7*(r*s+r*t+s*t)=0 := by linear_combination hr-r*lhs
  exact nonsplit r s t (by linear_combination (7*lhs-4*rhs)/3)
    (by linear_combination (4*lhs-7*rhs)/3)

end RegularFourHexagon
