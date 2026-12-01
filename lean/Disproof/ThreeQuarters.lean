import Disproof.RankZeroModels
import Disproof.GlobalProducts
import Disproof.RegularFourLinks

/-! No four distinct members of a rational Diophantine tuple have product 3/4. -/
namespace ThreeQuarters
open DescentIsogeny

private theorem roots {x y : ℚ} (h : Curve (-2) (-3) x y) : x=0 ∨ x= -1 ∨ x=3 := by
  by_cases hn : x=0
  · exact .inl hn
  let z := (x^2-2*x-3)/x
  let v := y*(x^2+3)/x^2
  have E : Curve 4 16 z v := by
    have H := image h hn
    norm_num at H; simpa [z,v,sub_eq_add_neg] using H
  have Q : Curve 1 1 (z/4) (v/8) := by unfold Curve at E ⊢; linear_combination E/64
  have z0 : z/4=0 := by
    by_contra n
    have := RankZeroModels.curve48 _ _ n Q
    simp [DescentSmall.Good] at this
  have Z : z=0 := by linarith
  have F := (div_eq_zero_iff.mp Z).resolve_right hn
  have := mul_eq_zero.mp (show (x+1)*(x-3)=0 by linear_combination F)
  grind

theorem complementary {t u : ℚ} (ht : IsSquare (1+t)) (hu : IsSquare (1+u)) (m : t*u=3/4) :
    t= -1 ∨ t= -3/4 := by
  obtain ⟨Y,h⟩ := DioDisproof.complementary_product_point (t:=t) (u:=u) (by rwa [add_comm]) (by rwa [add_comm])
  rw [m] at h
  have P : Curve (-2) (-3) (4*t+3) (8*Y) := by unfold Curve; linear_combination 64*h
  rcases roots P with e|e|e
  · right; linarith
  · left; linarith
  · have ht0 : t=0 := by linarith
    norm_num [ht0] at m

theorem no_quad {a b c d : ℚ} (hb : b≠c) (hc : c≠d) (hd : b≠d)
    (bonds : ∀ t∈[a*b,a*c,a*d,b*c,b*d,c*d], IsSquare (1+t))
    (h : a*b*c*d=3/4) : False := by
  have ha : a≠0 := by intro e; norm_num [e] at h
  have B := complementary (bonds (a*b) (by simp)) (bonds (c*d) (by simp)) (by linear_combination h)
  have C := complementary (bonds (a*c) (by simp)) (bonds (b*d) (by simp)) (by linear_combination h)
  have D := complementary (bonds (a*d) (by simp)) (bonds (b*c) (by simp)) (by linear_combination h)
  rcases B with B|B <;> rcases C with C|C <;> rcases D with D|D
  all_goals first
    | exact hb (mul_left_cancel₀ ha (B.trans C.symm))
    | exact hc (mul_left_cancel₀ ha (C.trans D.symm))
    | exact hd (mul_left_cancel₀ ha (B.trans D.symm))

theorem no_zero_triangle {p q a b x y z : ℚ} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (xy : FourLocalGeometry.quad p q x y=0) (xz : FourLocalGeometry.quad p q x z=0)
    (yz : FourLocalGeometry.quad p q y z=0) (zero : a*b= -1) (qa : q≠a) (ab : a≠b) (qb : q≠b)
    (bonds : ∀ t∈[p*q,p*a,p*b,q*a,q*b,a*b], IsSquare (1+t)) : False := by
  have P := RegularFourLinks.triangle_product hxy hxz hyz xy xz yz
  apply no_quad qa ab qb bonds
  rw [mul_assoc (p*q),zero]; linarith

end ThreeQuarters
