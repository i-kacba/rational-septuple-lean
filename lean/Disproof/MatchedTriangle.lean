import Disproof.RankZeroModels
import Disproof.RegularFourLinks
import Disproof.PiezasIncidence

/-! A Piezas matched pair cannot be the center of a regular-four link triangle
whose leaves are its two regular fifths and one member of the other matched pair. -/
namespace MatchedTriangle
open DescentHeight DescentClasses DescentIsogeny DescentSmall
open FourLocalGeometry (quad fifth lead)

private theorem pre {x y : ℚ} (hx : x≠0) (h : Curve (-3) 9 x y) : Predecessor (-3) 9 x := by
  apply split_dual (b:=3) (by decide) (by norm_num) hx (by norm_num; exact h)
  · obtain ⟨d,hd,t,eq⟩ := supported (A:= -3) (B:=9) (y:=y) (by decide) hx (by simpa [Curve] using h)
    have pos : 0 < x := by
      have q : 0 < x^2+(-3)*x+9 := by nlinarith only [sq_nonneg (2*x-3)]
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left (h ▸ sq_nonneg y) q) (Ne.symm hx)
    rw [show divisors 9=[1,-1,3,-3] by decide +kernel] at hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact ⟨t,by push_cast at eq; linear_combination eq⟩
    · norm_num at eq; nlinarith only [eq,pos,sq_nonneg t]
    · exact (obstruction 9 3 (by decide) (-3) 9 3 3 (by decide) (by decide)
        (by decide +kernel) hx (y:=y) (by simpa [Curve] using h) eq).elim
    · norm_num at eq; nlinarith only [eq,pos,sq_nonneg t]
  · norm_num; intro v k hv vk
    obtain ⟨d,hd,t,eq⟩ := supported (A:=6) (B:= -27) (y:=k) (by decide) hv (by simpa [Curve] using vk)
    rw [show divisors (-27)=[1,-1,3,-3] by decide +kernel] at hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact .inl (.inl ⟨t,by push_cast at eq; linear_combination eq⟩)
    · exact .inr (.inr ⟨t/3,by push_cast at eq; linear_combination eq⟩)
    · exact .inr (.inl ⟨t,by push_cast at eq; linear_combination eq⟩)
    · exact .inl (.inr (inverse_square (c:=3) hv eq (by norm_num)))

theorem curve144 {x y : ℚ} (h : Curve (-3) 9 x y) : x=0 := by
  by_contra hn
  have E : Good [] x := by
    apply exhaust (-3) 9 [] 112995 10 (by decide) (by decide) (by decide +kernel) ?_ ?_ (by simp) x y hn h
    · intro w wn
      exact doubling (-3) 9 ⟨2916,-5832,26244,0⟩ ⟨1458,10935,-6561,-59049⟩
        ⟨0,4,-8,36⟩ ⟨-1,-1,15,18⟩ (D:=2916) (by decide)
        (by intro a b; unfold Cubic.eval P Q; ring) (by intro a b; unfold Cubic.eval P Q; ring)
        (by decide) (by decide) wn
    · intro v k hv vk; exact pre hv vk
  simp [Good] at E

/-- The full-two-torsion curve y²=x(x+3)(x+12) has no positive abscissa. -/
theorem no_positive {x y : ℚ} (hx : 0<x) (h : y^2=x*(x+3)*(x+12)) : False := by
  have W : Curve 6 (-27) (x+3) y := by unfold Curve; linear_combination h
  have n : x+3≠0 := by positivity
  let z := ((x+3)^2+6*(x+3)-27)/(x+3)
  let v := y*((x+3)^2+27)/(x+3)^2
  have H : Curve (-12) 144 z v := by
    have H := image W n
    norm_num at H; simpa [z,v,sub_eq_add_neg] using H
  have Q : Curve (-3) 9 (z/4) (v/8) := by unfold Curve at H ⊢; linear_combination H/64
  have Z := curve144 Q
  have z0 : z=0 := by linarith
  have F := (div_eq_zero_iff.mp z0).resolve_right n
  exact (mul_pos hx (show 0<x+12 by linarith)).ne' (by linear_combination F)

theorem no_matched_triangle {p q c d e f : ℚ} (hc : c≠0) (hd : d≠0)
    (hce : c≠e) (hcf : c≠f) (hef : e≠f)
    (matchEq : lead p q c d=4*(1+p*q)*(1+c*d))
    (ve : fifth p q c d e=0) (vf : fifth p q c d f=0)
    (ce : quad p q c e=0) (cf : quad p q c f=0) (ef : quad p q e f=0) : False := by
  have P := RegularFourLinks.triangle_product hce hcf hef ce cf ef
  have M : (1-(p*q)*(c*d))^2=4*(1+p*q)*(1+c*d) := by
    unfold FourLocalGeometry.lead at matchEq; linear_combination matchEq
  have pv : p*q= -3/4 := by linarith
  rw [pv] at M
  have D := (mul_eq_zero.mp (show c*d*(9*(c*d)+8)=0 by linear_combination 16*M)).resolve_left (mul_ne_zero hc hd)
  have dv : c*d= -8/9 := by linarith
  have V := (FourLocalGeometry.vieta _ _ _ _ _ _ ve vf hef).1
  have mid : (1-(p*q)*(c*d))^2*(e+f)=
      2*((1+(p*q)*(c*d)+2*c*d)*(p+q)+(1+(p*q)*(c*d)+2*p*q)*(c+d)) := by
    unfold FourLocalGeometry.lead FourLocalGeometry.mid at V; linear_combination V
  have mid' : (1-(p*q)*(c*d))^2*(e+f)=
      2*((1+(p*q)*(c*d)+2*(c*d))*(p+q)+(1+(p*q)*(c*d)+2*(p*q))*(c+d)) := by linear_combination mid
  rw [pv,dv] at mid'
  have S := RegularFourLinks.other_fourths hef ce cf
  rw [show 1+2*p*q=1+2*(p*q) by ring,pv] at S
  have T : 4*(p+q)=4*c+3*d := by linarith only [mid',S]
  have C : 3*c*(p+q)=3*c^2-2 := by linear_combination 3*c*T/4+D/4
  have Y : 9*c^2*(p-q)^2=9*c^4+15*c^2+4 := by
    linear_combination (3*c*(p+q)+(3*c^2-2))*C-9*c^2*P
  apply no_positive (x:=9*c^2) (y:=27*c^2*(p-q)) (by positivity)
  linear_combination 81*c^2*Y
end MatchedTriangle
