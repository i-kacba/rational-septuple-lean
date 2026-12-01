import FourLocalGeometry
import Disproof.FourMarkIntersections
import Mathlib.Data.Rat.Sqrt

/-! Regular quadruple links through a fixed pair and the matching of a Piezas board. -/
namespace RegularFourLinks

open FourLocalGeometry (quad)

theorem other_fourths {p q x y z : ℚ} (h : y≠z) (hy : quad p q x y=0) (hz : quad p q x z=0) :
    y+z=2*(p+q)+2*(1+2*p*q)*x := by
  unfold FourLocalGeometry.quad at hy hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (y-z)*(y+z-(2*(p+q)+2*(1+2*p*q)*x))=0 by
    linear_combination hy-hz)).resolve_left (sub_ne_zero.mpr h))

private theorem flip (p q x y : ℚ) : quad p q x y = quad p q y x := by unfold FourLocalGeometry.quad; ring

/-- A triangle in the regular-quadruple link forces the shared pair product. -/
theorem triangle_product {p q x y z : ℚ} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (h1 : quad p q x y=0) (h2 : quad p q x z=0) (h3 : quad p q y z=0) :
    4*p*q+3=0 := by
  have a := other_fourths hyz h1 h2
  have b := other_fourths hxz ((flip p q y x).trans h1) h3
  exact (mul_eq_zero.mp (show (x-y)*(4*p*q+3)=0 by linear_combination b-a)).resolve_left (sub_ne_zero.mpr hxy)

/-- The three leaves of a triangle in the link of a pair are themselves a regular triple. -/
theorem triangle_leaves {p q x y z : ℚ} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (h1 : quad p q x y=0) (h2 : quad p q x z=0) (h3 : quad p q y z=0) : quad x y z 0=0 := by
  have t := triangle_product hxy hxz hyz h1 h2 h3
  have s := other_fourths hyz h1 h2
  have Z : z=2*(p+q)-x-y := by linear_combination s+x*t
  unfold FourLocalGeometry.quad at h1 ⊢
  rw [Z]
  linear_combination 4*h1+4*(1+x*y)*t

/-- Two distinct nonzero extra fourths through the three leaves are impossible. -/
theorem no_triangle_two_fourths {p q x y z u v : ℚ} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (h1 : quad p q x y=0) (h2 : quad p q x z=0) (h3 : quad p q y z=0)
    (huv : u≠v) (hu : u≠0) (hv : v≠0) (U : quad x y z u=0) (V : quad x y z v=0) : False := by
  have s := other_fourths huv U V
  have t := other_fourths hu U (triangle_leaves hxy hxz hyz h1 h2 h3)
  exact hv (by linarith only [s,t])

/-- Four distinct regular four-subsets of a five-set cannot all occur. Here p is the
entry common to the four subsets; the choice of omitted labels is arbitrary. -/
theorem no_four_in_five {p q x y z : ℚ} (hp : p≠0) (hqx : q≠x) (hqy : q≠y) (hqz : q≠z)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (h1 : quad p q x y=0)
    (h2 : quad p q x z=0) (h3 : quad p q y z=0) (h4 : quad p x y z=0) : False := by
  have a := triangle_product hxy hxz hyz h1 h2 h3
  have b := triangle_product hqy hqz hyz (p:=p) (q:=x)
    (by unfold FourLocalGeometry.quad at h1 ⊢; linear_combination h1)
    (by unfold FourLocalGeometry.quad at h2 ⊢; linear_combination h2) h4
  exact (mul_ne_zero hp (sub_ne_zero.mpr hqx)) (by linear_combination (a-b)/4)

theorem no_link_four_cycle {p q a b c d : ℚ} (sq : IsSquare (1+p*q)) (hac : a≠c) (hbd : b≠d)
    (ab : quad p q a b=0) (ad : quad p q a d=0) (cb : quad p q c b=0) (cd : quad p q c d=0) : False := by
  have x := other_fourths hbd ab ad
  have y := other_fourths hbd cb cd
  exact (mul_ne_zero (FourMarkIntersections.linear_denominator p q sq) (sub_ne_zero.mpr hac))
    (by linear_combination (y-x)/2)

theorem no_link_five_cycle {p q a b c d e : ℚ} (hac : a≠c) (had : a≠d) (hbd : b≠d)
    (hbe : b≠e) (hce : c≠e) (ab : quad p q a b=0) (bc : quad p q b c=0)
    (cd : quad p q c d=0) (de : quad p q d e=0) (ea : quad p q e a=0) : False := by
  let t := 2*(1+2*p*q)
  have B := other_fourths hac ((flip p q b a).trans ab) bc
  have E := other_fourths had ea ((flip p q e d).trans de)
  have C := other_fourths hbd ((flip p q c b).trans bc) cd
  have D := other_fourths hce ((flip p q d c).trans cd) de
  have H := (mul_eq_zero.mp (show (b-e)*(t^2+t-1)=0 by
    dsimp [t]
    linear_combination (2*(1+2*p*q)+1)*(E-B) + D-C)).resolve_left (sub_ne_zero.mpr hbe)
  apply (by decide +kernel : ¬ IsSquare (5:ℚ))
  exact ⟨2*t+1,by linear_combination -4*H⟩

/-- The matching on a realized board is unique (the three choices are related by relabeling). -/
theorem unique_piezas_matching {a b c d : ℚ} (had : a≠d) (hbc : b≠c)
    (h₁ : (a*b*c*d-1)^2=4*(1+a*b)*(1+c*d))
    (h₂ : (a*b*c*d-1)^2=4*(1+a*c)*(1+b*d)) : False := by
  exact (mul_ne_zero (sub_ne_zero.mpr had) (sub_ne_zero.mpr hbc)) (by linear_combination (h₂-h₁)/4)

end RegularFourLinks
