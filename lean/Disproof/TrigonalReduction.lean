import Disproof.TrigonalTheta

namespace TrigonalReduction

def first {R : Type*} [CommRing R] (y w : R) := y^3+y^2*w-w^3
def middle {R : Type*} [CommRing R] (y w : R) := y^3+y*w^2
def last {R : Type*} [CommRing R] (y w : R) := w^3-y^2*w

/-- The extra ruling component and the (2,3) component in the special fibre. -/
theorem fibre {R : Type*} [CommRing R] (h : (3:R)=0) (x r y w : R) :
    TrigonalTheta.curve x r y w =
    r*(x^2*first y w+x*r*middle y w+r^2*last y w) := by
  unfold TrigonalTheta.curve first middle last
  linear_combination
    (x^3*y^2*w + x^3*y*w^2 - 2*x^2*r*y*w^2-x^2*r*w^3 -
     x*r^2*y^2*w-x*r^2*y*w^2+2*x*r^2*w^3+r^3*y*w^2-r^3*w^3)*h

def sextic {R : Type*} [CommRing R] (y : R) := y^6+y^5+2*y^3+2*y^2+1

theorem discriminant {R : Type*} [CommRing R] (h : (3:R)=0) (y : R) :
    middle y 1 ^ 2 - 4*first y 1*last y 1 = sextic y := by
  unfold first middle last sextic
  linear_combination (y^5+2*y^4-2*y^3-3*y^2+1)*h

theorem squarefree {R : Type*} [CommRing R] (h : (3:R)=0) (y : R) :
    sextic y + (y^2+y)*(2*y^4+y) = 1 := by
  unfold sextic
  linear_combination (y^6+y^5+y^3+y^2)*h

theorem nodes : ∀ y : ZMod 3, first y 1 ≠ 0 := by decide +kernel

/-- The linear term in the uniformizer of the base DVR is a unit at the three nodes. -/
theorem smoothing_coefficient (y w : ℤ) :
    TrigonalTheta.curve 1 0 y w = 3*y*w*(y+w) := by unfold TrigonalTheta.curve; ring

theorem no_common_zero {K : Type*} [Field K] (h : (3:K)=0) (y : K)
    (hy : first y 1=0) : y*(y+1)≠0 := by
  intro e
  rcases mul_eq_zero.mp e with e|e
  · subst y; simp [first] at hy
  · have eq : y= -1 := eq_neg_of_add_eq_zero_left e
    rw [eq] at hy
    simp [first] at hy

theorem cyclotomic (x : ZMod 2) :
    (x+1)*(x^8+x^5+x^4+x^3+1)*(x^8+x^7+x^6+x^4+x^2+x+1)=x^17+1 := by decide +revert

theorem two_order_mod_seventeen : (2 : ZMod 17)^8=1 ∧
    ∀ n : Fin 7, (2 : ZMod 17)^(n.val+1)≠1 := by decide +kernel

end TrigonalReduction
