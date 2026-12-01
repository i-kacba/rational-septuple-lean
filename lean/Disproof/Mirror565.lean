import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ByContra

namespace Mirror565
set_option maxHeartbeats 0
set_option maxRecDepth 10000

variable {K : Type*} [CommRing K]

private def fourth00 (L u : K) := (u - 1)^2*(L)
private def fourth01 (L u : K) := 2*(u - 1)*(L)
private def fourth02 (L u : K) := (L)
private def fourth10 (L u : K) := 2*(u - 1)*(L)
private def fourth11 (L u : K) := 2*(L - 2*u)
private def fourth20 (L u : K) := (L)

def fourth (L u v w : K) :=
  (fourth00 L u)*v^0*w^0 +
  (fourth01 L u)*v^0*w^1 +
  (fourth02 L u)*v^0*w^2 +
  (fourth10 L u)*v^1*w^0 +
  (fourth11 L u)*v^1*w^1 +
  (fourth20 L u)*v^2*w^0

theorem fourth_leading (L u v w t : K) :
    fourth L u (v*t) (w*t) = (L*(v+w)^2-4*u*v*w)*t^2 +
    ((fourth00 L u)*v^0*w^0*t^0 +
     (fourth01 L u)*v^0*w^1*t^1 +
     (fourth10 L u)*v^1*w^0*t^1) := by
  unfold fourth fourth02 fourth11 fourth20; ring

private def firstFifth00 (L u : K) := (L)^2*(L^2 + (u^2 - 3*u)*L + u)^2
private def firstFifth01 (L u : K) := 2*(u - 1)*(L)^2*(L - u)*(L^2 + (u^2 - 3*u)*L + u)
private def firstFifth02 (L u : K) := (u - 1)^2*(L)^2*(L - u)^2
private def firstFifth10 (L u : K) := 2*(L)*((2*u - 3)*L^4 + (2*u^3 - 10*u^2 + 11*u + 1)*L^3 + (-3*u^4 + 11*u^3 - 10*u^2 - 4*u)*L^2 + (u^4 - 4*u^3 + 8*u^2 - u)*L - u^3)
private def firstFifth11 (L u : K) := 2*(L)*(L^4 + (2*u^2 - 10*u + 4)*L^3 + (u^4 - 10*u^3 + 28*u^2 - 12*u - 1)*L^2 + (4*u^4 - 12*u^3 - 2*u^2 + 6*u)*L + (-u^4 + 6*u^3 - 4*u^2))
private def firstFifth12 (L u : K) := 2*(u - 1)*(L)*(L - u)*(L^2 + (u^2 - 4*u + 1)*L + u^2)
private def firstFifth20 (L u : K) := (2*L^5 + (4*u^2 - 20*u + 9)*L^4 + (2*u^4 - 20*u^3 + 52*u^2 - 20*u - 6)*L^3 + (9*u^4 - 20*u^3 - 8*u^2 + 16*u + 1)*L^2 + (-6*u^4 + 16*u^3 - 12*u^2)*L + u^4)
private def firstFifth21 (L u : K) := 2*((2*u - 5)*L^4 + (2*u^3 - 16*u^2 + 28*u - 2)*L^3 + (-5*u^4 + 28*u^3 - 40*u^2 - 2*u + 1)*L^2 + (-2*u^4 - 2*u^3 + 20*u^2 - 4*u)*L + (u^4 - 4*u^3))
private def firstFifth22 (L u : K) := (L^4 + (4*u^2 - 12*u + 4)*L^3 + (u^4 - 12*u^3 + 28*u^2 - 12*u + 1)*L^2 + (4*u^4 - 12*u^3 + 4*u^2)*L + u^4)
private def firstFifth30 (L u : K) := 2*((2*u - 3)*L^4 + (2*u^3 - 10*u^2 + 11*u + 1)*L^3 + (-3*u^4 + 11*u^3 - 10*u^2 - 4*u)*L^2 + (u^4 - 4*u^3 + 8*u^2 - u)*L - u^3)
private def firstFifth31 (L u : K) := 2*(L^4 + (2*u^2 - 10*u + 4)*L^3 + (u^4 - 10*u^3 + 28*u^2 - 12*u - 1)*L^2 + (4*u^4 - 12*u^3 - 2*u^2 + 6*u)*L + (-u^4 + 6*u^3 - 4*u^2))
private def firstFifth32 (L u : K) := 2*(u - 1)*(L - u)*(L^2 + (u^2 - 4*u + 1)*L + u^2)
private def firstFifth40 (L u : K) := (L^2 + (u^2 - 3*u)*L + u)^2
private def firstFifth41 (L u : K) := 2*(u - 1)*(L - u)*(L^2 + (u^2 - 3*u)*L + u)
private def firstFifth42 (L u : K) := (u - 1)^2*(L - u)^2

def firstFifth (L u v w : K) :=
  (firstFifth00 L u)*v^0*w^0 +
  (firstFifth01 L u)*v^0*w^1 +
  (firstFifth02 L u)*v^0*w^2 +
  (firstFifth10 L u)*v^1*w^0 +
  (firstFifth11 L u)*v^1*w^1 +
  (firstFifth12 L u)*v^1*w^2 +
  (firstFifth20 L u)*v^2*w^0 +
  (firstFifth21 L u)*v^2*w^1 +
  (firstFifth22 L u)*v^2*w^2 +
  (firstFifth30 L u)*v^3*w^0 +
  (firstFifth31 L u)*v^3*w^1 +
  (firstFifth32 L u)*v^3*w^2 +
  (firstFifth40 L u)*v^4*w^0 +
  (firstFifth41 L u)*v^4*w^1 +
  (firstFifth42 L u)*v^4*w^2

theorem firstFifth_leading (L u v w t : K) :
    firstFifth L u (v*t) (w*t) = (v^4*w^2*(u-1)^2*(L-u)^2)*t^6 +
    ((firstFifth00 L u)*v^0*w^0*t^0 +
     (firstFifth01 L u)*v^0*w^1*t^1 +
     (firstFifth02 L u)*v^0*w^2*t^2 +
     (firstFifth10 L u)*v^1*w^0*t^1 +
     (firstFifth11 L u)*v^1*w^1*t^2 +
     (firstFifth12 L u)*v^1*w^2*t^3 +
     (firstFifth20 L u)*v^2*w^0*t^2 +
     (firstFifth21 L u)*v^2*w^1*t^3 +
     (firstFifth22 L u)*v^2*w^2*t^4 +
     (firstFifth30 L u)*v^3*w^0*t^3 +
     (firstFifth31 L u)*v^3*w^1*t^4 +
     (firstFifth32 L u)*v^3*w^2*t^5 +
     (firstFifth40 L u)*v^4*w^0*t^4 +
     (firstFifth41 L u)*v^4*w^1*t^5) := by
  unfold firstFifth firstFifth42; ring

private def secondFifth00 (L u : K) := (u - 1)^2*(L)^4*(L - u)^2
private def secondFifth01 (L u : K) := 2*(u - 1)*(L)^3*(L - u)*(L^2 + (u^2 - 4*u + 1)*L + u^2)
private def secondFifth02 (L u : K) := (L)^2*(L^4 + (4*u^2 - 12*u + 4)*L^3 + (u^4 - 12*u^3 + 28*u^2 - 12*u + 1)*L^2 + (4*u^4 - 12*u^3 + 4*u^2)*L + u^4)
private def secondFifth03 (L u : K) := 2*(u - 1)*(L)^2*(L - u)*(L^2 + (u^2 - 4*u + 1)*L + u^2)
private def secondFifth04 (L u : K) := (u - 1)^2*(L)^2*(L - u)^2
private def secondFifth10 (L u : K) := 2*(u - 1)*(L)^3*(L - u)*(L^2 + (u^2 - 3*u)*L + u)
private def secondFifth11 (L u : K) := 2*(L)^2*(L^4 + (2*u^2 - 10*u + 4)*L^3 + (u^4 - 10*u^3 + 28*u^2 - 12*u - 1)*L^2 + (4*u^4 - 12*u^3 - 2*u^2 + 6*u)*L + (-u^4 + 6*u^3 - 4*u^2))
private def secondFifth12 (L u : K) := 2*(L)*((2*u - 5)*L^4 + (2*u^3 - 16*u^2 + 28*u - 2)*L^3 + (-5*u^4 + 28*u^3 - 40*u^2 - 2*u + 1)*L^2 + (-2*u^4 - 2*u^3 + 20*u^2 - 4*u)*L + (u^4 - 4*u^3))
private def secondFifth13 (L u : K) := 2*(L)*(L^4 + (2*u^2 - 10*u + 4)*L^3 + (u^4 - 10*u^3 + 28*u^2 - 12*u - 1)*L^2 + (4*u^4 - 12*u^3 - 2*u^2 + 6*u)*L + (-u^4 + 6*u^3 - 4*u^2))
private def secondFifth14 (L u : K) := 2*(u - 1)*(L)*(L - u)*(L^2 + (u^2 - 3*u)*L + u)
private def secondFifth20 (L u : K) := (L)^2*(L^2 + (u^2 - 3*u)*L + u)^2
private def secondFifth21 (L u : K) := 2*(L)*((2*u - 3)*L^4 + (2*u^3 - 10*u^2 + 11*u + 1)*L^3 + (-3*u^4 + 11*u^3 - 10*u^2 - 4*u)*L^2 + (u^4 - 4*u^3 + 8*u^2 - u)*L - u^3)
private def secondFifth22 (L u : K) := (2*L^5 + (4*u^2 - 20*u + 9)*L^4 + (2*u^4 - 20*u^3 + 52*u^2 - 20*u - 6)*L^3 + (9*u^4 - 20*u^3 - 8*u^2 + 16*u + 1)*L^2 + (-6*u^4 + 16*u^3 - 12*u^2)*L + u^4)
private def secondFifth23 (L u : K) := 2*((2*u - 3)*L^4 + (2*u^3 - 10*u^2 + 11*u + 1)*L^3 + (-3*u^4 + 11*u^3 - 10*u^2 - 4*u)*L^2 + (u^4 - 4*u^3 + 8*u^2 - u)*L - u^3)
private def secondFifth24 (L u : K) := (L^2 + (u^2 - 3*u)*L + u)^2

def secondFifth (L u v w : K) :=
  (secondFifth00 L u)*v^0*w^0 +
  (secondFifth01 L u)*v^0*w^1 +
  (secondFifth02 L u)*v^0*w^2 +
  (secondFifth03 L u)*v^0*w^3 +
  (secondFifth04 L u)*v^0*w^4 +
  (secondFifth10 L u)*v^1*w^0 +
  (secondFifth11 L u)*v^1*w^1 +
  (secondFifth12 L u)*v^1*w^2 +
  (secondFifth13 L u)*v^1*w^3 +
  (secondFifth14 L u)*v^1*w^4 +
  (secondFifth20 L u)*v^2*w^0 +
  (secondFifth21 L u)*v^2*w^1 +
  (secondFifth22 L u)*v^2*w^2 +
  (secondFifth23 L u)*v^2*w^3 +
  (secondFifth24 L u)*v^2*w^4

private def difference00 (L u : K) := -1*(L)^3*(L^2 + (u^2 - 3*u)*L + u)^2
private def difference01 (L u : K) := -2*(u - 1)*(L)^3*(L - u)*(L^2 + (u^2 - 3*u)*L + u)
private def difference02 (L u : K) := -1*(u - 1)^2*(L)^3*(L - u)^2
private def difference10 (L u : K) := -2*(L)^2*((2*u - 3)*L^4 + (2*u^3 - 10*u^2 + 11*u + 1)*L^3 + (-3*u^4 + 11*u^3 - 10*u^2 - 4*u)*L^2 + (u^4 - 4*u^3 + 8*u^2 - u)*L - u^3)
private def difference11 (L u : K) := -1*(L)^2*(3*L^4 + (6*u^2 - 26*u + 8)*L^3 + (3*u^4 - 26*u^3 + 65*u^2 - 22*u - 2)*L^2 + (8*u^4 - 22*u^3 - 10*u^2 + 12*u)*L + (-2*u^4 + 12*u^3 - 7*u^2))
private def difference12 (L u : K) := -2*(u - 1)*(L)^2*(L - u)*(2*L^2 + (2*u^2 - 7*u + 1)*L + (u^2 + u))
private def difference13 (L u : K) := -1*(u - 1)^2*(L)^2*(L - u)^2
private def difference20 (L u : K) := -1*(L)*(2*L^5 + (3*u^2 - 18*u + 8)*L^4 + (2*u^4 - 18*u^3 + 48*u^2 - 18*u - 6)*L^3 + (8*u^4 - 18*u^3 - 9*u^2 + 16*u + 1)*L^2 + (-6*u^4 + 16*u^3 - 12*u^2)*L + u^4)
private def difference21 (L u : K) := -2*(L)*((3*u - 7)*L^4 + (3*u^3 - 20*u^2 + 33*u)*L^3 + (-7*u^4 + 33*u^3 - 44*u^2 - 7*u + 1)*L^2 + (-7*u^3 + 28*u^2 - 5*u)*L + (u^4 - 5*u^3))
private def difference22 (L u : K) := -1*(L)*(3*L^4 + (6*u^2 - 26*u + 8)*L^3 + (3*u^4 - 26*u^3 + 65*u^2 - 22*u - 2)*L^2 + (8*u^4 - 22*u^3 - 10*u^2 + 12*u)*L + (-2*u^4 + 12*u^3 - 7*u^2))
private def difference23 (L u : K) := -2*(u - 1)*(L)*(L - u)*(L^2 + (u^2 - 3*u)*L + u)
private def difference30 (L u : K) := -2*(L)*((u - 2)*L^4 + (u^3 - 5*u^2 + 7*u + 1)*L^3 + (-2*u^4 + 7*u^3 - 8*u^2 - 3*u)*L^2 + (u^4 - 3*u^3 + 7*u^2 - u)*L - u^3)
private def difference31 (L u : K) := -1*(2*L^5 + (3*u^2 - 18*u + 8)*L^4 + (2*u^4 - 18*u^3 + 48*u^2 - 18*u - 6)*L^3 + (8*u^4 - 18*u^3 - 9*u^2 + 16*u + 1)*L^2 + (-6*u^4 + 16*u^3 - 12*u^2)*L + u^4)
private def difference32 (L u : K) := -2*((2*u - 3)*L^4 + (2*u^3 - 10*u^2 + 11*u + 1)*L^3 + (-3*u^4 + 11*u^3 - 10*u^2 - 4*u)*L^2 + (u^4 - 4*u^3 + 8*u^2 - u)*L - u^3)
private def difference33 (L u : K) := -1*(L^2 + (u^2 - 3*u)*L + u)^2

def difference (L u v w : K) :=
  (difference00 L u)*v^0*w^0 +
  (difference01 L u)*v^0*w^1 +
  (difference02 L u)*v^0*w^2 +
  (difference10 L u)*v^1*w^0 +
  (difference11 L u)*v^1*w^1 +
  (difference12 L u)*v^1*w^2 +
  (difference13 L u)*v^1*w^3 +
  (difference20 L u)*v^2*w^0 +
  (difference21 L u)*v^2*w^1 +
  (difference22 L u)*v^2*w^2 +
  (difference23 L u)*v^2*w^3 +
  (difference30 L u)*v^3*w^0 +
  (difference31 L u)*v^3*w^1 +
  (difference32 L u)*v^3*w^2 +
  (difference33 L u)*v^3*w^3

theorem difference_identity (L u v w : K) :
    L^2*firstFifth L u v w-v^2*secondFifth L u v w = (v*w-L)*difference L u v w := by
  unfold firstFifth secondFifth difference firstFifth00 firstFifth01 firstFifth02 firstFifth10 firstFifth11 firstFifth12 firstFifth20 firstFifth21 firstFifth22 firstFifth30 firstFifth31 firstFifth32 firstFifth40 firstFifth41 firstFifth42 secondFifth00 secondFifth01 secondFifth02 secondFifth03 secondFifth04 secondFifth10 secondFifth11 secondFifth12 secondFifth13 secondFifth14 secondFifth20 secondFifth21 secondFifth22 secondFifth23 secondFifth24 difference00 difference01 difference02 difference10 difference11 difference12 difference13 difference20 difference21 difference22 difference23 difference30 difference31 difference32 difference33
  ring

theorem distinct_mates (L u v w : ℚ) (hm : v*w≠L)
    (hf : firstFifth L u v w=0) (hh : secondFifth L u v w=0) : difference L u v w=0 := by
  have h := difference_identity L u v w
  rw [hf,hh,mul_zero,mul_zero,sub_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hm)

/-- The projective fibre in the two remaining coordinates misses the line at infinity. -/
theorem finite_fibre_direction {F : Type*} [Field F] (L u v w : F)
    (hl : L≠0) (hu : u≠1) (hm : L≠u)
    (h : L*(v+w)^2-4*u*v*w=0) (j : v^4*w^2*(u-1)^2*(L-u)^2=0) : v=0 ∧ w=0 := by
  have hvw : v=0 ∨ w=0 := by
    by_contra! e
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ e.1) (pow_ne_zero _ e.2))
      (pow_ne_zero _ (sub_ne_zero.mpr hu))) (pow_ne_zero _ (sub_ne_zero.mpr hm))) j
  rcases hvw with rfl | rfl
  · simpa [hl] using h
  · simpa [hl] using h

theorem intersection_guards (u : ℚ) (hp : 0<u) (hi : u<2) (ha : u≠1)
    (roots : u=0 ∨ u=1 ∨ u=4) : False := by
  rcases roots with rfl | rfl | rfl
  · linarith
  · exact ha rfl
  · linarith

end Mirror565
