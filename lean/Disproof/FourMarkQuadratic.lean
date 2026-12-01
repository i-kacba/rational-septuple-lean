import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Hyperelliptic projections of low-degree four-mark factors. -/
namespace FourMarkQuadratic

set_option maxHeartbeats 0

def aA (r : ℚ) : ℚ := 9*r^8 - 30*r^7 + 19*r^6 + 40*r^5 - 61*r^4 + 10*r^3 + 29*r^2 - 20*r + 4
def bA (r : ℚ) : ℚ := -r^8 + 2*r^7 + 17*r^6 - 56*r^5 + 53*r^4 + 14*r^3 - 61*r^2 + 40*r - 8
def cA (r : ℚ) : ℚ := 4*r^5 + 8*r^4 - 24*r^3 + 32*r^2 - 20*r + 4
def sqA (r : ℚ) : ℚ := r^6 + 2*r^5 - 4*r^4 - 2*r^3 + 3*r^2
def hA (r : ℚ) : ℚ := r^4 - 8*r^3 + 6*r^2 + 1

theorem pointA (k r : ℚ) (hf : aA r*k^2+bA r*k+cA r=0) :
    (2*aA r*k+bA r)^2 = sqA r^2*hA r := by
  unfold aA bA cA at hf
  unfold aA bA sqA hA
  linear_combination 4*(9*r^8 - 30*r^7 + 19*r^6 + 40*r^5 - 61*r^4 + 10*r^3 + 29*r^2 - 20*r + 4)*hf

theorem reciprocalA (x : ℚ) (hx : x≠0) :
    x^4*hA (1+1/x) = -8*x^3 - 12*x^2 - 4*x + 1 := by
  unfold hA; field_simp; ring

def aB (r : ℚ) : ℚ := 16*r^10 - 16*r^9 - 20*r^8 + 8*r^7 + 28*r^6 - 8*r^5 - 19*r^4 + 12*r^3 + 2*r^2 - 4*r + 1
def bB (r : ℚ) : ℚ := 32*r^8 - 24*r^7 - 36*r^6 + 16*r^5 + 34*r^4 - 24*r^3 - 4*r^2 + 8*r - 2
def cB (r : ℚ) : ℚ := 16*r^6 - 8*r^5 - 15*r^4 + 12*r^3 + 2*r^2 - 4*r + 1
def sqB (r : ℚ) : ℚ := r^5 - 2*r^4 + r^3
def hB (r : ℚ) : ℚ := -128*r^3 + 96*r^2 + 64*r - 32

theorem pointB (k r : ℚ) (hf : aB r*k^2+bB r*k+cB r=0) :
    (2*aB r*k+bB r)^2 = sqB r^2*hB r := by
  unfold aB bB cB at hf
  unfold aB bB sqB hB
  linear_combination 4*(16*r^10 - 16*r^9 - 20*r^8 + 8*r^7 + 28*r^6 - 8*r^5 - 19*r^4 + 12*r^3 + 2*r^2 - 4*r + 1)*hf

theorem reciprocalB (x : ℚ) (hx : x≠0) :
    x^4*hB (1+1/x) = -128*x^3 - 288*x^2 - 128*x := by
  unfold hB; field_simp; ring

def aC (r : ℚ) : ℚ := 32*r^8 + 16*r^5 - 16*r^4 + r^3 - r^2 - r + 1
def bC (r : ℚ) : ℚ := -16*r^5 + 16*r^4 - r^3 + r^2 + 2*r - 2
def cC (r : ℚ) : ℚ := -r + 1
def sqC (r : ℚ) : ℚ := r^2
def hC (r : ℚ) : ℚ := 256*r^6 - 384*r^5 + 160*r^4 - 64*r^3 + 33*r^2 - 2*r + 1

theorem pointC (k r : ℚ) (hf : aC r*k^2+bC r*k+cC r=0) :
    (2*aC r*k+bC r)^2 = sqC r^2*hC r := by
  unfold aC bC cC at hf
  unfold aC bC sqC hC
  linear_combination 4*(32*r^8 + 16*r^5 - 16*r^4 + r^3 - r^2 - r + 1)*hf

theorem reciprocalC (x : ℚ) (hx : x≠0) :
    x^6*hC (1+1/x) = 128*x^5 + 801*x^4 + 1856*x^3 + 2080*x^2 + 1152*x + 256 := by
  unfold hC; field_simp; ring

theorem ellipticA (x w : ℚ) (hw : w^2= -8*x^3-12*x^2-4*x+1) :
    (-8*w)^2=(-8*x)^3-12*(-8*x)^2+32*(-8*x)+64 := by linear_combination 64*hw

theorem ellipticB (x w : ℚ) (hw : w^2= -128*x^3-288*x^2-128*x) :
    (-128*w)^2=(-128*x)^3-288*(-128*x)^2+16384*(-128*x) := by linear_combination 16384*hw

/-- The extra genus-one projection of row 0,596,599,610 gives the same elliptic curve as A. -/
theorem second_rank_one_chart (k r : ℚ) :
    let a := r^7+3*r^6-2*r^5-10*r^4+r^3+11*r^2-4
    let b := 4*r^6-8*r^5+6*r^4+7*r^3-19*r^2+8
    let c := 4*r^5+4*r^4-8*r^3+8*r^2-4
    a*k^2+b*k+c = 0 →
      (2*a*k+b)^2 = (r^2*(r+1)*(4*r-3))^2*((1-2*r)^3-(1-2*r)+1) := by
  dsimp; intro h
  linear_combination 4*(r^7+3*r^6-2*r^5-10*r^4+r^3+11*r^2-4)*h

/-- Elliptic quotient of the quartic ruling of 1c901df0ff401d45. -/
def rulingOne (r k : ℚ) := ((2*r - 1)^2)*k^0 + (-(2*r - 1)*(4*r^4 - 16*r^3 + 10*r^2 + 6*r - 3))*k^1 + ((r - 1)*(2*r^7 - 20*r^6 + 43*r^5 + 20*r^4 - 79*r^3 + 26*r^2 + 9*r - 3))*k^2 + ((r - 1)^2*(r + 1)*(2*r^7 - 12*r^6 + 11*r^5 + 42*r^4 - 72*r^3 + 26*r^2 + 3*r - 1))*k^3 + (r^2*(r - 3)^2*(r - 1)^5*(r + 1)^2)*k^4
def hyperOne (r : ℚ) := 4*r^4-16*r^3+12*r^2+1
def mapNum (r k : ℚ) := (4*r^4 - 16*r^3 + 12*r^2 + 1)*(k*r^5 - 4*k*r^4 + 2*k*r^3 + 4*k*r^2 - 3*k*r + k + r^3 - 4*r^2 + 3*r - 1)
def mapDen (r k : ℚ) := 2*k^2*r^8 - 16*k^2*r^7 + 42*k^2*r^6 - 32*k^2*r^5 - 26*k^2*r^4 + 48*k^2*r^3 - 18*k^2*r^2 + 2*k*r^7 - 12*k*r^6 + 11*k*r^5 + 42*k*r^4 - 72*k*r^3 + 26*k*r^2 + 3*k*r - k + 2*r^5 - 12*r^4 + 21*r^3 - 8*r^2 - 3*r + 1

theorem ruling_quotient (r k : ℚ) (hf : rulingOne r k=0) :
    (mapNum r k)^2 = hyperOne r*(mapDen r k)^2 := by
  unfold rulingOne at hf
  unfold mapNum mapDen hyperOne
  linear_combination (-4*r^2*(r - 3)^2*(r - 1)*(4*r^4 - 16*r^3 + 12*r^2 + 1))*hf

theorem quartic_to_elliptic (r w : ℚ) (h : w^2=hyperOne r) :
    let u := w+2*r^2-4*r-1
    (2*u*r-2*(u+1))^2 = (u+2)^3-4*(u+2)+4 := by
  dsimp; unfold hyperOne at h
  linear_combination (4*(r-1)^2-(w+2*r^2-4*r-1)-2*(2*r^2-4*r-1)-6)*h

theorem guarded_genus_two (k r : ℚ) :
    let a := (r-1)^3*(r+1)
    let b := -4*r^6+12*r^5-16*r^4+12*r^3-4*r^2-2*r+1
    let c := 4*r^2*(r^2-r+1)^2
    a*k^2+b*k+c=0 → (2*a*k+b)^2=(2*r^3-4*r^2+2*r-1)^2*(4*r^6-8*r^5+8*r^4-4*r^3+1) := by
  dsimp; intro h; linear_combination (4*(r-1)^3*(r+1))*h

end FourMarkQuadratic
