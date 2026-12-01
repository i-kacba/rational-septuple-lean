import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebra for the singleton DKMS plane 63072dafea51406c. -/
namespace FourMarkSingleton

def curve {K : Type*} [CommRing K] (X Z Y W : K) : K :=
  -W^3*X^3 + W^3*X*Z^2 - 3*W^2*X^2*Y*Z + 2*W^2*X*Y*Z^2 + W^2*Y*Z^3 + W*X^3*Y^2 - 5*W*X*Y^2*Z^2 + W*Y^2*Z^3 + 3*X^2*Y^3*Z + 3*X*Y^3*Z^2

def quadric (a b c d : ℚ) : ℚ :=
  775*a^2 - 2701*a*b + 2761*a*c + 208*a*d + 664*b^2 - 2915*b*c - 347*b*d + 1936*c^2 + 341*c*d - 83*d^2

def cubic (a b c d : ℚ) : ℚ :=
  -181611501*a*b^2 + 234956797*a*b*c - 88726009*a*b*d - 76544646*a*c^2 + 62422349*a*c*d + 2962186*a*d^2 + 527733264*b^3 - 1070470919*b^2*c + 138077441*b^2*d + 720734651*b*c^2 - 231710272*b*c*d + 14241293*b*d^2 - 161540346*c^3 + 95383561*c^2*d - 7360815*c*d^2 + 2895614*d^3

theorem segre (x y : ℚ) :
    let a := 8*x*y - 14*x + 2*y - 20
    let b := -6*x*y + 14*x - 3*y + 18
    let c := -10*x*y + 22*x - 3*y + 28
    let d := 6*x*y - 4*x + 5*y
    quadric a b c d = 0 ∧ cubic a b c d = 634260000 * curve x 1 y 1 := by
  dsimp [quadric, cubic, curve]
  constructor <;> ring

theorem rational_contact_points :
    curve (-2) 1 (-2) 1 = (0 : ℚ) ∧
    curve (-2) 1 1 1 = (0 : ℚ) ∧
    curve (-1) 1 0 1 = (0 : ℚ) ∧
    curve (-1) 1 4 5 = (0 : ℚ) ∧
    curve (-1) 2 1 2 = (0 : ℚ) ∧
    curve 0 1 (-1) 1 = (0 : ℚ) ∧
    curve 0 1 1 0 = (0 : ℚ) ∧
    curve 1 0 (-1) 1 = (0 : ℚ) ∧
    curve 1 0 1 1 = (0 : ℚ) ∧
    curve 1 1 0 1 = (0 : ℚ) ∧
    curve 1 1 1 2 = (0 : ℚ) := by
  norm_num [curve]

theorem contact_1 {K : Type*} [CommRing K] (h7 : (7 : K) = 0) (X Z : K) :
    curve X Z (-X - Z) (3*X) = X^2*(X - Z)*(X + 2*Z)^2*(4*X + 4*Z) := by
  unfold curve
  linear_combination (-4*X^6 + 2*X^5*Z - 8*X^3*Z^3 - 2*X^2*Z^4) * h7

theorem contact_2 {K : Type*} [CommRing K] (h7 : (7 : K) = 0) (X Z : K) :
    curve X Z (-5*X - Z) (2*X) = 6*X*Z*(X - Z)^2*(X + Z)^2 := by
  unfold curve
  linear_combination (6*X^6 - 43*X^5*Z - 124*X^4*Z^2 - 48*X^3*Z^3 - 6*X^2*Z^4 - X*Z^5) * h7

theorem contact_3 {K : Type*} [CommRing K] (h7 : (7 : K) = 0) (X Z : K) :
    curve X Z (-6*X - Z) (6*X) = 2*X*Z*(X - 3*Z)^2*(X - Z)*(X + Z) := by
  unfold curve
  linear_combination (10*X^5*Z - 306*X^4*Z^2 - 118*X^3*Z^3 - 9*X^2*Z^4 + 3*X*Z^5) * h7

theorem contact_4 {K : Type*} [CommRing K] (h7 : (7 : K) = 0) (X Z : K) :
    curve X Z (-X - Z) (6*X + Z) = 3*X^2*Z*(X + Z)^2*(X + 2*Z) := by
  unfold curve
  linear_combination (-30*X^6 + X^5*Z + 32*X^4*Z^2 - 11*X^3*Z^3 - 14*X^2*Z^4 - 2*X*Z^5) * h7

/-- The nonzero minor of the four normalized logarithms, computed in characteristic seven. -/
theorem log_minor {K : Type*} [CommRing K] (h7 : (7 : K) = 0) :
    (0:K) - 6*(4*(4*3-2*2)-6*(1*3-6*2)+5*(1*2-6*4))
      + (4*(2*3-2*3)-6*(4*3-6*3)+5*(4*2-6*2))
      - 2*(4*(2*2-4*3)-6*(4*2-1*3)+5*(4*4-1*2)) = 4 := by
  linear_combination 20 * h7

/-- A split cubic supplies the missing discriminant square on every ordinary lift. -/
theorem split_discriminant (u v w : ℚ) :
    let e := u+v+w
    let f := u*v + u*w + v*w
    let g := u*v*w
    e^2*f^2-4*f^3-4*e^3*g-27*g^2+18*e*f*g = ((u-v)*(u-w)*(v-w))^2 := by
  dsimp
  ring

/-- Recover a square root from a cubic factor of the polynomial in the signed coordinate. -/
theorem cubic_square {K : Type*} [Field K] {a b c u : K} (hu : u+b ≠ 0)
    (eqn : (a*u+c)^2 = u*(u+b)^2) : ((a*u+c)/(u+b))^2 = u := by
  rw [div_pow, div_eq_iff (pow_ne_zero _ hu), eqn]

theorem vertical_contact {K : Type*} [CommRing K] (h5 : (5 : K) = 0) (Y W : K) :
    curve (-2) 1 Y W = (W - 2*Y)^2*(W - Y) := by
  unfold curve
  linear_combination (W^3 - 2*W^2*Y - W*Y^2 + 2*Y^3) * h5

theorem horizontal_contact {K : Type*} [CommRing K] (X Z : K) :
    curve X Z 1 1 = Z^2*(X + 2*Z) := by
  unfold curve
  ring

theorem graph_contact {K : Type*} [CommRing K] (h5 : (5 : K) = 0) (X Z : K) :
    curve X Z (-X) (Z+2*X) = -X^2*(X - Z)^2*(X + 2*Z)^2 := by
  unfold curve
  linear_combination (-X^6 - 2*X^4*Z^2 - X^3*Z^3 + X^2*Z^4) * h5

def omittedSquareClass (u r : ℚ) : ℚ :=
  let t := r^2*u - 1
  t*((2*r+1)^2*t - 3*r*(r+2)*(r^2-1))

/-- The nonzero square multiplier is the function-field arithmetic input. -/
theorem ordinary_sign {u r k a b c : ℚ} (hk : k ≠ 0)
    (h : ((a-b)*(a-c)*(b-c))^2 = k^2*omittedSquareClass u r) :
    0 ≤ omittedSquareClass u r := by
  by_contra! hneg
  have hlt := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hk) hneg
  rw [← h] at hlt
  exact (not_lt_of_ge (sq_nonneg _)) hlt

theorem two_negative_fibres :
    omittedSquareClass (2809/11664) (-54/31) < 0 ∧
    omittedSquareClass (1369/81) (-9/32) < 0 := by
  norm_num [omittedSquareClass]

/-- Proper factor dimensions must be subset sums at both ordinary reductions. -/
theorem discriminant_prym_dimensions (d : ℕ)
    (h59 : d ∈ [0, 1, 5, 6, 7, 11, 12]) (h79 : d ∈ [0, 4, 8, 12]) :
    d = 0 ∨ d = 12 := by
  simp at h59 h79
  omega

theorem etale_prym_dimensions (d : ℕ)
    (h59 : d ∈ [0, 1, 2, 24, 25, 26]) (h83 : d ∈ [0, 1, 5, 6, 20, 21, 25, 26]) :
    d = 0 ∨ d = 1 ∨ d = 25 ∨ d = 26 := by
  simp at h59 h83
  omega

/-- The integral Hasse interval at 83 is [-18,18]. -/
theorem etale_no_elliptic_trace (a : ℤ) (lo : -18 ≤ a) (hi : a ≤ 18) : a % 83 ≠ 58 := by
  omega

end FourMarkSingleton
