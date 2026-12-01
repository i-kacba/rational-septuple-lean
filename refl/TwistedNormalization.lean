import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Exact half-angle normalization and a mixed-square-class residue certificate. -/

namespace TwistedNormalization

def C (u : ℚ) := (u ^ 2 - 1) / (1 + u ^ 2)
def K (u : ℚ) := 2 * u / (1 + u ^ 2)
def D (u : ℚ) := (1 + u ^ 2) / 2
def M (u v : ℚ) := (u ^ 2 + v ^ 2) / 2

theorem circle (u : ℚ) : C u ^ 2 + K u ^ 2 = 1 := by
  have h : 1 + u ^ 2 ≠ 0 := by positivity
  unfold C K
  field_simp
  ring

theorem minus_edge (u v : ℚ) : 1 - C u * C v = M u v / (D u * D v) := by
  have hu : 1 + u ^ 2 ≠ 0 := by positivity
  have hv : 1 + v ^ 2 ≠ 0 := by positivity
  unfold C D M
  field_simp
  ring

theorem scale_single (l u : ℚ) : 1 + C l * C u = D (l*u) / (D l * D u) := by
  have hl : 1 + l ^ 2 ≠ 0 := by positivity
  have hu : 1 + u ^ 2 ≠ 0 := by positivity
  unfold C D
  field_simp
  ring

theorem scale_pair (l u v : ℚ) :
    1 + C l * (C u + C v) + C u * C v = D (l*u*v) / (D l * D u * D v) := by
  have hl : 1 + l ^ 2 ≠ 0 := by positivity
  have hu : 1 + u ^ 2 ≠ 0 := by positivity
  have hv : 1 + v ^ 2 ≠ 0 := by positivity
  unfold C D
  field_simp
  ring

/-- All four kinds of reflected square tests in angular coordinates. -/
theorem angular_tests (t k a b : ℚ) (hk : k ≠ 0) (hc : t^2+k^2 = 1) :
    let h := t/k
    let x := (t+a)/k
    let y := (t+b)/k
    (1+h*x) * k^2 = 1+t*a ∧
    (1+2*h*x-x^2) * k^2 = 1-a^2 ∧
    (1+x*y) * k^2 = 1+t*(a+b)+a*b ∧
    (1+h*(x+y)-x*y) * k^2 = 1-a*b := by
  dsimp only
  constructor
  · field_simp
    linear_combination hc
  constructor
  · field_simp
    linear_combination hc
  constructor <;> field_simp <;> linear_combination hc

/-- With the opposite axis and with the orbit representatives swapped, a change of
scale becomes multiplication in the half-angle parameter. -/
theorem boosted_cosine (l b : ℚ) :
    C (l*b) * (1+C l*C b) = C l+C b := by
  have h₁ : 1 + l ^ 2 ≠ 0 := by positivity
  have h₂ : 1 + b ^ 2 ≠ 0 := by positivity
  have h₃ : 1 + (l*b) ^ 2 ≠ 0 := by positivity
  unfold C
  field_simp
  ring

/-- The product specialization of two half-angle labels, including all scale tests. -/
theorem rectangle (a b w t l : ℚ)
    (hw : w*(1+a*b) = a+b) (hl : l*(1-t*w) = t-w) :
    (1-a*w)*(1+a*b) = 1-a^2 ∧
    (1-b*w)*(1+a*b) = 1-b^2 ∧
    (1-w^2)*(1+a*b)^2 = (1-a^2)*(1-b^2) ∧
    (1+l*a)*(1-t*w)*(1+a*b) = (1-a^2)*(1-t*b) ∧
    (1+l*b)*(1-t*w)*(1+a*b) = (1-b^2)*(1-t*a) ∧
    (1+l*w)*(1-t*w) = 1-w^2 ∧
    1+a*b+l*(a+b) = (1+a*b)*(1+l*w) ∧
    (1+a*w+l*(a+w))*(1-t*w) = (1-w^2)*(1+t*a) ∧
    (1+b*w+l*(b+w))*(1-t*w) = (1-w^2)*(1+t*b) ∧
    (1-l^2)*(1-t*w)^2 = (1-t^2)*(1-w^2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -a*hw
  · linear_combination -b*hw
  · linear_combination -(a+b+w*(1+a*b))*hw
  · linear_combination a*(1+a*b)*hl - (a+t)*hw
  · linear_combination b*(1+a*b)*hl - (b+t)*hw
  · linear_combination w*hl
  · linear_combination -l*hw
  · linear_combination (a+w)*hl
  · linear_combination (b+w)*hl
  · linear_combination -(t-w+l*(1-t*w))*hl

/-- A nonzero cosine compatible with its negative would give a unit-area right triangle. -/
theorem reciprocal_triangle (a p q : ℚ) (hne : a ≠ 0)
    (hp : p^2 = 1-a^2) (hq : q^2 = 1+a^2) :
    ((q-p)/a)^2 + ((q+p)/a)^2 = (2/a)^2 ∧
    ((q-p)/a)*((q+p)/a)/2 = 1 := by
  constructor
  · field_simp
    linear_combination 2*hp+2*hq
  · field_simp
    linear_combination hq-hp

def residueSet : List (ZMod 79) := [19, 51, 70, 58, 56, 24, 13]

local instance : Fact (Nat.Prime 79) := ⟨by decide⟩

theorem residue_parameter_data :
    let l : ZMod 79 := 2
    let c := fun x : ZMod 79 => (x^2-1)/(1+x^2)
    let k := 2*l/(1+l^2)
    let t := -(c l)/k
    let xs := ([15,19,24] : List (ZMod 79)).map (fun u => (c u-c l)/k)
    [t] ++ xs ++ xs.map (fun x => (t-x)/(1+t*x)) = residueSet ∧
    l/15 = 37 ∧ (l^2+15^2)/2 = 75 ∧ (l^2+37^2)/2 = 15 ∧
    (¬ ∃ r : ZMod 79, r*r = 15) := by
  decide +kernel

theorem residue_witness : residueSet.Nodup ∧ 0 ∉ residueSet ∧
    residueSet.Pairwise (fun a b => ∃ r : ZMod 79, r ≠ 0 ∧ r*r = 1+a*b) ∧
    (¬ ∃ r : ZMod 79, r*r = 75) := by
  unfold residueSet
  decide +kernel

end TwistedNormalization
