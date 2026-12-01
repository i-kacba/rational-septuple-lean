import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Proofs of the pending refl targets `FixedSeven`, `RotatedMate` and `RotatedFive` (refl/REPORT.md
"Lean statements"). The definitions are copied verbatim from ROOT/refl/ReflectionStatements.lean. -/
namespace ReflectionStatements

def Ordinary (L : List ℚ) : Prop := L.Nodup ∧ ∀ x ∈ L, x ≠ 0
def Tuple (n : ℕ) (L : List ℚ) : Prop :=
  DiophantineTuple.IsRationalDiophantineTuple L.toFinset ∧ L.toFinset.card = n
def mate (h x : ℚ) : ℚ := (h-x)/(1+h*x)

def FixedSeven : Prop := ∀ f a b c : ℚ,
  let L := [a,b,c]
  let Df := 1+f^2
  let xs := (L ++ L.map Neg.neg).map (fun z => (f+z)/(1-f*z))
  let out := [f] ++ xs
  (∀ z ∈ L, 1-f*z ≠ 0 ∧ 1+f*z ≠ 0) → Ordinary out →
  (Tuple 7 out ↔ (∀ z ∈ L, IsSquare (Df*(1-f*z)) ∧
    IsSquare (Df*(1+f*z)) ∧ IsSquare (Df*(1-z^2))) ∧
    L.Pairwise (fun x y => IsSquare (Df*(1+x*y)) ∧ IsSquare (Df*(1-x*y))))

def rotation (v x : ℚ) : ℚ := (x-v)/(1+v*x)
def RotatedFive : Prop := ∀ f : ℚ, 0<f → f<1 → IsSquare (1+f^2) →
  let s := 2*f/(1+f^2)
  let k := (1-f^2)/(1+f^2)
  let h := s/k
  let a := (s-1)*(s^2-4*s-4)/(k*(s-2)^2)
  let b := (s+1)*(s^2+4*s-4)/(k*(s+2)^2)
  let r := 4*s/(4-s^2)
  let v := (s*(1+r^2)-2*r)/k
  let m := h*a*b*v
  let z := 2*((h+a+b+v)*(1+m)+2*(h*a*(b+v)+b*v*(h+a)))/(1-m)^2
  let L := [0,h,a,b,z]
  let out := L.map (rotation v)
  k ≠ 0 → s-2 ≠ 0 → s+2 ≠ 0 → 4-s^2 ≠ 0 → 1-m ≠ 0 →
  (∀ x ∈ L, 1+v*x ≠ 0) → Ordinary out →
  1-rotation v 0*rotation v h ≠ 0 → 1-rotation v a*rotation v b ≠ 0 →
  Tuple 5 out ∧ (rotation v 0+rotation v h)/(1-rotation v 0*rotation v h) =
    (rotation v a+rotation v b)/(1-rotation v a*rotation v b)

def RotatedMate : Prop := ∀ h a v z : ℚ,
  let b := mate h a
  let z' := mate h z
  let L := [0,h,a,b,z,z']
  let out := L.map (rotation v)
  IsSquare (1+h^2) → IsSquare (1+v^2) → Tuple 5 [h,a,b,v,z] →
  1+h*a ≠ 0 → 1+h*z ≠ 0 → (∀ x ∈ L, 1+v*x ≠ 0) → Ordinary out →
  (Tuple 6 out ↔ IsSquare (1+v*z') ∧ IsSquare (1+z*z'))

