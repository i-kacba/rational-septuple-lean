import Mathlib

namespace MirrorPlacement

abbrev Block := List (Fin 7)
abbrev Row := List Block

def bottom (a b c : Bool) : Fin 7 → Bool := ![true,a,!a,b,!b,c,!c]

def countOK (f : Fin 7 → Bool) (B : Block) : Bool :=
  let n := (B.filter f).length
  n == 2 || (B.length == 5 && n == 4)

def nested (r : Row) : Bool :=
  r.any fun q => q.length == 4 && r.any fun p => p.length == 5 && q.all (p.contains ·)

def commonPair (r : Row) : Bool :=
  ([[1,2],[3,4],[5,6]] : List Block).any fun p => r.all fun q => p.all (q.contains ·)

/-- Rows use the implied anchored-mate R5 marks as in the incidence certificates. -/
def obstructed : List Row := [
  [[0,1,2,3],[1,3,4,5],[1,2,4,5,6]],
  [[0,1,2,3],[1,3,4,5],[1,3,4,5,6]],
  [[0,1,3,5],[1,2,3,6],[1,3,4,5,6]],
  [[0,1,3,5],[1,2,3,4,6],[1,2,4,5,6]],
  [[1,2,3,5],[0,1,3,4,5],[0,1,3,5,6],[0,2,3,4,6],[0,2,4,5,6]],
  [[1,2,3,5],[0,1,3,4,5],[0,1,3,5,6],[0,2,3,4,6],[0,2,4,5,6]],
  [[1,2,3,5],[0,1,3,4,6],[0,1,4,5,6],[0,2,3,4,5],[0,2,3,5,6]]]

theorem integral_placements : obstructed.all (fun r => !commonPair r) = true := by decide

theorem nonintegral_placements (a b c : Bool) :
    obstructed.all (fun r => nested r || !r.all (countOK (bottom a b c))) = true := by
  cases a <;> cases b <;> cases c <;> decide

/-- Only the nested row has a surviving placement after the size test alone. -/
theorem unique_nested_placement :
    ([true,false].flatMap fun a => [true,false].flatMap fun b => [true,false].map fun c =>
      obstructed.map (fun r => r.all (countOK (bottom a b c)))).flatten.count true = 1 := by decide

/-- Reductions of the pair-split R4 equation, clearing the scale on each large entry. -/
theorem one_large (l A B C D : ZMod 2) (hl : l=0) (ha : A=1) :
    (A+l^2*(B-C-D))^2 ≠ 4*l^2*(1+A*B)*(1+l^2*C*D) := by simp [hl,ha]

theorem three_large (l A B C D : ZMod 2) (hl : l=0) (ha : A=1) (hb : B=1) (hc : C=1) :
    (A+B-C-l^2*D)^2 ≠ 4*(l^2+A*B)*(1+C*D) := by subst_vars; decide +revert

/-- k is λ/2, even since the strong anchor has valuation at most −2. -/
theorem four_large (k l A B C D : ZMod 2) (hk : k=0) (hl : l=0)
    (ha : A=1) (hb : B=1) (hc : C=1) (hd : D=1) :
    k^2*(A+B-C-D)^2 ≠ (l^2+A*B)*(l^2+C*D) := by subst_vars; decide

theorem integral_no_units (a b c : ZMod 16) :
    (4*a)^2 ≠ 4*(1+4*b+4*c) := by intro h; ring_nf at h; rw [show (16 : ZMod 16)=0 by decide] at h; simp at h; exact (by decide : (0 : ZMod 16) ≠ 4) h

theorem integral_one_unit (s e f : ZMod 2) (h : s=1) : s^2 ≠ 4*(1+e+f) := by
  subst s; decide +revert

end MirrorPlacement
