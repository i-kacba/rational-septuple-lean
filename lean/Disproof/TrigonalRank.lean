import Disproof.Trigonal568

/-! A first-order divisor certificate on the common genus-four curve, over ℤ/25. -/
namespace TrigonalRank

set_option maxHeartbeats 0
abbrev Jet := Fin 4 → ZMod 25

private def one : Jet := ![1,0,0,0]
private def times (a b : Jet) : Jet := ![a 0*b 0, a 0*b 1+a 1*b 0,
  a 0*b 2+a 1*b 1+a 2*b 0, a 0*b 3+a 1*b 2+a 2*b 1+a 3*b 0]
private def power (a : Jet) : ℕ → Jet
  | 0 => one
  | k+1 => times (power a k) a

structure Disk where
  x : Jet
  y : Jet
  reciprocalY : Bool
  orders : Fin 3 → ℕ

private def disks : Fin 7 → Disk := ![
  ⟨![17,15,19,9], ![9,1,0,0], false, ![2,0,1]⟩,
  ⟨![0,1,0,0], ![1,5,2,0], false, ![0,2,0]⟩,
  ⟨![0,0,0,0], ![0,1,0,0], true, ![0,0,1]⟩,
  ⟨![22,1,0,0], ![17,22,0,0], false, ![1,0,0]⟩,
  ⟨![4,1,0,0], ![21,23,0,0], false, ![0,1,0]⟩,
  ⟨![4,1,0,0], ![17,23,0,0], false, ![0,0,1]⟩,
  ⟨![6,1,0,0], ![13,12,23,20], false, ![0,0,3]⟩]

private def mon (d : Disk) (m i j : ℕ) : Jet :=
  times (power d.x i) (power d.y (if d.reciprocalY then m-j else j))

private def curve (d : Disk) : Jet :=
  let terms : List (ℕ × ℕ × ℤ) := [(2,3,1),(1,3,-4),(3,2,3),(2,2,4),(1,2,-80),
    (3,1,84),(2,1,-576),(1,1,1024),(0,1,-1024),(3,0,576),(2,0,-6016),(1,0,20480),(0,0,-24576)]
  fun k => (terms.map (fun (i,j,c) => (c:ZMod 25)*mon d 3 i j k)).sum

private def sections (d : Disk) : Fin 3 → Jet := ![
  mon d 0 0 0 + 2 • mon d 0 1 0, mon d 1 0 0 + 4 • mon d 1 0 1,
  mon d 1 0 0 + 3 • mon d 1 1 1]

private def length (d : Disk) := d.orders 0 + d.orders 1 + d.orders 2

/-- Six affine points and one point in the reciprocal ordinate chart. -/
theorem support_points : Trigonal568.canonical (-8) (-16) 1=0 ∧
    Trigonal568.canonical 0 (-24) 1=0 ∧ Trigonal568.canonical (16/3) (-8) 1=0 ∧
    Trigonal568.canonical 4 (-4) 1=0 ∧ Trigonal568.canonical 4 (-8) 1=0 ∧
    Trigonal568.canonical 6 (-12) 1=0 ∧ (0:ℚ)^2-4*0=0 := by norm_num [Trigonal568.canonical]

/-- Jets solve the curve at the required orders. The uniformizer is x or y
with a nonzero transverse derivative. -/
theorem jet_certificate : ∀ i : Fin 7, let d := disks i
    (∀ k : Fin 4, k.val ≤ length d → curve d k=0) ∧
    (∀ j : Fin 3, ∀ k : Fin 4, k.val≤d.orders j →
      ((sections d j k).val % 5 = 0 ↔ k.val < d.orders j)) := by decide +kernel

private def defect (d : Disk) (j : Fin 3) : Jet :=
  let r : Jet := fun t => if t.val < d.orders j then (((sections d j t).val / 5 : ℕ) : ZMod 25) else 0
  times r (times (sections d (j+1)) (sections d (j+2)))

private def indices : Fin 12 → Fin 7 × Fin 4 :=
  ![(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0),(6,1),(6,2)]

def reductions : Matrix (Fin 12) (Fin 9) (ZMod 5) := fun i j =>
  let (k,t) := indices i
  ((mon (disks k) 2 (j.val / 3) (j.val % 3) t).val : ZMod 5)

def defects : Matrix (Fin 12) (Fin 3) (ZMod 5) := fun i j =>
  let (k,t) := indices i
  ((defect (disks k) j t).val : ZMod 5)

def dual : Matrix (Fin 3) (Fin 12) (ZMod 5) :=
  ![![4,1,0,3,2,3,4,1,0,3,0,4], ![3,0,0,2,2,1,0,4,0,1,0,3], ![1,4,3,1,4,3,1,2,4,1,0,2]]

theorem dual_certificate : dual*reductions=0 ∧ dual*defects=1 := by decide +kernel

theorem independent_mod_sections (v : Fin 3 → ZMod 5) (q : Fin 9 → ZMod 5)
    (h : defects.mulVec v = reductions.mulVec q) : v=0 := by
  have e := congrArg (Matrix.mulVec dual) h
  simpa only [Matrix.mulVec_mulVec,dual_certificate.1,dual_certificate.2,
    Matrix.one_mulVec, Matrix.zero_mulVec] using e

end TrigonalRank
