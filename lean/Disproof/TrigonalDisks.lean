import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
namespace TrigonalDisks
set_option maxHeartbeats 0

abbrev Z7 := ZMod 7
abbrev Jet := Fin 5 → Z7
private def one : Jet := ![1,0,0,0,0]
private def mul (a b : Jet) : Jet := ![a 0*b 0,a 0*b 1+a 1*b 0,a 0*b 2+a 1*b 1+a 2*b 0,
  a 0*b 3+a 1*b 2+a 2*b 1+a 3*b 0,a 0*b 4+a 1*b 3+a 2*b 2+a 3*b 1+a 4*b 0]
private def pow (a : Jet) : ℕ → Jet
  | 0 => one
  | n+1 => mul a (pow a n)

structure Disk where
  invertX : Bool
  invertY : Bool
  yParam : Bool
  x : Jet
  y : Jet
  indices : Fin 4 → Fin 5
  inverse : Matrix (Fin 4) (Fin 4) Z7

private def disks : Fin 14 → Disk := ![⟨false, false, false, ![6, 1, 0, 0, 0], ![5, 6, 5, 1, 5], ![0, 1, 2, 3], ![![1, 1, 4, 4], ![0, 0, 5, 4], ![0, 1, 2, 5], ![0, 0, 4, 1]]⟩,
  ⟨false, false, false, ![0, 1, 0, 0, 0], ![4, 5, 3, 0, 6], ![0, 1, 2, 3], ![![1, 0, 1, 3], ![0, 0, 5, 1], ![0, 1, 3, 3], ![0, 0, 0, 5]]⟩,
  ⟨false, true, true, ![0, 0, 3, 5, 0], ![0, 1, 0, 0, 0], ![0, 1, 2, 3], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 5], ![0, 0, 5, 0]]⟩,
  ⟨false, false, false, ![3, 1, 0, 0, 0], ![6, 4, 2, 6, 4], ![0, 1, 2, 3], ![![1, 4, 2, 5], ![0, 0, 6, 4], ![0, 1, 0, 4], ![0, 0, 1, 2]]⟩,
  ⟨false, false, false, ![4, 1, 0, 0, 0], ![3, 5, 6, 1, 0], ![0, 1, 2, 3], ![![1, 3, 2, 5], ![0, 0, 1, 2], ![0, 1, 5, 0], ![0, 0, 2, 2]]⟩,
  ⟨false, false, false, ![4, 1, 0, 0, 0], ![6, 5, 4, 4, 3], ![0, 1, 2, 3], ![![1, 3, 3, 4], ![0, 0, 2, 0], ![0, 1, 6, 5], ![0, 0, 1, 6]]⟩,
  ⟨false, true, false, ![4, 1, 0, 0, 0], ![0, 4, 4, 2, 6], ![0, 1, 2, 3], ![![0, 0, 5, 1], ![1, 3, 1, 6], ![0, 0, 5, 4], ![0, 1, 5, 2]]⟩,
  ⟨false, false, true, ![6, 0, 1, 6, 3], ![2, 1, 0, 0, 0], ![0, 1, 2, 3], ![![1, 5, 6, 5], ![0, 1, 1, 1], ![0, 0, 6, 5], ![0, 0, 1, 1]]⟩,
  ⟨false, false, false, ![1, 1, 0, 0, 0], ![2, 6, 1, 1, 4], ![0, 1, 2, 3], ![![1, 6, 1, 3], ![0, 0, 1, 0], ![0, 1, 5, 3], ![0, 0, 3, 4]]⟩,
  ⟨false, false, false, ![1, 1, 0, 0, 0], ![5, 5, 6, 5, 2], ![0, 1, 2, 3], ![![1, 6, 6, 4], ![0, 0, 1, 6], ![0, 1, 4, 4], ![0, 0, 4, 5]]⟩,
  ⟨false, false, false, ![1, 1, 0, 0, 0], ![6, 6, 2, 4, 2], ![0, 1, 2, 3], ![![1, 6, 4, 5], ![0, 0, 6, 6], ![0, 1, 5, 3], ![0, 0, 3, 2]]⟩,
  ⟨true, false, false, ![0, 1, 0, 0, 0], ![2, 5, 1, 3, 5], ![0, 1, 2, 4], ![![0, 1, 5, 5], ![0, 0, 5, 6], ![1, 0, 6, 4], ![0, 0, 4, 5]]⟩,
  ⟨true, false, false, ![0, 1, 0, 0, 0], ![5, 6, 6, 0, 4], ![0, 1, 2, 3], ![![0, 1, 6, 6], ![0, 0, 0, 6], ![1, 0, 5, 2], ![0, 0, 6, 1]]⟩,
  ⟨true, true, false, ![0, 1, 0, 0, 0], ![0, 2, 1, 5, 6], ![0, 1, 2, 3], ![![0, 0, 6, 3], ![0, 1, 1, 5], ![0, 0, 3, 1], ![1, 0, 0, 0]]⟩]

private def mon (d : Disk) (m i j : ℕ) := mul (pow d.x (if d.invertX then m-i else i))
  (pow d.y (if d.invertY then m-j else j))

private def coefficients : List (ℕ × ℕ × ℤ) := [(2,3,1),(1,3,-4),(3,2,3),(2,2,4),(1,2,-80),(3,1,84),
    (2,1,-576),(1,1,1024),(0,1,-1024),(3,0,576),(2,0,-6016),(1,0,20480),(0,0,-24576)]

private def expansion (d : Disk) : Jet := fun t =>
  (coefficients.map (fun (i,j,c) => (c:Z7)*mon d 3 i j t)).sum

def equation (k r l w : Z7) :=
  (coefficients.map (fun (i,j,c) => (c:Z7)*k^i*r^(3-i)*l^j*w^(3-j))).sum

private def cols (d : Disk) : Matrix (Fin 4) (Fin 4) Z7 :=
  fun i j => mon d 1 (j.val / 2) (j.val % 2) (d.indices i)

theorem jets_and_minors : ∀ i : Fin 14, let d := disks i
    expansion d=0 ∧ (if d.yParam then d.y else d.x) 1=1 ∧ d.inverse*cols d=1 := by decide +kernel

private def homogeneous : Option Z7 → Z7 × Z7
  | none => (1,0)
  | some a => (a,1)

private def centre (invert : Bool) (x : Z7) : Option Z7 := if invert then none else some x

private def pointOf (i : Fin 14) : Option Z7 × Option Z7 :=
  let d := disks i
  (centre d.invertX (d.x 0), centre d.invertY (d.y 0))

theorem distinct_centres : (∀ i j : Fin 14, pointOf i=pointOf j → i=j) ∧
    (∀ i : Fin 14, let d := disks i; (d.invertX=true → d.x 0=0) ∧ (d.invertY=true → d.y 0=0)) := by
  decide +kernel

theorem all_residues : ∀ x y : Option Z7, let (a,b) := homogeneous x; let (c,e) := homogeneous y
    equation a b c e=0 ↔ ∃ i : Fin 14,
      centre (disks i).invertX ((disks i).x 0)=x ∧ centre (disks i).invertY ((disks i).y 0)=y := by
  decide +kernel

end TrigonalDisks
