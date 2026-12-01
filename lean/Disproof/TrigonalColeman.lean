import Disproof.TrigonalSections
import Disproof.TrigonalTheta

namespace TrigonalColeman
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Jet := Array ℕ
private def atJ (a : Jet) (i : ℕ) := a[i]?.getD 0
private def build (l : ℕ) (f : ℕ → ℕ) : Jet := (Array.range l).map f
private def mul (n l : ℕ) (a b : Jet) : Jet := build l fun j =>
  ((List.range (j+1)).foldl (fun s i => s + atJ a i * atJ b (j-i)) 0) % n
private def power (n l : ℕ) (a : Jet) : ℕ → Jet
  | 0 => #[1]
  | k+1 => mul n l a (power n l a k)
private def addScaled (n l c : ℕ) (a b : Jet) : Jet :=
  build l fun i => (atJ a i + c*atJ b i) % n

structure Chart where
  p : ℕ
  point : Fin 14
  length : ℕ
  ix : Bool
  iy : Bool
  swap : Bool
  x : Jet
  y : Jet
  inv : Jet
deriving Inhabited

structure Cut where
  p : ℕ
  cutId : ℕ
  point : Fin 14
  d : ℕ
  e : ℕ
  m : ℕ
  coeff : Jet
  quotient : Jet
  residues : Jet
deriving Inhabited

private def digits (p : ℕ) := if p=3 then 3 else 2
private def idx (b : Bool) (d i : ℕ) := if b then d-i else i
private def raw (z : Chart) (a b : ℕ) : Jet :=
  let n := z.p^(digits z.p+1)
  mul n z.length (power n z.length z.x a) (power n z.length z.y b)
private def mon (z : Chart) (d e a b : ℕ) : Jet :=
  raw z (idx z.ix d a) (idx z.iy e b)
private def omega (z : Chart) (j : ℕ) : Jet :=
  mul (z.p^(digits z.p+1)) z.length z.inv (mon z 1 1 (j/2) (j%2))

private def terms : List (ℕ × ℕ × ℤ) := [(2,3,1),(1,3,-4),(3,2,3),(2,2,4),(1,2,-80),(3,1,84),
  (2,1,-576),(1,1,1024),(0,1,-1024),(3,0,576),(2,0,-6016),(1,0,20480),(0,0,-24576)]

private def centre (n p : ℕ) (recip : Bool) (q : ℤ × ℤ) (t : ℕ) : Bool :=
  let (a,b) := if recip then q.swap else q
  decide (b % p ≠ 0 ∧ (a-b*(t:ℤ)) % n = 0)

private def validChart (z : Chart) : Bool := Id.run do
  let l := z.length
  let n := z.p^(digits z.p+1)
  let mut f : Jet := #[]
  let mut der : Jet := #[]
  for (i,j,c) in terms do
    let a := idx z.ix 3 i
    let b := idx z.iy 3 j
    let t := (c % (n:ℤ)).toNat
    f := addScaled n l t f (raw z a b)
    der := if z.swap then addScaled n l (t*a) der (raw z (a-1) b)
           else addScaled n l (t*b) der (raw z a (b-1))
  let sign := if (z.ix ^^ z.iy ^^ z.swap) then n-1 else 1
  let t := if z.swap then z.y else z.x
  let q := TrigonalSections.points z.point
  return centre n z.p z.ix q.1 (atJ z.x 0) && centre n z.p z.iy q.2 (atJ z.y 0) &&
    t == build l (fun i => if i=0 then atJ t 0 else if i=1 then 1 else 0) &&
    f == build l (fun _ => 0) && mul n l der z.inv == build l (fun i => if i=0 then sign else 0)

-- DATA
private def charts : Array Chart := #[
  ⟨3,0,4,false,false,false,#[73,1,0,0],#[65,49,62,23],#[62,25,8,45]⟩,
  ⟨3,1,8,false,false,false,#[0,1,0,0,0,0,0,0],#[57,5,37,74,23,29,2,44],#[14,53,52,42,19,38,20,17]⟩,
  ⟨3,2,4,false,true,true,#[0,0,68,29],#[0,1,0,0],#[20,5,30,69]⟩,
  ⟨3,3,4,true,false,true,#[66,75,51,27],#[73,1,0,0],#[19,70,45,70]⟩,
  ⟨3,4,4,false,false,false,#[4,1,0,0],#[77,79,80,71],#[56,28,35,33]⟩,
  ⟨3,5,4,false,false,false,#[4,1,0,0],#[73,79,41,30],#[25,67,60,66]⟩,
  ⟨3,6,4,false,true,false,#[4,1,0,0],#[0,76,76,51],#[19,0,3,47]⟩,
  ⟨3,7,4,false,false,false,#[6,1,0,0],#[69,44,46,23],#[17,2,79,57]⟩,
  ⟨3,8,4,false,false,false,#[8,1,0,0],#[69,80,71,19],#[28,23,20,9]⟩,
  ⟨3,9,4,false,false,false,#[8,1,0,0],#[65,79,10,43],#[67,51,37,69]⟩,
  ⟨3,10,8,false,false,false,#[8,1,0,0,0,0,0,0],#[73,80,61,24,25,74,13,6],#[67,7,24,3,35,47,13,22]⟩,
  ⟨3,11,4,true,false,true,#[0,57,21,3],#[69,1,0,0],#[56,21,2,41]⟩,
  ⟨3,12,4,true,false,true,#[0,33,36,78],#[65,1,0,0],#[50,56,31,80]⟩,
  ⟨3,13,4,true,true,true,#[0,78,45,72],#[0,1,0,0],#[80,28,56,12]⟩,
  ⟨5,0,6,false,false,true,#[117,65,94,109,119,14],#[109,1,0,0,0,0],#[112,6,107,63,11,84]⟩,
  ⟨5,1,6,false,false,false,#[0,1,0,0,0,0],#[101,5,2,8,29,120],#[26,73,64,60,8,98]⟩,
  ⟨5,2,4,false,true,true,#[0,0,119,101],#[0,1,0,0],#[31,5,118,6]⟩,
  ⟨5,3,4,false,false,false,#[47,1,0,0],#[117,122,48,18],#[109,0,76,53]⟩,
  ⟨5,4,4,false,false,false,#[4,1,0,0],#[121,123,124,47],#[104,52,65,83]⟩,
  ⟨5,5,4,false,false,false,#[4,1,0,0],#[117,123,63,109],#[21,99,86,41]⟩,
  ⟨5,6,4,false,true,false,#[4,1,0,0],#[0,86,86,65],#[84,0,31,100]⟩,
  ⟨5,7,9,false,false,false,#[6,1,0,0,0,0,0,0,0],#[113,87,123,95,9,75,75,120,94],#[24,98,85,121,35,87,79,108,23]⟩,
  ⟨5,8,4,false,false,false,#[8,1,0,0],#[113,124,47,84],#[52,30,48,86]⟩,
  ⟨5,9,4,false,false,false,#[8,1,0,0],#[109,123,78,82],#[99,82,56,52]⟩,
  ⟨5,10,4,false,false,false,#[8,1,0,0],#[117,124,94,123],#[99,13,21,112]⟩,
  ⟨5,11,4,true,false,false,#[0,1,0,0],#[113,63,42,116],#[52,27,71,85]⟩,
  ⟨5,12,4,true,false,false,#[0,1,0,0],#[109,94,2,34],#[73,112,61,83]⟩,
  ⟨5,13,4,true,true,false,#[0,1,0,0],#[0,83,82,52],#[42,103,19,19]⟩,
  ⟨7,0,15,false,false,false,#[335,1,0,0,0,0,0,0,0,0,0,0,0,0,0],#[327,69,236,85,341,87,339,325,58,233,94,268,331,79,204],#[96,255,172,205,335,274,145,73,250,24,136,175,256,121,138]⟩,
  ⟨7,1,9,false,false,false,#[0,1,0,0,0,0,0,0,0],#[319,5,115,182,188,325,117,315,130],#[206,274,85,122,235,190,230,226,332]⟩,
  ⟨7,2,4,false,true,true,#[0,0,87,5],#[0,1,0,0],#[257,5,211,198]⟩,
  ⟨7,3,4,false,false,false,#[234,1,0,0],#[335,340,44,188],#[139,0,215,16]⟩,
  ⟨7,4,4,false,false,false,#[4,1,0,0],#[339,341,342,43],#[138,69,172,253]⟩,
  ⟨7,5,4,false,false,false,#[4,1,0,0],#[335,341,172,214],#[205,137,34,163]⟩,
  ⟨7,6,4,false,true,false,#[4,1,0,0],#[0,193,193,331],#[134,0,207,87]⟩,
  ⟨7,7,6,false,false,true,#[6,21,134,160,248,150],#[331,1,0,0,0,0],#[69,73,106,327,69,139]⟩,
  ⟨7,8,6,false,false,false,#[8,1,0,0,0,0],#[331,342,43,134,207,52],#[69,257,178,317,34,238]⟩,
  ⟨7,9,4,false,false,false,#[8,1,0,0],#[327,341,300,75],#[137,326,120,149]⟩,
  ⟨7,10,4,false,false,false,#[8,1,0,0],#[335,342,86,284],#[137,103,45,220]⟩,
  ⟨7,11,4,true,false,false,#[0,1,0,0],#[331,250,281,234],#[200,266,5,333]⟩,
  ⟨7,12,4,true,false,false,#[0,1,0,0],#[327,125,314,329],#[143,39,99,165]⟩,
  ⟨7,13,4,true,true,false,#[0,1,0,0],#[0,114,113,187],#[229,82,324,136]⟩]

private def cuts : Array Cut := #[
  ⟨3,0,0,1,1,1,#[0,1,1,0],#[2,4,6],#[19,2,13,2]⟩,
  ⟨3,0,1,1,1,2,#[0,1,1,0],#[10,18,22,26,16,2],#[23,16,5,24]⟩,
  ⟨3,0,10,1,1,2,#[0,1,1,0],#[0,0,0,0,0,0],#[0,0,0,0]⟩,
  ⟨3,0,13,1,1,1,#[0,1,1,0],#[0,0,0],#[0,0,0,0]⟩,
  ⟨5,0,0,1,0,2,#[1,2],#[19,18,8,5],#[5,18,20,1]⟩,
  ⟨5,0,3,1,0,1,#[1,2],#[22,0],#[23,11,16,12]⟩,
  ⟨5,1,1,0,1,2,#[1,4],#[7,10,21,1],#[6,1,7,12]⟩,
  ⟨5,1,4,0,1,1,#[1,4],#[16,17],#[19,19,16,16]⟩,
  ⟨5,2,0,1,1,1,#[1,0,0,3],#[17,19],#[14,6,13,2]⟩,
  ⟨5,2,2,1,1,1,#[1,0,0,3],#[0,0],#[0,0,0,0]⟩,
  ⟨5,2,5,1,1,1,#[1,0,0,3],#[3,0],#[23,11,7,24]⟩,
  ⟨5,2,7,1,1,3,#[1,0,0,3],#[8,20,16,2,11,22],#[14,1,13,22]⟩,
  ⟨7,0,0,1,0,1,#[1,1],#[48,0],#[16,31,26,32]⟩,
  ⟨7,0,7,1,0,2,#[1,1],#[15,11,22,28],#[6,32,29,10]⟩,
  ⟨7,1,1,1,1,3,#[1,5,1,4],#[33,38,16,13,35,31],#[42,10,21,40]⟩,
  ⟨7,1,6,1,1,1,#[1,5,1,4],#[22,13],#[35,15,42,32]⟩,
  ⟨7,1,10,1,1,1,#[1,5,1,4],#[46,14],#[44,19,30,33]⟩,
  ⟨7,1,12,1,1,1,#[1,5,1,4],#[47,3],#[7,35,29,19]⟩,
  ⟨7,2,0,2,1,5,#[1,2,5,4,5,6],#[48,17,9,35,23,48,42,34,46,27],#[32,31,19,33]⟩,
  ⟨7,2,3,2,1,1,#[1,2,5,4,5,6],#[32,10],#[24,32,37,33]⟩,
  ⟨7,2,8,2,1,2,#[1,2,5,4,5,6],#[28,44,9,9],#[47,38,19,31]⟩,
  ⟨7,2,12,2,1,1,#[1,2,5,4,5,6],#[17,26],#[28,42,30,31]⟩]

private def lookup (p : ℕ) (i : Fin 14) : Chart :=
  charts[(if p=3 then 0 else if p=5 then 14 else 28)+i.val]!

private def validCut (c : Cut) : Bool := Id.run do
  let z := lookup c.p c.point
  let m := c.m
  let n := c.p^(digits c.p)
  let l := c.quotient.size
  let h := (Array.range c.coeff.size).foldl (fun s i => addScaled (c.p*n) z.length
    (atJ c.coeff i) s (mon z c.d c.e (i/(c.e+1)) (i%(c.e+1)))) #[]
  let a := build l (fun i => if i < m then atJ h i / c.p else 0)
  let b := build l (fun i => atJ h (i+m) % n)
  let v := c.quotient
  let v2 := mul n l v v
  let v3 := mul n l v2 v
  let logs := build l fun i =>
    let term (j : ℕ) (u : Jet) := if i+j*m≥l then atJ u (i+j*m-l) else 0
    (term 1 v + (n-(c.p*((n+1)/2))%n)*term 2 v2 + (if c.p=3 then 3*term 3 v3 else 0))%n
  let res := build 4 fun j => atJ (mul n l logs (omega z j)) (l-1)
  return z.p==c.p && z.point==c.point && l==(if c.p=3 then 3 else 2)*m && z.length≥l+m &&
    (Array.range m).all (fun i => atJ h i % c.p == 0) && atJ h m % c.p != 0 &&
    mul n l b v == a && res == c.residues

theorem checked_charts : charts.all validChart = true := by decide +kernel
theorem checked_residues : cuts.all validCut = true := by decide +kernel

private def integrate (z : Chart) (t j : ℕ) : ℕ :=
  let w := omega z j
  let n := z.p^(digits z.p)
  (t*atJ w 0 + z.p*((n+1)/2)*t^2*atJ w 1 + (if z.p=3 then 3*t^3*atJ w 2 else 0))%n

private def vector (p sec j : ℕ) : ℕ :=
  if p=3 ∧ sec<2 then
    if sec=0 then integrate (lookup 3 1) 2 j else integrate (lookup 3 0) 4 j
  else (cuts.foldl (fun s c => if c.p=p ∧ c.cutId+(if p=3 then 2 else 0)=sec then
      s+atJ c.residues j else s) 0) % (p^digits p)

private def ann (p : ℕ) : Jet := if p=3 then #[3,1,10,0] else if p=5 then #[1,13,10,20] else #[1,40,22,4]
private def dot (a b : Jet) := (Array.range a.size).foldl (fun s i => s+atJ a i*atJ b i) 0
private def rows (p : ℕ) := (Array.range 3).map fun i => build 4 (vector p i)

theorem first_logs : rows 3 = #[#[1,18,6,24],#[8,25,14,25],#[15,18,18,26]] ∧
    rows 5 = #[#[3,4,11,13],#[0,20,23,3],#[1,18,8,23]] ∧
    rows 7 = #[#[22,14,6,42],#[30,30,24,26],#[33,45,7,30]] := by decide +kernel

private def det3 (a b c d e f g h i : ℤ) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
private def independent (p : ℕ) := (List.range 4).any fun drop => Id.run do
  let cs := ((List.range 4).filter (· != drop)).toArray
  let v (i j : ℕ) : ℤ := vector p i cs[j]!
  return det3 (v 0 0) (v 0 1) (v 0 2) (v 1 0) (v 1 1) (v 1 2) (v 2 0) (v 2 1) (v 2 2) % p != 0

theorem primitive_kernels : [3,5,7].all (fun p => independent p &&
    (rows p).all (fun v => dot (ann p) v % (p^digits p)==0)) = true := by decide +kernel

private def coefficients (z : Chart) : Jet :=
  let n := z.p^(digits z.p)
  let tr := build 3 fun t => dot (ann z.p) (build 4 fun j => atJ (omega z j) t) % n
  #[atJ tr 0,z.p*((n+1)/2)*atJ tr 1%n,if z.p=3 then 3*atJ tr 2%n else 0]

private def eval3 (c : Jet) (t : ℕ) := t*(atJ c 0+t*(atJ c 1+t*atJ c 2))
private def deriv3 (c : Jet) (t : ℕ) := atJ c 0+2*t*atJ c 1+3*t^2*atJ c 2
private def known (p : ℕ) (i : Fin 14) (t : ℕ) := t==0 || (p==3 && ((i==0 && t==1) || (i==1 && t==2)))
private def possible (p i t : ℕ) : Bool := if p=3 then (i==1 && t==1) || (i==13 && (t==0 || t==2))
  else if p=5 then [7,8,12,13].contains i else [6,10,12].contains i

private def checkDisk (z : Chart) : Bool := Id.run do
  let p := z.p
  if p=3 ∧ (z.point=4 ∨ z.point=7) then return true
  let c := coefficients z
  let v := if atJ c 0 % p == 0 then p else 1
  let red := c.map (· / v)
  return c.all (fun a => a%v==0) && (Array.range p).all fun t =>
    eval3 red t % p != 0 || (known p z.point t && deriv3 red t % p != 0) || possible p z.point.val t

theorem local_root_tests : charts.all checkDisk = true := by decide +kernel

private def P1 {p : ℕ} (a : Option (ZMod p)) : ZMod p × ZMod p :=
  match a with | none => (1,0) | some x => (x,1)

private def covers (p : ℕ) : Prop := ∀ a b : Option (ZMod p),
  TrigonalSections.curve (P1 a).1 (P1 a).2 (P1 b).1 (P1 b).2 = 0 → ∃ j : Fin 14,
    let q := TrigonalSections.points j
    ((q.1.1 : ZMod p)*(P1 a).2=(q.1.2 : ZMod p)*(P1 a).1) ∧
    ((q.2.1 : ZMod p)*(P1 b).2=(q.2.2 : ZMod p)*(P1 b).1)

theorem all_centres : covers 3 ∧ covers 5 ∧ covers 7 := by unfold covers; decide +kernel


abbrev ZMat := Matrix (Fin 3) (Fin 3) ℤ
private def cpoint (i : Fin 16) (j : Fin 3) := TrigonalSections.coordinates i j.castSucc
def lattice (p : ℕ) : ZMat := fun i j =>
  if p=3 ∧ i.val<2 then
    if i=0 then cpoint 7 j-cpoint 1 j else cpoint 4 j-cpoint 0 j
  else Id.run do
    let cs := cuts.filter (fun c => c.p==p && c.cutId+(if p=3 then 2 else 0)==i.val)
    let a := cs[0]!
    return cs.foldl (fun s c => s+(c.m:ℤ)*cpoint (Fin.castLE (by decide) c.point) j) 0 -
      (a.d:ℤ)*cpoint 14 j-(a.e:ℤ)*cpoint 15 j

theorem determinant_indices : (lattice 3).det=1365 ∧ (lattice 5).det= -3249 ∧
    (lattice 7).det=6951 := by decide +kernel

theorem degrees_and_sections : [3,5,7].all (fun p => (Array.range (if p=3 then 1 else 3)).all
    (fun j => let cs := cuts.filter (fun c => c.p==p && c.cutId==j); let a:=cs[0]!
              cs.all (fun c => c.d==a.d && c.e==a.e && c.coeff==a.coeff) &&
              cs.foldl (fun total c => total+c.m) 0 == 3*(a.d+a.e))) = true := by decide +kernel

private def ord3 (p : ℕ) (j : Fin 3) := if p=5 then cpoint 5 j+cpoint 11 j-cpoint 1 j-cpoint 8 j
  else 2*cpoint 1 j+cpoint 3 j-cpoint 0 j-cpoint 4 j-cpoint 8 j

theorem third_multiples : ∀ j : Fin 3, 3*ord3 5 j = -2*lattice 5 1 j-lattice 5 2 j ∧
    3*ord3 7 j = -lattice 7 0 j+lattice 7 1 j := by decide +kernel

private def char5 : Fin 3 → ℤ := ![6,6,2]
private def char7 : Fin 3 → ℤ := ![0,1,1]
theorem reduction_characters : ∀ i : Fin 3, (lattice 5).mulVec char5 i % 9 = 0 ∧
    (lattice 7).mulVec char7 i % 3 = 0 := by decide +kernel

private def frameInv : Matrix (Fin 3) (Fin 3) (ZMod 9) := ![![1,0,6],![7,4,7],![6,0,8]]
private def cols : Fin 3 → ℕ := ![0,1,3]
theorem inverse_frame : (Matrix.of (fun i j : Fin 3 => (vector 3 i.val (cols j) : ZMod 9))) * frameInv = 1 := by
  decide +kernel

private def position (i : Fin 14) (t : ℕ) (j : Fin 3) : ZMod 9 :=
  let a : Fin 3 → ZMod 9 := fun v => integrate (lookup 3 i) t (cols v)
  let b := Matrix.vecMul a frameInv
  (cpoint (Fin.castLE (by decide) i) j : ZMod 9) + ∑ v, b v*(lattice 3 v j : ZMod 9)

private def evalChar (v : Fin 3 → ZMod 9) (c : Fin 3 → ℤ) := ∑ j, v j*(c j : ZMod 9)
private def residuesFor (p : ℕ) (c : Fin 3 → ℤ) := (List.finRange 14).filterMap fun i =>
  if possible p i.val 0 then some ((∑ j, cpoint (Fin.castLE (by decide) i) j*c j) % (if p=5 then 9 else 3)) else none

/-- Every unresolved ternary subdisk misses one of the good-prime characters. -/
theorem final_sieve : ∀ i : Fin 14, ∀ t : Fin 9, possible 3 i.val (t.val%3) = true →
    eval3 (coefficients (lookup 3 i)) t.val % 27 = 0 →
    ¬ ((evalChar (position i t.val) char5).val : ℤ) ∈ residuesFor 5 char5 ∨
    ¬ (((evalChar (position i t.val) char7).val%3) : ℤ) ∈ residuesFor 7 char7 := by decide +kernel

theorem canonical_parity : ∀ j : Fin 3, cpoint 14 j + cpoint 15 j =
    (![0,1,1] : Fin 3 → ℤ) j + 2*(![-17,4,5] : Fin 3 → ℤ) j := by decide +kernel

theorem reduced_change (x r y w : ℚ) : TrigonalSections.curve (4*x+4*r) r (4*y-12*w) w =
    1024*TrigonalTheta.curve x r y w := by unfold TrigonalSections.curve TrigonalTheta.curve; ring

end TrigonalColeman
