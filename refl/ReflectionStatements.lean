import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Exact proof targets. A definition of type `Prop` specifies a claim without asserting it. -/
namespace ReflectionStatements

def Ordinary (L : List ℚ) : Prop := L.Nodup ∧ ∀ x ∈ L, x ≠ 0
def Tuple (n : ℕ) (L : List ℚ) : Prop :=
  DiophantineTuple.IsRationalDiophantineTuple L.toFinset ∧ L.toFinset.card = n
def Raw (L : List ℚ) : Prop :=
  (∀ x ∈ L, IsSquare (1-x^2)) ∧ L.Pairwise (fun x y => IsSquare (1-x*y))
def Signed3 (a b c : ℚ) : Prop :=
  Raw [a,b,c] ∧ IsSquare (1+a*b) ∧ IsSquare (1+a*c) ∧ IsSquare (1+b*c)
def C (u : ℚ) : ℚ := (u^2-1)/(1+u^2)
def K (u : ℚ) : ℚ := 2*u/(1+u^2)
def D (u : ℚ) : ℚ := (1+u^2)/2
def M (u v : ℚ) : ℚ := (u^2+v^2)/2
def mate (h x : ℚ) : ℚ := (h-x)/(1+h*x)
def coord (s k x : ℚ) : ℚ := (s+x)/k
def entries (s k : ℚ) (L : List ℚ) : List ℚ :=
  let xs := L.map (coord s k)
  [s/k] ++ xs ++ xs.map (mate (s/k))
def chart (s k : ℚ) (L : List ℚ) : Prop :=
  k ≠ 0 ∧ ∀ x ∈ L, 1+(s/k)*coord s k x ≠ 0
def plusTests (s : ℚ) (L : List ℚ) : Prop :=
  (∀ x ∈ L, IsSquare (1+s*x)) ∧ L.Pairwise (fun x y => IsSquare (1+s*(x+y)+x*y))

def AngularSeven : Prop := ∀ s k a b c : ℚ,
  let L := [a,b,c]
  s^2+k^2=1 → chart s k L → Ordinary (entries s k L) →
  (Tuple 7 (entries s k L) ↔ Raw L ∧ plusTests s L)

def TwistedNine : Prop := ∀ z u v w : ℚ, z ≠ 0 →
  let L := [C u,C v,C w]
  chart (C z) (K z) L → Ordinary (entries (C z) (K z) L) →
  (Tuple 7 (entries (C z) (K z) L) ↔
    [1/z,u,v,w].Pairwise (fun i j => IsSquare (M i j / (D i * D j))) ∧
    [u,v,w].Pairwise (fun i j => IsSquare (D (z*i*j) / (D z * D i * D j))))

def NineScaleTests : Prop := ∀ l u v w : ℚ,
  let B := [u,v,w]
  let L := B.map C
  chart (C l) (K l) L → Ordinary (entries (C l) (K l) L) →
  (Tuple 7 (entries (C l) (K l) L) ↔
    B.Pairwise (fun x y => IsSquare (M x y / (D x * D y))) ∧
    (∀ x ∈ B, IsSquare (D (l*x) / (D l * D x))) ∧
    B.Pairwise (fun x y => IsSquare (D (l*x*y) / (D l * D x * D y))))

def FixedTriangle : Prop := ∀ a b c x : ℚ, Raw [a,b,c] →
  (Raw [a,b,c,x] ↔ IsSquare (1-x^2) ∧ IsSquare (1-a*x) ∧
    IsSquare (1-b*x) ∧ IsSquare (1-c*x))

def TriangleCubic : Prop := ∀ a b c x : ℚ, a*b*c ≠ 0 →
  (IsSquare (1-a*x) ∧ IsSquare (1-b*x) ∧ IsSquare (1-c*x) ↔
    let U := -a*b*c*x
    IsSquare ((U+b*c)/(b*c)) ∧ IsSquare ((U+a*c)/(a*c)) ∧
    IsSquare ((U+a*b)/(a*b)) ∧
    ∃ Y : ℚ, Y^2=(U+a*b)*(U+a*c)*(U+b*c))

def r (a b : ℚ) : ℚ := (a-b)/(1-a*b)
def w (a b : ℚ) : ℚ := (a+b)/(1+a*b)
def FixedAnchor : Prop := ∀ a b c x k : ℚ,
  Raw [a,b,c,x] → k^2=1-a^2 → 1-a*b ≠ 0 → 1-a*c ≠ 0 →
  chart (-a) k [b,c,x] → Ordinary (entries (-a) k [b,c,x]) →
  (Tuple 7 (entries (-a) k [b,c,x]) ↔ IsSquare (1-a*(b+c)+b*c) ∧
    IsSquare (1-r a b*x) ∧ IsSquare (1-r a c*x))

def MovingAnchor : Prop := ∀ a b c x k : ℚ,
  Raw [a,b,c,x] → k^2=1-x^2 → 1+a*b ≠ 0 → 1+a*c ≠ 0 → 1+b*c ≠ 0 →
  chart (-x) k [a,b,c] → Ordinary (entries (-x) k [a,b,c]) →
  (Tuple 7 (entries (-x) k [a,b,c]) ↔
    [a,b,c].Pairwise (fun i j => IsSquare ((1+i*j)*(1-w i j*x))))

def J (a b c : ℚ) : ℚ := 1+a*b+a*c+b*c
def N (a b c : ℚ) : ℚ := a+b+c+a*b*c
def signedOut (a b c P : ℚ) : List ℚ :=
  entries (N a b c / J a b c) (P / J a b c) [-a,-b,-c]
def signedChart (a b c P : ℚ) : Prop :=
  J a b c ≠ 0 ∧ P ≠ 0 ∧ chart (N a b c / J a b c) (P / J a b c) [-a,-b,-c]
def SignedSeven : Prop := ∀ a b c P : ℚ,
  Signed3 a b c → P^2=(1-a^2)*(1-b^2)*(1-c^2) → signedChart a b c P →
  1+b*c ≠ 0 → Ordinary (signedOut a b c P) →
  (Tuple 7 (signedOut a b c P) ↔ IsSquare (J a b c))

def regD (a b α β : ℚ) : ℚ := 2*α*β/(1-(a*b)^2)
def regBase (a b α β : ℚ) : Prop :=
  α^2=1-a^2 ∧ β^2=1-b^2 ∧ 1+a*b ≠ 0 ∧ 1-a*b ≠ 0 ∧
  IsSquare (1+a*b) ∧ IsSquare (1-a*b)
def RegularFour : Prop := ∀ a b α β : ℚ, regBase a b α β →
  let c := w a b
  let d := regD a b α β
  (Raw [a,b,c,d] ↔ IsSquare (1-d^2) ∧ IsSquare (1-c*d)) ∧
  (IsSquare (1-d^2) → Signed3 a b (-d))

def RegularSeven : Prop := ∀ a b α β : ℚ, regBase a b α β →
  let c := w a b
  let d := regD a b α β
  IsSquare (1-d^2) → ∃ e : ℚ, e^2=1-d^2 ∧
    ∀ e' : ℚ, e'^2=1-d^2 → let P := α*β*e'
      signedChart a b (-d) P → 1-b*d ≠ 0 → Ordinary (signedOut a b (-d) P) →
      (Tuple 7 (signedOut a b (-d) P) ↔ IsSquare (1-c*d))

def CircleQuotient : Prop := ∀ c k μ : ℚ, c ≠ 0 → c^2+k^2=1 →
  let v := k/c
  IsSquare (1+v^2) ∧
  ((IsSquare (1-(μ*k)^2) ∧ IsSquare (1-c*μ*k)) ↔
    IsSquare (1+(1-μ^2)*v^2) ∧ IsSquare (1-μ*v+v^2))

def ThreeSines : Prop := ∀ a b α β : ℚ, regBase a b α β →
  let d := regD a b α β
  let p := (1-a*b)/2
  let q := (1+a*b)/2
  let z := d^2
  d ≠ 0 → IsSquare (1-z) →
  p*d+q*d=d ∧ IsSquare z ∧ IsSquare (1-z) ∧ IsSquare (1-p^2*z) ∧
  IsSquare (1-q^2*z) ∧ IsSquare (2*(p*d)/d) ∧ IsSquare (2*(q*d)/d)

def RebaseClique : Prop := ∀ (L : List ℚ) (h : ℚ), h ∈ L → Raw L →
  (∀ x ∈ L, 1-h*x ≠ 0) → Raw (L.map (fun x => (x-h)/(1-h*x)))

def SignedShape : Prop := ∀ a b c P : ℚ,
  P^2=(1-a^2)*(1-b^2)*(1-c^2) → signedChart a b c P →
  1+a*b ≠ 0 → 1+a*c ≠ 0 → 1+b*c ≠ 0 →
  let rep := fun x y z : ℚ => (1-x^2)*(y+z)/P
  let adj := fun x y z : ℚ => x*(1-y^2)*(1-z^2)/(P*(1+y*z))
  signedOut a b c P = [N a b c/P,rep a b c,rep b a c,rep c a b,
    adj a b c,adj b a c,adj c a b]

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

def rotatedExample : List ℚ := [237336/1619527,64848/9025,66959159/80777263,81259087/66373609,46466880406485400107808968/2832531638629485892801]

def RotatedWitness : Prop := Tuple 5 rotatedExample ∧
  (∀ x ∈ rotatedExample, 0<x) ∧
  let t : ℚ := -107165044296/774533753
  mate t (237336/1619527) = 64848/9025 ∧ mate t (66959159/80777263) = 81259087/66373609

end ReflectionStatements
