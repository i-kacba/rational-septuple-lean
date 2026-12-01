import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Rational constructions and reductions proposed as proof targets. -/
namespace TorsionSpec
open DiophantineTuple

def Ordinary (xs : List ℚ) : Prop := xs.Nodup ∧ ∀ x ∈ xs, x ≠ 0
def Tuple (n : ℕ) (xs : List ℚ) : Prop :=
  IsRationalDiophantineTuple xs.toFinset ∧ xs.toFinset.card = n
def Edge (x y : ℚ) : Prop := IsSquare (x*y+1)
abbrev Pt := Option (ℚ × ℚ)
def pt (x y : ℚ) : Pt := some (x,y)
def curve (A B C x : ℚ) : ℚ := x^3+A*x^2+B*x+C
def onE (A B C : ℚ) : Pt → Prop
  | none => True
  | some (x,y) => y^2 = curve A B C x
def addE (A B : ℚ) : Pt → Pt → Pt
  | none, Q => Q
  | P, none => P
  | some (x,y), some (u,v) =>
    if x = u ∧ y + v = 0 then none else
    let j := if x = u then (3*x^2+2*A*x+B)/(2*y) else (v-y)/(u-x)
    let h := j^2-A-x-u
    pt h (j*(x-h)-y)
def mulE (A B : ℚ) (P : Pt) : ℕ → Pt
  | 0 => none
  | n+1 => addE A B (mulE A B P n) P
def coset2 (A B C : ℚ) (P R : Pt) : Prop :=
  ∃ Q : Pt, onE A B C Q ∧ addE A B P (addE A B Q Q) = R
def sm (m : ℚ) : ℚ := 4*m*(1-m^2)/(1+m^2)^2
def km (m : ℚ) : ℚ := (m^4-6*m^2+1)/(1+m^2)^2
def refl (τ x : ℚ) : ℚ := (τ-x)/(1+τ*x)
def entry (s k u : ℚ) : ℚ := (s^2-u)/(s*k)
def mark (s u : ℚ) : Prop :=
  IsSquare (1-u) ∧ IsSquare (1-u/s) ∧ IsSquare (1+u/s)
def ra (z u v : ℚ) : ℚ := 1-u-v+u*v/z
def rb (z u v : ℚ) : ℚ := 1-u*v/z
def base (s k : ℚ) : Prop :=
  s ≠ 0 ∧ k ≠ 0 ∧ s^2+k^2=1 ∧ IsSquare (1+s) ∧ IsSquare (1-s)
def five (s k u : ℚ) : List ℚ :=
  [s/k,(s+1)/k,(s-1)/k,entry s k u,refl (s/k) (entry s k u)]
def seven (s k u v : ℚ) : List ℚ :=
  five s k u ++ [entry s k v,refl (s/k) (entry s k v)]
def multX (s : ℚ) (n : ℕ) (u : ℚ) : Prop :=
  ∃ y : ℚ, mulE (-1) (-s^2) (pt 0 s) n = pt u y

def StrongParam : Prop := ∀ m : ℚ, 1-m^2 ≠ 0 →
  let f := 2*m/(1-m^2)
  sm m = 2*f/(1+f^2) ∧ km m = (1-f^2)/(1+f^2) ∧
  IsSquare (1+f^2) ∧ (sm m)^2+(km m)^2=1 ∧
  IsSquare (1+sm m) ∧ IsSquare (1-sm m)

def StrongParamCovers : Prop := ∀ f : ℚ, IsSquare (1+f^2) ↔
  ∃ m : ℚ, 1-m^2 ≠ 0 ∧ f=2*m/(1-m^2)

def ReflectionCoset : Prop := ∀ s k u y : ℚ, base s k →
  onE (-1) (-s^2) (s^2) (pt u y) →
  (mark s u ↔ coset2 (-1) (-s^2) (s^2) (pt 0 s) (pt u y))

def ReflectionCoordinates : Prop := ∀ s k u v : ℚ, base s k → u ≠ 1 →
  let τ := s/k
  let x := entry s k u
  let w := entry s k v
  (1+τ*x = (1-u)/k^2) ∧
  (1+2*τ*x-x^2 = (1-u^2/s^2)/k^2) ∧
  (1+x*w = ra (s^2) u v/k^2) ∧
  (1+τ*(x+w)-x*w = rb (s^2) u v/k^2) ∧
  (1+τ*x ≠ 0) ∧ (refl τ x = entry s k ((u-s^2)/(u-1)))

def ReflectionTranslation : Prop := ∀ s k u y : ℚ, base s k → u ≠ 1 →
  onE (-1) (-s^2) (s^2) (pt u y) →
  addE (-1) (-s^2) (pt u y) (pt 1 0) =
    pt ((u-s^2)/(u-1)) (-(1-s^2)*y/(u-1)^2)

def ReflectionFive : Prop := ∀ s k u : ℚ, base s k → u ≠ 1 → mark s u →
  Ordinary (five s k u) → Tuple 5 (five s k u)

def ReflectionSeven : Prop := ∀ s k u v : ℚ, base s k → u ≠ 1 → v ≠ 1 →
  mark s u → mark s v → Ordinary (seven s k u v) →
  (Tuple 7 (seven s k u v) ↔ IsSquare (ra (s^2) u v) ∧ IsSquare (rb (s^2) u v))

def ThreeX (z : ℚ) : ℚ := 8*z*(4-z)/(z+4)^2
def FiveX (z : ℚ) : ℚ :=
  (-24*z^6+608*z^5-768*z^4-9216*z^3+18432*z^2-8192*z)/
  (z^3+44*z^2-80*z+64)^2
def SmallMultiples : Prop := ∀ s k : ℚ, base s k →
  let z := s^2
  multX s 3 (ThreeX z) ∧ ThreeX z - 1 = -(3*z-4)^2/(z+4)^2 ∧
  (z^3+44*z^2-80*z+64 ≠ 0 → multX s 5 (FiveX z))

def RationalChange : Prop := ∀ t : ℚ, t ≠ 0 →
  let m := (t+5/t)/2
  let w := (t-5/t)/2
  let s := sm m
  let x := (m^2-1)*(m^2+4)/(1+m^2)^2
  let y := w*(m^2-1)*(m^2-4)/(1+m^2)^3
  w^2=m^2-5 ∧ onE (-1) (-s^2) (s^2) (pt x y) ∧
  (1+m^2)^2*(x-1)=m^2-5 ∧
  (1+m^2)^2*(x-s)=(m^2-1)*(m+2)^2 ∧
  (1+m^2)^2*(x+s)=(m^2-1)*(m-2)^2

def conjugateX (s h y : ℚ) : ℚ := ((y-s)/h)^2+1-h
def ConjugateIdentity : Prop := ∀ s k h y : ℚ, base s k → h ≠ 0 →
  onE (-1) (-s^2) (s^2) (pt h y) →
  let u := conjugateX s h y
  let v := conjugateX s h (-y)
  let L := h-1
  u+v=2*s^2*(2-h)/h^2 ∧ u*v=s^2*(s^2+4-4*h)/h^2 ∧
  h^2*ra (s^2) u v=L^2+k^2*(1-2*L) ∧
  h^2*rb (s^2) u v=L^2+6*L+k^2

def EllipticChange : Prop := ∀ s k c d : ℚ, base s k → c ≠ 0 → c ≠ 1 → c ≠ -1 →
  d ≠ 0 → d^2=c*(2*c+(1+c^2)*k) →
  let D := 4*c*(2*c+(1+c^2)*k)
  let a := (c^2-1)^2
  let L := a*k^2/D
  let W := pt (1+c*k) (k*d)
  D ≠ 0 ∧ onE (-1) (-s^2) (s^2) W ∧
  (∃ y : ℚ, addE (-1) (-s^2) W W = pt (1+L) y) ∧
  (L^2+k^2*(1-2*L)) * D^2 = k^2*(D^2-2*a*k^2*D+a^2*k^2) ∧
  (L^2+6*L+k^2) * D^2 = k^2*(D^2+6*a*D+a^2*k^2)

def FrozenLabels : Prop := ∀ s k p q : ℚ, base s k →
  IsSquare (1+p) → IsSquare (1-p) → IsSquare (1+q) → IsSquare (1-q) →
  IsSquare (1-p*q) → IsSquare (1-s*p) → IsSquare (1-s*q) →
  1-s*p ≠ 0 → 1-s*q ≠ 0 → Ordinary (seven s k (s*p) (s*q)) →
  (Tuple 7 (seven s k (s*p) (s*q)) ↔ IsSquare (1+p*q-s*(p+q)))

def sfRep (x : ℚ) (d : ℕ) : Prop :=
  0 < d ∧ Squarefree d ∧ ∃ r : ℚ, r ≠ 0 ∧ x = (d : ℚ)*r^2
def splitSupport (A : Bool) (p : ℕ) : Prop := ∃ r u v : ZMod p,
  (if A then 3*r^2=4 else r^2= -4) ∧ u^2=1+r ∧ v^2=1-r
def allowed (A : Bool) (d : ℕ) : Prop :=
  1 < d ∧ Squarefree d ∧ d % 24 = 1 ∧
  ∀ p : ℕ, p.Prime → p ∣ d → 3 < p ∧ splitSupport A p

def DescentSupport : Prop := ∀ (m u v : ℚ) (a b n : ℕ),
  base (sm m) (km m) → 0 < a → Even a → Odd b →
  (n = 3*a+1 ∨ n+1 = 3*a) → multX (sm m) n u → multX (sm m) (3*b) v →
  let z := (sm m)^2
  ((IsSquare (ra z u v) → ∃ d : ℕ, sfRep (4-3*z) d ∧
    d % 24 = 1 ∧ d ∣ a ∧ ∀ p : ℕ, p.Prime → p ∣ d → 3 < p ∧ splitSupport true p) ∧
   (IsSquare (rb z u v) → ∃ d : ℕ, sfRep (4+z) d ∧
    d % 24 = 1 ∧ d ∣ a ∧ ∀ p : ℕ, p.Prime → p ∣ d → 3 < p ∧ splitSupport false p))

def DisjointSupports : Prop := ∀ (m : ℚ) (d e : ℕ),
  base (sm m) (km m) → sfRep (4-3*(sm m)^2) d → sfRep (4+(sm m)^2) e →
  Nat.Coprime d e

def TrivialClassObstruction : Prop := ∀ z : ℚ, 0 < z → z < 1 →
  IsSquare z → IsSquare (1-z) → ¬ IsSquare (4-3*z) ∧ ¬ IsSquare (4+z)

def FiniteMinimum : Prop :=
  (∀ d : ℕ, allowed true d → 193 ≤ d) ∧
  (∀ d : ℕ, allowed false d → 769 ≤ d)

def IndexExclusion : Prop := ∀ (m u v : ℚ) (a b n : ℕ), base (sm m) (km m) →
  0 < a → Even a → Odd b → (n = 3*a+1 ∨ n+1 = 3*a) →
  multX (sm m) n u → multX (sm m) (3*b) v →
  IsSquare (ra ((sm m)^2) u v) → IsSquare (rb ((sm m)^2) u v) → 890501 ≤ n

def FirstPairs : Prop := ∀ (m u v : ℚ) (j : ℕ), base (sm m) (km m) →
  (j = 5 ∨ j = 7) → multX (sm m) 3 u → multX (sm m) j v →
  ¬ IsSquare (ra ((sm m)^2) u v) ∧ ¬ IsSquare (rb ((sm m)^2) u v)

def RankZeroInputs : Prop :=
  (∀ X Y : ℚ, Y^2=X*(X+1)*(X-4) → X=0 ∨ X= -1 ∨ X=4) ∧
  (∀ X Y : ℚ, Y^2=X*(X-3)*(X-4) → X=0 ∨ X=2 ∨ X=3 ∨ X=4 ∨ X=6)

def ConstantShift : Prop := ∀ s : ℚ, s ≠ 0 → s^2 < 1 →
  IsSquare (1-s) → IsSquare (1+s) → IsSquare (2-s) → ¬ IsSquare (2+s)

def a2 (a b c : ℚ) := a*b+a*c+b*c
def a4 (a b c : ℚ) := a*b*c*(a+b+c)
def companion (a c d : ℚ) := (a-1/a-c-d)/(1+c*d)
def label (a t : ℚ) := (a^2-t^2)/(a*(1+t^2))
def nbr (a b c d : ℚ) : Prop := Edge a d ∧ Edge b d ∧ Edge c d

def TripleCoset : Prop := ∀ a b c d y : ℚ, Ordinary [a,b,c] →
  let h := a*b*c
  let A := a2 a b c
  let B := a4 a b c
  onE A B (h^2) (pt (h*d) y) →
  (nbr a b c d ↔ coset2 A B (h^2) (pt 0 h) (pt (h*d) y))

def AntipodeMark : Prop := ∀ a b c : ℚ, Ordinary [a,b,c] →
  let h := a*b*c
  let A := a2 a b c
  let B := a4 a b c
  let T := pt (-b*c) 0
  (coset2 A B (h^2) (pt 0 h) T ↔ IsSquare (1-b/a) ∧ IsSquare (1-c/a)) ∧
  (coset2 A B (h^2) none T ↔ IsSquare (c*(a-b)) ∧ IsSquare (b*(a-c)))

def TripleSeven : Prop := ∀ a b c d e f : ℚ, Ordinary [a,-1/a,b,c,d,e,f] →
  (Tuple 7 [a,-1/a,b,c,d,e,f] ↔
    Edge a b ∧ Edge a c ∧ Edge b c ∧ IsSquare (1-b/a) ∧ IsSquare (1-c/a) ∧
    nbr a b c d ∧ nbr a b c e ∧ nbr a b c f ∧
    IsSquare (1-d/a) ∧ IsSquare (1-e/a) ∧ IsSquare (1-f/a) ∧
    Edge d e ∧ Edge d f ∧ Edge e f)

def ChordEdge : Prop := ∀ A B h j n u v w : ℚ, h ≠ 0 →
  (∀ X : ℚ, curve A B (h^2) X - (j*X+n)^2 = (X-u)*(X-v)*(X-w)) →
  (u*v*w=n^2-h^2) ∧ (w ≠ 0 → u*v+h^2=(n^2+(w-1)*h^2)/w) ∧
  (w=1 → Edge (u/h) (v/h))

def CompanionIdentities : Prop := ∀ a c d : ℚ, a ≠ 0 → 1+c*d ≠ 0 →
  let q := -1/a
  let e := companion a c d
  (1+d*e=(1+a*d)*(1+q*d)/(1+c*d)) ∧
  (1+d*(a+q-d)=(1+a*d)*(1+q*d)) ∧
  (1+c*e ≠ 0 → companion a c e = d)

def LabelIdentities : Prop := ∀ a t u : ℚ, a ≠ 0 → t ≠ 0 → u ≠ 0 →
  let c := label a t
  let d := label a u
  (label a (1/u)=a-1/a-d) ∧
  (1+c*d ≠ 0 → companion a c d = label a (a/(t*u)))

def RegularFamily : Prop := ∀ a s : ℚ, a ≠ 0 → s^2=a^2+2 →
  let b := (a-1/a+s)/2
  let c := (a-1/a-s)/2
  let h := a*b*c
  let A := a2 a b c
  let B := a4 a b c
  let P := pt 0 h
  let S := pt 1 (-1/(4*a))
  Ordinary [a,-1/a,b,c] →
  Tuple 4 [a,-1/a,b,c] ∧ 1+b*c=1/(4*a^2) ∧
  1+a*b=(a+s)^2/4 ∧ 1+a*c=(a-s)^2/4 ∧
  onE A B (h^2) S ∧ mulE A B S 3=none ∧
  mulE A B P 2=pt 1 (1/(4*a)) ∧ mulE A B P 3=pt (-b*c) 0

def FourDivisible : Prop := ∀ r t : ℚ, 0 < r → 0 < t → r ≠ t →
  let A := r^2+t^2
  let B := r^2*t^2
  let R := pt (r*t) (r*t*(r+t))
  onE A B 0 R ∧ mulE A B R 2=pt 0 0 ∧
  (coset2 A B 0 none R ↔ ∃ k : ℚ, r/t=k^2 ∧ IsSquare (1+k^2))

def LabelClass (q x : ℚ) := IsSquare ((1+q^2)*(1+x^2))
def six75 (q p w : ℚ) : List ℚ :=
  let a := w/(p*q)
  [a,-1/a,label a (a*p),label a q,label a (1/(p*q)),label a (1/q)]
def Paper75 : Prop := ∀ q p w : ℚ, q ≠ 0 → p ≠ 0 → w ≠ 0 → q^2 ≠ 1 →
  let a := w/(p*q)
  let z := q^2
  let D := 1+z
  let L := six75 q p w
  let L' := L ++ [label a (q/p)]
  LabelClass q (q*p) → LabelClass q (q/p) → LabelClass q (q*w) →
  LabelClass q (q/w) → IsSquare (D*(w^2+z*p^2)) → Ordinary L →
  Tuple 6 L ∧ (Ordinary L' →
    (Tuple 7 L' ↔ IsSquare (D*(w^2+z^3)) ∧ IsSquare (D*(z+p^2*w^2))))

def Paper75Elliptic : Prop := ∀ q p y₁ y₂ : ℚ, q ≠ 0 →
  let z := q^2
  let D := 1+z
  y₁^2=D*(1+z*p^2) → y₂^2=D*(p^2+z) →
  (p*y₁*y₂/(D*q))^2=p^2*(p^2+z)*(p^2+1/z)

def sqMean (a b : ℚ) := IsSquare ((a^2+b^2)/2)
def midFive (a u : ℚ) : List ℚ :=
  [a,-1/a,(a-1/a)/2,label a u,label a (a/u)]
def Midpoint : Prop := ∀ a u v : ℚ, 0 < a → 0 < u → 0 < v → a ≠ 1 →
  sqMean 1 a → sqMean 1 u → sqMean 1 (a/u) →
  let L := midFive a u
  let L₆ := L ++ [label a v]
  let L₇ := L₆ ++ [label a (a/v)]
  Ordinary L → Tuple 5 L ∧ (Ordinary L₆ →
    (Tuple 6 L₆ ↔ ∀ x ∈ ([1,a,u,a/u] : List ℚ), sqMean v x) ∧
    (Tuple 6 L₆ → Tuple 7 L₇))

def MidpointProjection : Prop := ∀ a u v : ℚ, a ≠ 0 → u ≠ 0 → v ≠ 0 →
  (∀ x ∈ ([1,a,u,a/u] : List ℚ), sqMean v x) →
  let Z := v^2+a^2/v^2
  IsSquare (Z-2*a) ∧ IsSquare (Z+2*a) ∧
  IsSquare (Z+1+a^2) ∧ IsSquare (Z+u^2+(a/u)^2)

def PublishedWitnesses : Prop :=
  Tuple 6 [4820/6713,-6713/4820,-12404587884/9588301885,
    3431235/6471332,283285860/1002165649,-9747036/8089165] ∧
  Tuple 5 [8/15,-15/8,-161/120,18810/38809,-75240/54289] ∧
  Tuple 5 [24/7,-1/7,7,-237336/4139527,161616/37249]

def Fplus (a t : ℚ) :=
  -(4*a^2+4*a*t+1)*(-4*a^4-4*a^3*t-5*a^2+4*t^2-2)/(4*a^2)
def Fminus (a t : ℚ) :=
  (2*a*t-1)*(2*a^2+2*a*t+1)*(2*a*t+2*t^2-1)/(2*a^2)

def TwoVertexConversion : Prop := ∀ a s t : ℚ, a ≠ 0 → s^2=a^2+2 →
  let b := (a-1/a+s)/2
  let c := (a-1/a-s)/2
  let K := a^2*b*c
  let A := a2 a b c
  let h := a*b*c
  let m₀ := a-1/(2*a)
  let s₀ := -1/(4*a)
  let β := 1-K
  let L := t^2-β
  let m := m₀+(2*β*m₀-2*s₀-2*K*t)/L
  let g := K+t*(m-m₀)
  K ≠ 0 → L ≠ 0 →
  g^2=K^2-K*(m^2-A-1)+(s₀-m)^2-h^2 ∧
  (IsSquare (Fplus a t) ∧ IsSquare (Fminus a t) ↔
    ∃ x y : ℚ, x^2+y^2=2-(m^2-A-1)/K ∧ x*y=g/K)

def velu (A B C u : ℚ) :=
  u+2*(3+2*A+B)/(u-1)+4*curve A B C 1/(u-1)^2
def DKMSNorm : Prop := ∀ a b c v u y uPos yPos uNeg yNeg K : ℚ,
  Ordinary [a,b,c] → K ≠ 0 → K ≠ 1 → u ≠ 1 → uPos ≠ 1 → uNeg ≠ 1 →
  -a*b ≠ 1 → -a*c ≠ 1 → -b*c ≠ 1 →
  let A := a2 a b c
  let B := a4 a b c
  let C := (a*b*c)^2
  let S := pt 1 v
  let P := pt u y
  let φ := velu A B C
  let x := φ u
  onE A B C P → onE A B C S → mulE A B S 3 = none →
  addE A B P S = pt uPos yPos → addE A B P (pt 1 (-v)) = pt uNeg yNeg →
  (1-u/K)*(1-uPos/K)*(1-uNeg/K)=(K-1)^2/K^2*((φ K-x)/K) ∧
  (IsSquare (1-u/K) → IsSquare (1-uPos/K) → IsSquare (1-uNeg/K) →
    ∃ z Y : ℚ, x=φ K-K*z^2 ∧ Y^2=(x-φ (-a*b))*(x-φ (-a*c))*(x-φ (-b*c)))

def ComplementaryQuotient : Prop := ∀ K d e f z y : ℚ,
  K ≠ 0 → d ≠ 0 → e ≠ 0 → f ≠ 0 → z ≠ 0 →
  y^2=(d-K*z^2)*(e-K*z^2)*(f-K*z^2) →
  let H := d*e*f
  let V := H/z^2
  (H*y/z^3)^2=(V-K*H/d)*(V-K*H/e)*(V-K*H/f)

def fourNorm (t u : ℚ) :=
  4*u^4+8*t*u^3+(5*t^2-4*t)*u^2-8*t^2*u+4*t^2
def FourCycle : Prop := ∀ a u y uPos yPos uNeg yNeg : ℚ, a ≠ 0 →
  let c := a-1/a
  let t := c^2
  let r := a+1/a
  let P := pt u y
  c ≠ 0 → u ≠ 2 → onE (t-1) (-2*t) t P →
  addE (t-1) (-2*t) P (pt 2 r)=pt uPos yPos →
  addE (t-1) (-2*t) P (pt 2 (-r))=pt uNeg yNeg →
  t^2*(u-2)^2*(1+u*uPos/t)*(1+u*uNeg/t)=fourNorm t u ∧
  (IsSquare (1+u*uPos/t) → IsSquare (1+u*uNeg/t) → IsSquare (fourNorm t u))

def Paper75Norm : Prop := ∀ z x y u v : ℚ, z ≠ 0 → x ≠ u →
  let A := z+1/z
  onE A 1 0 (pt x y) → onE A 1 0 (pt u v) →
  let d := x-u
  let hPos := ((y-v)/d)^2-A-x-u
  let hNeg := ((y+v)/d)^2-A-x-u
  let J := 2*(u*x^2+u^2*x+2*A*u*x+x+u)
  let M := (u*x-1)^2
  d^2*hPos*hNeg=M ∧ d^2*(hPos+hNeg)=J ∧
  d^2*(hPos+z*x)*(hNeg+z*x)=M+z*x*J+z^2*x^2*d^2 ∧
  d^2*(hPos+z^3)*(hNeg+z^3)=M+z^3*J+z^6*d^2 ∧
  d^2*(z+x*hPos)*(z+x*hNeg)=x^2*M+z*x*J+z^2*d^2

def FromCoset : Prop := ∀ s k u y u' y' : ℚ, base s k →
  let A : ℚ := -1
  let B := -s^2
  let C := s^2
  let P := pt 0 s
  onE A B C (pt u y) → onE A B C (pt u' y') →
  coset2 A B C P (pt u y) → coset2 A B C P (pt u' y') →
  u ≠ 1 → u' ≠ 1 → Ordinary (seven s k u u') →
  (Tuple 7 (seven s k u u') ↔ IsSquare (ra C u u') ∧ IsSquare (rb C u u'))

def MarkedEight : Prop := ∀ a b c r s t : ℚ, Ordinary [a,b,c] →
  0 < r → 0 < s → 0 < t → a*b=r^2 → a*c=s^2 → b*c=t^2 →
  let A := a2 a b c
  let B := a4 a b c
  let C := (a*b*c)^2
  ((∃ U : Pt, onE A B C U ∧ mulE A B U 4=pt (-b*c) 0) ↔
    ∃ p v k : ℚ, 0 < p ∧ 0 < v ∧ p^2=s^2-t^2 ∧ v^2=r^2-t^2 ∧
      p/v=k^2 ∧ IsSquare (1+k^2))

def OrderEightFamily : Prop := ∀ a : ℚ, 0 < a → a ≠ 1 → IsSquare (1+a^2) →
  let c := a-1/a
  let t := c^2
  let R := pt 2 (a+1/a)
  onE (t-1) (-2*t) t R ∧ mulE (t-1) (-2*t) R 2 = pt 1 0 ∧
  coset2 (t-1) (-2*t) t none R

def DKMSOrbit : Prop := ∀ a b c v u y j k l n : ℚ, Ordinary [a,b,c] →
  Edge a b → Edge a c → Edge b c →
  let h := a*b*c
  let A := a2 a b c
  let B := a4 a b c
  let S := pt 1 v
  let P := pt u y
  let L := [a,b,c,u/h,j/h,l/h]
  onE A B (h^2) S → mulE A B S 3=none → onE A B (h^2) P →
  coset2 A B (h^2) (pt 0 h) P →
  addE A B P S=pt j k → addE A B P (pt 1 (-v))=pt l n →
  Ordinary L → Tuple 6 L ∧ (Edge (-1/a) b → Edge (-1/a) c →
    Ordinary (L ++ [-1/a]) → (Tuple 7 (L ++ [-1/a]) ↔
    IsSquare (1-u/(a*h)) ∧ IsSquare (1-j/(a*h)) ∧ IsSquare (1-l/(a*h))))

def DirectProduct : Prop := ∀ (L : List ℚ) (x : ℚ),
  (∀ a ∈ L, Edge a x) → IsSquare ((L.map (fun a => 1+a*x)).prod)

def SevenMeans : Prop := ∀ a u v : ℚ, 0 < a → 0 < u → 0 < v →
  let L := midFive a u ++ [label a v,label a (a/v)]
  Ordinary L → ((Tuple 7 L) ↔
    sqMean 1 a ∧ sqMean 1 u ∧ sqMean 1 v ∧ sqMean a u ∧
    sqMean a v ∧ sqMean u v ∧ IsSquare ((a^2+u^2*v^2)/2))

def RankZeroMaps : Prop := ∀ k y : ℚ,
  (y^2=k^4+4 → (k*y)^2=(k^2)^3+4*k^2) ∧
  (y^2=k^4-2*k^2+4 → (k*y)^2=k^2*((k^2)^2-2*k^2+4)) ∧
  (1+k^4=2*y^2 → (4*k*y)^2=(2*k^2)^3+4*(2*k^2))

/- Two-descent on curves with three rational roots: doubling and halving, and the coset targets. -/

theorem pt_eq {a b c d : ℚ} : pt a b = pt c d ↔ a = c ∧ b = d := by
  simp [pt]

theorem addE_tangent (A B x y : ℚ) (hy : y ≠ 0) :
    addE A B (pt x y) (pt x y) =
      pt (((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - x - x)
        ((3 * x ^ 2 + 2 * A * x + B) / (2 * y) *
          (x - (((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - x - x)) - y) := by
  have hc : ¬ (y + y = 0) := fun h => hy (by linarith)
  simp only [addE, pt, true_and, ite_true, ite_false, hc]

theorem addE_chord (A B x y u v : ℚ) (hxu : x ≠ u) :
    addE A B (pt x y) (pt u v) =
      pt (((v - y) / (u - x)) ^ 2 - A - x - u)
        ((v - y) / (u - x) * (x - (((v - y) / (u - x)) ^ 2 - A - x - u)) - y) := by
  have hc : ¬ (x = u ∧ y + v = 0) := fun h => hxu h.1
  simp only [addE, pt, if_neg hc, if_neg hxu]

theorem addE_chord_slope (A B x y u v j : ℚ) (hxu : x ≠ u) (hj : j * (u - x) = v - y) :
    addE A B (pt x y) (pt u v) = pt (j ^ 2 - A - x - u) (j * (x - (j ^ 2 - A - x - u)) - y) := by
  have hj' : (v - y) / (u - x) = j := by
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm hxu))]
    exact hj.symm
  rw [addE_chord _ _ _ _ _ _ hxu, hj']

theorem addE_tangent_slope (A B x y j : ℚ) (hy : y ≠ 0)
    (hj : j * (2 * y) = 3 * x ^ 2 + 2 * A * x + B) :
    addE A B (pt x y) (pt x y) = pt (j ^ 2 - A - x - x) (j * (x - (j ^ 2 - A - x - x)) - y) := by
  have hj' : (3 * x ^ 2 + 2 * A * x + B) / (2 * y) = j := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hy)]
    exact hj.symm
  rw [addE_tangent _ _ _ _ hy, hj']

theorem addE_vertical (A B x y : ℚ) : addE A B (pt x y) (pt x (-y)) = none := by
  simp [addE, pt]

theorem addE_same_x (A B x y v : ℚ) (hyv : y + v ≠ 0) :
    addE A B (pt x y) (pt x v) =
      pt (((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - x - x)
        ((3 * x ^ 2 + 2 * A * x + B) / (2 * y) *
          (x - (((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - x - x)) - y) := by
  simp only [addE, pt, true_and, ite_true, ite_false, hyv]

theorem curve_roots {A B C e1 e2 e3 x : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hC : C = -(e1 * e2 * e3)) :
    curve A B C x = (x - e1) * (x - e2) * (x - e3) := by
  subst hA hB hC
  unfold curve
  ring

/-- Doubling: `x(2Q) - e₁ = (((x - e₁)² - (e₁ - e₂)(e₁ - e₃))/(2y))²`. -/
theorem double_sub_root {A B e1 e2 e3 x y : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hy : y ≠ 0)
    (hE : y ^ 2 = (x - e1) * (x - e2) * (x - e3)) :
    ((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - x - x - e1 =
      (((x - e1) ^ 2 - (e1 - e2) * (e1 - e3)) / (2 * y)) ^ 2 := by
  subst hA hB
  linear_combination (norm := skip) (-(-(e1 + e2 + e3) + 2 * x + e1) / y ^ 2) * hE
  field_simp
  ring

/-- If `2Q = (X, Y)` on `y² = (x - e₁)(x - e₂)(x - e₃)`, then `X - e₁` is a square. -/
theorem double_isSquare {A B C e1 e2 e3 : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hC : C = -(e1 * e2 * e3)) {Q : Pt} {X Y : ℚ}
    (hQ : onE A B C Q) (h2 : addE A B Q Q = pt X Y) : IsSquare (X - e1) := by
  rcases Q with _ | ⟨x, y⟩
  · simp [addE, pt] at h2
  · by_cases hy : y = 0
    · subst hy
      simp [addE, pt] at h2
    · have hE : y ^ 2 = (x - e1) * (x - e2) * (x - e3) := by
        simp only [onE] at hQ
        rw [hQ, curve_roots hA hB hC]
      rw [show (some (x, y) : Pt) = pt x y from rfl, addE_tangent _ _ _ _ hy, pt_eq] at h2
      rw [← h2.1, double_sub_root hA hB hy hE]
      exact IsSquare.sq _

/-- Halving: if `x₀ - eᵢ = rᵢ²` (distinct roots), the point
`(x₀ + r₁r₂ + r₁r₃ + r₂r₃, (r₁+r₂)(r₁+r₃)(r₂+r₃))` lies on the curve and doubles to
`(x₀, r₁r₂r₃)`. -/
theorem halving {A B C e1 e2 e3 r1 r2 r3 : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hC : C = -(e1 * e2 * e3))
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hr2 : e1 + r1 ^ 2 - e2 = r2 ^ 2) (hr3 : e1 + r1 ^ 2 - e3 = r3 ^ 2) :
    ∃ Q : Pt, onE A B C Q ∧ addE A B Q Q = pt (e1 + r1 ^ 2) (r1 * r2 * r3) := by
  obtain rfl : e2 = e1 + r1 ^ 2 - r2 ^ 2 := by linarith
  obtain rfl : e3 = e1 + r1 ^ 2 - r3 ^ 2 := by linarith
  subst hA hB hC
  have hyq : (r1 + r2) * (r1 + r3) * (r2 + r3) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h0
    · apply h12
      rw [show r2 = -r1 by linarith]
      ring
    · apply h13
      rw [show r3 = -r1 by linarith]
      ring
    · apply h23
      rw [show r3 = -r2 by linarith]
      ring
  refine ⟨pt (e1 + r1 ^ 2 + r1 * r2 + r1 * r3 + r2 * r3) ((r1 + r2) * (r1 + r3) * (r2 + r3)),
    ?_, ?_⟩
  · simp only [onE, curve, pt]
    ring
  · rw [addE_tangent_slope _ _ _ _ (r1 + r2 + r3) hyq (by ring), pt_eq]
    constructor <;> ring

theorem addE_none_left (A B : ℚ) (X : Pt) : addE A B none X = X := by
  cases X <;> rfl

/-- The only way `P₀ + X` can be the antipode `T = (-bc, 0)` is with `x(X) = a(a - b - c)`. -/
theorem translate_core {a b c j u : ℚ} (hbc : b * c ≠ 0)
    (e1 : j ^ 2 - a2 a b c - 0 - u = -b * c)
    (e2 : j * (0 - (j ^ 2 - a2 a b c - 0 - u)) - a * b * c = 0) :
    u = a * (a - b - c) := by
  rw [e1] at e2
  have hj : j = a := by
    have : (j - a) * (b * c) = 0 := by linear_combination e2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hbc
  subst hj
  unfold a2 at e1
  linear_combination (-1 : ℚ) * e1

theorem antipode_translate {a b c : ℚ} (hbc : b * c ≠ 0) {X : Pt}
    (hX : addE (a2 a b c) (a4 a b c) (pt 0 (a * b * c)) X = pt (-b * c) 0) :
    ∃ v, X = pt (a * (a - b - c)) v := by
  rcases X with _ | ⟨u, v⟩
  · simp only [addE, pt, Option.some.injEq, Prod.mk.injEq] at hX
    exact absurd (by linear_combination hX.1 : b * c = 0) hbc
  · refine ⟨v, ?_⟩
    change addE (a2 a b c) (a4 a b c) (pt 0 (a * b * c)) (pt u v) = pt (-b * c) 0 at hX
    by_cases hu : (0 : ℚ) = u
    · subst hu
      by_cases hv : a * b * c + v = 0
      · rw [show v = -(a * b * c) by linarith, addE_vertical] at hX
        simp [pt] at hX
      · rw [addE_same_x _ _ _ _ _ hv, pt_eq] at hX
        have := translate_core hbc hX.1 hX.2
        rw [← this]
        rfl
    · rw [addE_chord _ _ _ _ _ _ hu, pt_eq] at hX
      rw [translate_core hbc hX.1 hX.2]
      rfl

theorem antipode_hit {a b c : ℚ} (ha : a ≠ 0) (hbc : b * c ≠ 0) :
    addE (a2 a b c) (a4 a b c) (pt 0 (a * b * c)) (pt (a * (a - b - c)) (a * (a - b) * (a - c))) =
      pt (-b * c) 0 := by
  by_cases hu : a * (a - b - c) = 0
  · have hab : a = b + c := by
      rcases mul_eq_zero.mp hu with h | h
      · exact absurd h ha
      · linarith
    subst hab
    have hb0 : b + c ≠ 0 := ha
    rw [show (b + c) * (b + c - b - c) = 0 by ring,
      show (b + c) * (b + c - b) * (b + c - c) = (b + c) * b * c by ring]
    have hh : (b + c) * b * c ≠ 0 := by
      rw [mul_assoc]
      exact mul_ne_zero hb0 hbc
    rw [addE_tangent_slope _ _ _ _ (b + c) hh (by unfold a4; ring), pt_eq]
    unfold a2
    constructor <;> ring
  · rw [addE_chord_slope _ _ _ _ _ _ a (Ne.symm hu) (by ring), pt_eq]
    unfold a2
    constructor <;> ring

theorem antipodeMark : AntipodeMark := by
  intro a b c hord
  dsimp only
  have ha : a ≠ 0 := hord.2 a (by simp)
  have hb : b ≠ 0 := hord.2 b (by simp)
  have hc : c ≠ 0 := hord.2 c (by simp)
  have hnd := hord.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hab, hac⟩, hbc'⟩ := hnd
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  -- roots e₁ = -bc, e₂ = -ac, e₃ = -ab
  have hA : a2 a b c = -(-(b * c) + -(a * c) + -(a * b)) := by unfold a2; ring
  have hB : a4 a b c = -(b * c) * -(a * c) + -(b * c) * -(a * b) + -(a * c) * -(a * b) := by
    unfold a4; ring
  have hC : (a * b * c) ^ 2 = -(-(b * c) * -(a * c) * -(a * b)) := by ring
  have h12 : -(b * c) ≠ -(a * c) := by
    intro h; apply hab
    have : c * (a - b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hc
    · linarith
  have h13 : -(b * c) ≠ -(a * b) := by
    intro h; apply hac
    have : b * (a - c) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hb
    · linarith
  have h23 : -(a * c) ≠ -(a * b) := by
    intro h; apply hbc'
    have : a * (b - c) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' ha
    · linarith
  -- permuted root orders for the doubling lemma
  have hA2 : a2 a b c = -(-(a * c) + -(b * c) + -(a * b)) := by rw [hA]; ring
  have hB2 : a4 a b c = -(a * c) * -(b * c) + -(a * c) * -(a * b) + -(b * c) * -(a * b) := by
    rw [hB]; ring
  have hC2 : (a * b * c) ^ 2 = -(-(a * c) * -(b * c) * -(a * b)) := by rw [hC]; ring
  have hA3 : a2 a b c = -(-(a * b) + -(b * c) + -(a * c)) := by rw [hA]; ring
  have hB3 : a4 a b c = -(a * b) * -(b * c) + -(a * b) * -(a * c) + -(b * c) * -(a * c) := by
    rw [hB]; ring
  have hC3 : (a * b * c) ^ 2 = -(-(a * b) * -(b * c) * -(a * c)) := by rw [hC]; ring
  constructor
  · constructor
    · rintro ⟨Q, hQ, hT⟩
      obtain ⟨v, hv⟩ := antipode_translate hbc hT
      have s2 := double_isSquare hA2 hB2 hC2 hQ hv
      have s3 := double_isSquare hA3 hB3 hC3 hQ hv
      have ha2 : (a : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 ha
      refine ⟨?_, ?_⟩
      · rw [show 1 - b / a = (a * (a - b - c) - -(a * c)) / a ^ 2 by field_simp; ring]
        exact s2.div (IsSquare.sq a)
      · rw [show 1 - c / a = (a * (a - b - c) - -(a * b)) / a ^ 2 by field_simp; ring]
        exact s3.div (IsSquare.sq a)
    · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      have hp' : a * (a - b) = (a * p) ^ 2 := by
        have e : a * (a - b) = a ^ 2 * (1 - b / a) := by field_simp
        rw [e, hp]
        ring
      have hq' : a * (a - c) = (a * q) ^ 2 := by
        have e : a * (a - c) = a ^ 2 * (1 - c / a) := by field_simp
        rw [e, hq]
        ring
      have hpq : (a * p * q) ^ 2 = (a - b) * (a - c) := by
        have e : (a * p * q) ^ 2 * a ^ 2 = (a - b) * (a - c) * a ^ 2 := by
          rw [show (a * p * q) ^ 2 * a ^ 2 = (a * p) ^ 2 * (a * q) ^ 2 by ring, ← hp', ← hq']
          ring
        exact mul_right_cancel₀ (pow_ne_zero 2 ha) e
      obtain ⟨Q, hQ, h2⟩ := halving (r1 := a * p * q) (r2 := a * p) (r3 := a * q) hA hB hC
        h12 h13 h23 (by rw [hpq, ← hp']; ring) (by rw [hpq, ← hq']; ring)
      have hpt : pt (-(b * c) + (a * p * q) ^ 2) (a * p * q * (a * p) * (a * q)) =
          pt (a * (a - b - c)) (a * (a - b) * (a - c)) := by
        rw [pt_eq]
        constructor
        · rw [hpq]
          ring
        · rw [show a * p * q * (a * p) * (a * q) = a * (a * p * q) ^ 2 by ring, hpq]
          ring
      refine ⟨Q, hQ, ?_⟩
      rw [h2, hpt]
      exact antipode_hit ha hbc
  · constructor
    · rintro ⟨Q, hQ, hT⟩
      rw [addE_none_left] at hT
      have s2 := double_isSquare hA2 hB2 hC2 hQ hT
      have s3 := double_isSquare hA3 hB3 hC3 hQ hT
      exact ⟨by rwa [show -b * c - -(a * c) = c * (a - b) by ring] at s2,
        by rwa [show -b * c - -(a * b) = b * (a - c) by ring] at s3⟩
    · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      obtain ⟨Q, hQ, h2⟩ := halving (r1 := 0) (r2 := p) (r3 := q) hA hB hC h12 h13 h23
        (by linear_combination hp) (by linear_combination hq)
      refine ⟨Q, hQ, ?_⟩
      rw [addE_none_left, h2, pt_eq]
      constructor <;> ring

theorem mulE_two (A B : ℚ) (P : Pt) : mulE A B P 2 = addE A B P P := by
  cases P <;> rfl

theorem fourDivisible : FourDivisible := by
  intro r t hr ht hrt
  dsimp only
  have hr0 : r ≠ 0 := hr.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hA : r ^ 2 + t ^ 2 = -(0 + -r ^ 2 + -t ^ 2) := by ring
  have hB : r ^ 2 * t ^ 2 = 0 * -r ^ 2 + 0 * -t ^ 2 + -r ^ 2 * -t ^ 2 := by ring
  have hC : (0 : ℚ) = -(0 * -r ^ 2 * -t ^ 2) := by ring
  have h12 : (0 : ℚ) ≠ -r ^ 2 := by
    have := pow_pos hr 2
    intro h; linarith
  have h13 : (0 : ℚ) ≠ -t ^ 2 := by
    have := pow_pos ht 2
    intro h; linarith
  have h23 : -r ^ 2 ≠ -t ^ 2 := by
    intro h
    apply hrt
    have : (r - t) * (r + t) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  have hA3 : r ^ 2 + t ^ 2 = -(-t ^ 2 + 0 + -r ^ 2) := by ring
  have hB3 : r ^ 2 * t ^ 2 = -t ^ 2 * 0 + -t ^ 2 * -r ^ 2 + 0 * -r ^ 2 := by ring
  have hC3 : (0 : ℚ) = -(-t ^ 2 * 0 * -r ^ 2) := by ring
  have hy : r * t * (r + t) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [onE, curve, pt]
    ring
  · rw [mulE_two, addE_tangent_slope _ _ _ _ (r + t) hy (by ring), pt_eq]
    constructor <;> ring
  · constructor
    · rintro ⟨Q, hQ, h2⟩
      rw [addE_none_left] at h2
      obtain ⟨m, hm⟩ := double_isSquare hA hB hC hQ h2
      obtain ⟨n, hn⟩ := double_isSquare hA3 hB3 hC3 hQ h2
      refine ⟨m / t, ?_, n / t, ?_⟩
      · rw [div_pow, div_eq_div_iff ht0 (pow_ne_zero 2 ht0)]
        linear_combination t * hm
      · linear_combination (norm := skip) (1 / t ^ 2) * hn - (1 / t ^ 2) * hm
        field_simp
        ring
    · rintro ⟨k, hk, l, hl⟩
      have hrk : r = k ^ 2 * t := by
        rw [div_eq_iff ht0] at hk
        exact hk
      subst hrk
      obtain ⟨Q, hQ, h2⟩ := halving (r1 := t * k) (r2 := t * k * l) (r3 := t * l) hA hB hC
        h12 h13 h23 (by linear_combination (t ^ 2 * k ^ 2) * hl)
        (by linear_combination t ^ 2 * hl)
      refine ⟨Q, hQ, ?_⟩
      rw [addE_none_left, h2, pt_eq]
      constructor
      · ring
      · linear_combination (-(t ^ 3 * k ^ 2)) * hl

theorem orderEightFamily : OrderEightFamily := by
  intro a ha ha1 hsq
  dsimp only
  obtain ⟨m, hm⟩ := hsq
  have ha0 : a ≠ 0 := ha.ne'
  have hy : a + 1 / a ≠ 0 := by positivity
  have hA : (a - 1 / a) ^ 2 - 1 = -(1 + (1 - 1 / a ^ 2) + (1 - a ^ 2)) := by
    field_simp
    ring
  have hB : -2 * (a - 1 / a) ^ 2 =
      1 * (1 - 1 / a ^ 2) + 1 * (1 - a ^ 2) + (1 - 1 / a ^ 2) * (1 - a ^ 2) := by
    field_simp
    ring
  have hC : (a - 1 / a) ^ 2 = -(1 * (1 - 1 / a ^ 2) * (1 - a ^ 2)) := by
    field_simp
    ring
  have h12 : (1 : ℚ) ≠ 1 - 1 / a ^ 2 := by
    intro h
    have : 1 / a ^ 2 = 0 := by linarith
    simp at this
    exact ha0 this
  have h13 : (1 : ℚ) ≠ 1 - a ^ 2 := by
    intro h
    have : a ^ 2 = 0 := by linarith
    exact ha0 (pow_eq_zero_iff (by norm_num) |>.mp this)
  have h23 : 1 - 1 / a ^ 2 ≠ 1 - a ^ 2 := by
    intro h
    have h' : 1 / a ^ 2 = a ^ 2 := by linarith
    have h4 : a ^ 2 * a ^ 2 = 1 := by
      nth_rewrite 2 [← h']
      field_simp
    have : (a - 1) * ((a + 1) * (a ^ 2 + 1)) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp this with h0 | h0
    · exact ha1 (by linarith)
    · exact absurd h0 (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · simp only [onE, curve, pt]
    field_simp
    ring
  · rw [mulE_two, addE_tangent_slope _ _ _ _ (a + 1 / a) hy (by field_simp; ring), pt_eq]
    constructor
    · field_simp
      ring
    · field_simp
      ring
  · obtain ⟨Q, hQ, h2⟩ := halving (r1 := 1) (r2 := m / a) (r3 := m) hA hB hC h12 h13 h23
      (by rw [div_pow, sq m, ← hm]; field_simp; ring) (by rw [sq m, ← hm]; ring)
    refine ⟨Q, hQ, ?_⟩
    rw [addE_none_left, h2, pt_eq]
    constructor
    · ring
    · rw [show 1 * (m / a) * m = (m * m) / a by ring, ← hm]
      field_simp
      ring

theorem sq_of_eq {r e : ℚ} (h : r = e) (he : IsSquare e) : IsSquare r := h ▸ he


/- TripleCoset: the 2-descent coset criterion for a Diophantine triple (CONTEXT fact 4). -/

theorem double_on_curve {A B C : ℚ} {Q : Pt} {x2 y2 : ℚ} (hQ : onE A B C Q)
    (h : addE A B Q Q = pt x2 y2) : y2 ^ 2 = curve A B C x2 := by
  rcases Q with _ | ⟨x, y⟩
  · simp [addE, pt] at h
  · by_cases hy : y = 0
    · subst hy
      simp [addE, pt] at h
    · rw [show (some (x, y) : Pt) = pt x y from rfl, addE_tangent _ _ _ _ hy, pt_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [onE] at hQ
      unfold curve at hQ ⊢
      linear_combination (norm := skip) hQ
      field_simp
      ring

/-- Chord identity: `(p - e)(x₂ - e)(x₃ - e) = (λ(e - p) + q)²` for a root `e` of the cubic. -/
theorem chord_root {A B C p q x2 y2 e : ℚ} (hpx : p ≠ x2)
    (hP : q ^ 2 = curve A B C p) (hX : y2 ^ 2 = curve A B C x2) (he : curve A B C e = 0) :
    (p - e) * (x2 - e) * (((y2 - q) / (x2 - p)) ^ 2 - A - p - x2 - e) =
      ((y2 - q) / (x2 - p) * (e - p) + q) ^ 2 := by
  have hd : x2 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpx)
  unfold curve at hP hX he
  linear_combination (norm := skip) (-(e - p) / (x2 - p)) * hX + ((e - x2) / (x2 - p)) * hP - he
  field_simp
  ring

theorem not_isSquare_neg {x : ℚ} (hx : x < 0) : ¬ IsSquare x := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

/-- Halving with the prescribed ordinate. -/
theorem halving_signed {A B C e1 e2 e3 x0 y0 r1 r2 r3 : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hC : C = -(e1 * e2 * e3))
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hr1 : x0 - e1 = r1 ^ 2) (hr2 : x0 - e2 = r2 ^ 2) (hr3 : x0 - e3 = r3 ^ 2)
    (hy : y0 ^ 2 = (x0 - e1) * (x0 - e2) * (x0 - e3)) :
    ∃ Q : Pt, onE A B C Q ∧ addE A B Q Q = pt x0 y0 := by
  have hx0 : x0 = e1 + r1 ^ 2 := by linarith
  have hsq : (r1 * r2 * r3) ^ 2 = y0 ^ 2 := by rw [hy, hr1, hr2, hr3]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · obtain ⟨Q, hQ, h2⟩ := halving (r1 := r1) (r2 := r2) (r3 := r3) hA hB hC h12 h13 h23
      (by linarith) (by linarith)
    exact ⟨Q, hQ, by rw [h2, ← hx0, h]⟩
  · obtain ⟨Q, hQ, h2⟩ := halving (r1 := -r1) (r2 := r2) (r3 := r3) hA hB hC h12 h13 h23
      (by rw [neg_sq]; linarith) (by rw [neg_sq]; linarith)
    refine ⟨Q, hQ, ?_⟩
    rw [h2, neg_sq, ← hx0, pt_eq]
    exact ⟨rfl, by linear_combination -h⟩

/-- The third point of a chord lies on the curve. -/
theorem chord_on_curve {A B C p q x2 y2 : ℚ} (hpx : p ≠ x2)
    (hP : q ^ 2 = curve A B C p) (hX : y2 ^ 2 = curve A B C x2) :
    ((y2 - q) / (x2 - p) * (p - (((y2 - q) / (x2 - p)) ^ 2 - A - p - x2)) - q) ^ 2 =
      curve A B C (((y2 - q) / (x2 - p)) ^ 2 - A - p - x2) := by
  have hd : x2 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpx)
  unfold curve at hP hX ⊢
  linear_combination (norm := skip)
    ((((y2 - q) / (x2 - p)) ^ 2 - A - p - x2 - p) / (x2 - p)) * hX +
      (-(((y2 - q) / (x2 - p)) ^ 2 - A - p - x2 - x2) / (x2 - p)) * hP
  field_simp
  ring

/-- `P + (R - P) = R`, with `R - P` computed by the chord through `R` and `-P`. -/
theorem addE_sub_add {A B p q u y : ℚ} (hup : u ≠ p)
    (hx3 : ((-q - y) / (p - u)) ^ 2 - A - u - p ≠ p) :
    addE A B (pt p q) (pt (((-q - y) / (p - u)) ^ 2 - A - u - p)
      ((-q - y) / (p - u) * (u - (((-q - y) / (p - u)) ^ 2 - A - u - p)) - y)) = pt u y := by
  have hd : p - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hup)
  rw [addE_chord_slope _ _ _ _ _ _ (-((-q - y) / (p - u))) (Ne.symm hx3) (by field_simp; ring),
    pt_eq]
  constructor
  · ring
  · field_simp
    ring

/-- Coset ⇒ squares: if `P₀ + 2Q = (u, y)` with `P₀ = (0, h)`, then `(0 - e)(u - e)` is a square
for the root `e = e₁`. -/
theorem coset_sq {A B e1 e2 e3 h u y : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hC : h ^ 2 = -(e1 * e2 * e3)) (hh : h ≠ 0)
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) {Q : Pt} (hQ : onE A B (h ^ 2) Q)
    (hR : addE A B (pt 0 h) (addE A B Q Q) = pt u y) : IsSquare ((0 - e1) * (u - e1)) := by
  have hP0 : h ^ 2 = curve A B (h ^ 2) 0 := by unfold curve; ring
  rcases hX : addE A B Q Q with _ | ⟨x2, y2⟩
  · rw [hX] at hR
    simp only [addE, pt, Option.some.injEq, Prod.mk.injEq] at hR
    obtain ⟨rfl, -⟩ := hR
    exact ⟨0 - e1, by ring⟩
  · have hX' : addE A B Q Q = pt x2 y2 := hX
    rw [hX] at hR
    have d1 := double_isSquare hA hB (by linear_combination hC) hQ hX'
    have d2 := double_isSquare (e1 := e2) (e2 := e1) (e3 := e3) (by rw [hA]; ring)
      (by rw [hB]; ring) (by linear_combination hC) hQ hX'
    have d3 := double_isSquare (e1 := e3) (e2 := e1) (e3 := e2) (by rw [hA]; ring)
      (by rw [hB]; ring) (by linear_combination hC) hQ hX'
    have hXon := double_on_curve hQ hX'
    by_cases hx20 : (0 : ℚ) = x2
    · subst hx20
      have hy2 : y2 ^ 2 = h ^ 2 := by rw [hXon]; unfold curve; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl
      · -- `X = P₀`, so `R = 2P₀` and `u - e₁` is a square by the doubling formula
        rw [show (some (0, y2) : Pt) = pt 0 y2 from rfl, addE_tangent _ _ _ _ hh, pt_eq] at hR
        obtain ⟨hu, -⟩ := hR
        have hE0 : y2 ^ 2 = (0 - e1) * (0 - e2) * (0 - e3) := by rw [hC]; ring
        have := double_sub_root hA hB hh hE0
        rw [hu] at this
        rw [this]
        exact d1.mul (IsSquare.sq _)
      · rw [show (some (0, -h) : Pt) = pt 0 (-h) from rfl, addE_vertical] at hR
        simp [pt] at hR
    · rw [show (some (x2, y2) : Pt) = pt x2 y2 from rfl, addE_chord _ _ _ _ _ _ hx20, pt_eq] at hR
      obtain ⟨hu, -⟩ := hR
      have he1 : curve A B (h ^ 2) e1 = 0 := by unfold curve; rw [hA, hB, hC]; ring
      have k1 := chord_root (e := e1) hx20 hP0 hXon he1
      rw [hu] at k1
      by_cases hx2e : x2 - e1 = 0
      · have hx2 : x2 = e1 := by linarith
        subst hx2
        have hy2 : y2 = 0 := by
          have : y2 ^ 2 = 0 := by rw [hXon]; exact he1
          exact pow_eq_zero_iff (by norm_num) |>.mp this
        subst hy2
        have he0 : x2 ≠ 0 := Ne.symm hx20
        have hu' : u = ((0 - h) / (x2 - 0)) ^ 2 - A - 0 - x2 := hu.symm
        refine sq_of_eq ?_ (d2.mul d3)
        rw [hu']
        field_simp
        rw [hA]
        linear_combination (-(x2 - 0)) * hC
      · refine sq_of_eq ?_ ((IsSquare.sq ((y2 - h) / (x2 - 0) * (e1 - 0) + h)).div d1)
        rw [← k1]
        field_simp

/-- Squares ⇒ coset (generic position): if `(0 - eᵢ)(u - eᵢ)` are squares, `u ≠ 0` and `u` is not a
root, then `(u, y)` lies in `P₀ + 2E(ℚ)`. -/
theorem sq_coset {A B e1 e2 e3 h u y : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hC : h ^ 2 = -(e1 * e2 * e3)) (hh : h ≠ 0)
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hu0 : u ≠ 0) (hu1 : u ≠ e1) (hu2 : u ≠ e2) (hu3 : u ≠ e3)
    (hE : y ^ 2 = curve A B (h ^ 2) u) (s1 : IsSquare ((0 - e1) * (u - e1)))
    (s2 : IsSquare ((0 - e2) * (u - e2))) (s3 : IsSquare ((0 - e3) * (u - e3))) :
    coset2 A B (h ^ 2) (pt 0 h) (pt u y) := by
  have hP0 : (-h) ^ 2 = curve A B (h ^ 2) 0 := by unfold curve; ring
  have he : ∀ e, e = e1 ∨ e = e2 ∨ e = e3 → curve A B (h ^ 2) e = 0 := by
    rintro e (rfl | rfl | rfl) <;> (unfold curve; rw [hA, hB, hC]; ring)
  have hne : ∀ {e}, e = e1 ∨ e = e2 ∨ e = e3 → e ≠ 0 := by
    rintro e he0 rfl
    apply hh
    have : h ^ 2 = 0 := by rcases he0 with h0 | h0 | h0 <;> rw [hC, ← h0] <;> ring
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hu0' : u ≠ 0 := hu0
  have k := fun (e : ℚ) (he' : e = e1 ∨ e = e2 ∨ e = e3) =>
    chord_root (e := e) hu0' hE hP0 (he e he')
  have hon := chord_on_curve hu0' hE hP0
  -- `x₃ - e` is a square for each root
  have sq3 : ∀ e, e = e1 ∨ e = e2 ∨ e = e3 → IsSquare ((0 - e) * (u - e)) → u - e ≠ 0 →
      IsSquare (((-h - y) / (0 - u)) ^ 2 - A - u - 0 - e) := by
    intro e he' hs hue
    have he0 := hne he'
    refine sq_of_eq ?_ ((IsSquare.sq ((-h - y) / (0 - u) * (e - u) + y)).div hs)
    rw [← k e he']
    field_simp
  have q1 := sq3 e1 (Or.inl rfl) s1 (sub_ne_zero.mpr hu1)
  have q2 := sq3 e2 (Or.inr (Or.inl rfl)) s2 (sub_ne_zero.mpr hu2)
  have q3 := sq3 e3 (Or.inr (Or.inr rfl)) s3 (sub_ne_zero.mpr hu3)
  obtain ⟨r1, hr1⟩ := q1
  obtain ⟨r2, hr2⟩ := q2
  obtain ⟨r3, hr3⟩ := q3
  by_cases hx3 : ((-h - y) / (0 - u)) ^ 2 - A - u - 0 = 0
  · -- `X = P₀`: the chord is tangent at `-P₀`, so `R = 2P₀`
    have hBl : B = -2 * ((-h - y) / (0 - u)) * h := by
      have hEu := hE
      unfold curve at hEu
      have hd : (0 : ℚ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu0)
      have e1' : ((-h - y) / (0 - u)) ^ 2 = A + u := by linarith
      have hl : (-h - y) / (0 - u) * u = y + h := by field_simp; ring
      have : u * (B + 2 * ((-h - y) / (0 - u)) * h) = 0 := by
        linear_combination (-1 : ℚ) * hEu + u ^ 2 * e1' + (-(y + (-h - y) / (0 - u) * u - h)) * hl
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hu0
      · linarith
    rw [hx3] at hr1 hr2 hr3
    obtain ⟨Q, hQ, h2⟩ := halving_signed (x0 := 0) (y0 := h) hA hB hC
      h12 h13 h23 (by rw [hr1]; ring) (by rw [hr2]; ring) (by rw [hr3]; ring) (by rw [hC]; ring)
    refine ⟨Q, hQ, ?_⟩
    rw [h2, addE_tangent_slope _ _ _ _ (-((-h - y) / (0 - u))) hh (by rw [hBl]; ring), pt_eq]
    have hd : (0 : ℚ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu0)
    have hl : (-h - y) / (0 - u) * u = y + h := by field_simp; ring
    have e1' : (-((-h - y) / (0 - u))) ^ 2 - A - 0 - 0 = u := by rw [neg_sq]; linarith
    refine ⟨e1', ?_⟩
    rw [e1']
    linear_combination hl
  · obtain ⟨Q, hQ, h2⟩ := halving_signed (x0 := ((-h - y) / (0 - u)) ^ 2 - A - u - 0)
      (y0 := (-h - y) / (0 - u) * (u - (((-h - y) / (0 - u)) ^ 2 - A - u - 0)) - y)
      hA hB hC h12 h13 h23
      (by rw [hr1]; ring) (by rw [hr2]; ring) (by rw [hr3]; ring)
      (by rw [hon, curve_roots hA hB (by linear_combination hC)])
    refine ⟨Q, hQ, ?_⟩
    rw [h2]
    exact addE_sub_add hu0 hx3

/-- `P₀ + 2(-P₀) = -P₀` on the triple curve. -/
theorem neg_base_coset {A B h : ℚ} (hh : h ≠ 0) :
    addE A B (pt 0 h) (addE A B (pt 0 (-h)) (pt 0 (-h))) = pt 0 (-h) := by
  have hh' : -h ≠ 0 := neg_ne_zero.mpr hh
  rw [addE_tangent_slope _ _ _ _ (-(B / (2 * h))) hh' (by field_simp; ring)]
  by_cases hx : (-(B / (2 * h))) ^ 2 - A - 0 - 0 = 0
  · have hpt : pt ((-(B / (2 * h))) ^ 2 - A - 0 - 0)
        (-(B / (2 * h)) * (0 - ((-(B / (2 * h))) ^ 2 - A - 0 - 0)) - -h) = pt 0 h := by
      rw [pt_eq, hx]
      constructor <;> ring
    rw [hpt, addE_tangent_slope _ _ _ _ (B / (2 * h)) hh (by field_simp; ring), pt_eq]
    constructor
    · linear_combination hx
    · rw [show (B / (2 * h)) ^ 2 - A - 0 - 0 = 0 by linear_combination hx]
      ring
  · rw [addE_chord_slope _ _ _ _ _ _ (B / (2 * h)) (Ne.symm hx) (by ring), pt_eq]
    constructor <;> ring

theorem tripleCoset : TripleCoset := by
  intro a b c d y hord
  dsimp only
  intro hE
  have ha : a ≠ 0 := hord.2 a (by simp)
  have hb : b ≠ 0 := hord.2 b (by simp)
  have hc : c ≠ 0 := hord.2 c (by simp)
  have hnd := hord.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hab, hac⟩, hbc'⟩ := hnd
  have hh : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hA : a2 a b c = -(-(b * c) + -(a * c) + -(a * b)) := by unfold a2; ring
  have hB : a4 a b c = -(b * c) * -(a * c) + -(b * c) * -(a * b) + -(a * c) * -(a * b) := by
    unfold a4; ring
  have hC : (a * b * c) ^ 2 = -(-(b * c) * -(a * c) * -(a * b)) := by ring
  have h12 : -(b * c) ≠ -(a * c) := by
    intro h; apply hab
    have : c * (a - b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hc
    · linarith
  have h13 : -(b * c) ≠ -(a * b) := by
    intro h; apply hac
    have : b * (a - c) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hb
    · linarith
  have h23 : -(a * c) ≠ -(a * b) := by
    intro h; apply hbc'
    have : a * (b - c) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' ha
    · linarith
  -- the three square classes versus the three bonds
  have t1 : (0 - -(b * c)) * (a * b * c * d - -(b * c)) = (b * c) ^ 2 * (a * d + 1) := by ring
  have t2 : (0 - -(a * c)) * (a * b * c * d - -(a * c)) = (a * c) ^ 2 * (b * d + 1) := by ring
  have t3 : (0 - -(a * b)) * (a * b * c * d - -(a * b)) = (a * b) ^ 2 * (c * d + 1) := by ring
  have hEc : y ^ 2 = curve (a2 a b c) (a4 a b c) ((a * b * c) ^ 2) (a * b * c * d) := hE
  constructor
  · rintro ⟨ead, ebd, ecd⟩
    unfold Edge at ead ebd ecd
    by_cases hd0 : d = 0
    · subst hd0
      have hy : y ^ 2 = (a * b * c) ^ 2 := by rw [hEc]; unfold curve; ring
      rw [mul_zero]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl | rfl
      · exact ⟨none, trivial, rfl⟩
      · exact ⟨pt 0 (-(a * b * c)), by simp only [onE, curve, pt]; ring, neg_base_coset hh⟩
    have hu0 : a * b * c * d ≠ 0 := mul_ne_zero hh hd0
    by_cases hu1 : a * b * c * d = -(b * c)
    · have hy : y = 0 := by
        have : y ^ 2 = 0 := by rw [hEc, hu1]; unfold curve; rw [hA, hB, hC]; ring
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      have hd' : d = -1 / a := by
        have h1 : (b * c) * (a * d + 1) = 0 := by linear_combination hu1
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h (by positivity)
        · rw [eq_div_iff (by assumption)]
          linarith
      have key := (antipodeMark a b c hord).1
      have e : pt (a * b * c * d) y = pt (-b * c) 0 := by rw [pt_eq]; constructor <;> [linear_combination hu1; exact hy]
      rw [e]
      exact key.mpr ⟨by rwa [hd', show b * (-1 / a) + 1 = 1 - b / a by ring] at ebd,
        by rwa [hd', show c * (-1 / a) + 1 = 1 - c / a by ring] at ecd⟩
    by_cases hu2 : a * b * c * d = -(a * c)
    · have hy : y = 0 := by
        have : y ^ 2 = 0 := by rw [hEc, hu2]; unfold curve; rw [hA, hB, hC]; ring
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      have hd' : d = -1 / b := by
        have h1 : (a * c) * (b * d + 1) = 0 := by linear_combination hu2
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h (by positivity)
        · rw [eq_div_iff (by assumption)]
          linarith
      have hord' : Ordinary [b, a, c] := by
        refine ⟨?_, fun x hx => hord.2 x (by simp at hx ⊢; tauto)⟩
        simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨Ne.symm hab, hbc'⟩, hac⟩
      have key := (antipodeMark b a c hord').1
      rw [show a2 b a c = a2 a b c by unfold a2; ring, show a4 b a c = a4 a b c by unfold a4; ring,
        show b * a * c = a * b * c by ring] at key
      have e : pt (a * b * c * d) y = pt (-a * c) 0 := by rw [pt_eq]; constructor <;> [linear_combination hu2; exact hy]
      rw [e]
      exact key.mpr ⟨by rwa [hd', show a * (-1 / b) + 1 = 1 - a / b by ring] at ead,
        by rwa [hd', show c * (-1 / b) + 1 = 1 - c / b by ring] at ecd⟩
    by_cases hu3 : a * b * c * d = -(a * b)
    · have hy : y = 0 := by
        have : y ^ 2 = 0 := by rw [hEc, hu3]; unfold curve; rw [hA, hB, hC]; ring
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      have hd' : d = -1 / c := by
        have h1 : (a * b) * (c * d + 1) = 0 := by linear_combination hu3
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h (by positivity)
        · rw [eq_div_iff (by assumption)]
          linarith
      have hord' : Ordinary [c, a, b] := by
        refine ⟨?_, fun x hx => hord.2 x (by simp at hx ⊢; tauto)⟩
        simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨Ne.symm hac, Ne.symm hbc'⟩, hab⟩
      have key := (antipodeMark c a b hord').1
      rw [show a2 c a b = a2 a b c by unfold a2; ring, show a4 c a b = a4 a b c by unfold a4; ring,
        show c * a * b = a * b * c by ring] at key
      have e : pt (a * b * c * d) y = pt (-a * b) 0 := by rw [pt_eq]; constructor <;> [linear_combination hu3; exact hy]
      rw [e]
      exact key.mpr ⟨by rwa [hd', show a * (-1 / c) + 1 = 1 - a / c by ring] at ead,
        by rwa [hd', show b * (-1 / c) + 1 = 1 - b / c by ring] at ebd⟩
    exact sq_coset hA hB hC hh h12 h13 h23 hu0 hu1 hu2 hu3 hEc
      (by rw [t1]; exact (IsSquare.sq _).mul ead) (by rw [t2]; exact (IsSquare.sq _).mul ebd)
      (by rw [t3]; exact (IsSquare.sq _).mul ecd)
  · rintro ⟨Q, hQ, hR⟩
    have s1 := coset_sq hA hB hC hh h12 h13 hQ hR
    have s2 := coset_sq (e1 := -(a * c)) (e2 := -(b * c)) (e3 := -(a * b))
      (by rw [hA]; ring) (by rw [hB]; ring) (by rw [hC]; ring) hh (Ne.symm h12) h23 hQ hR
    have s3 := coset_sq (e1 := -(a * b)) (e2 := -(b * c)) (e3 := -(a * c))
      (by rw [hA]; ring) (by rw [hB]; ring) (by rw [hC]; ring) hh (Ne.symm h13) (Ne.symm h23) hQ hR
    rw [t1] at s1
    rw [t2] at s2
    rw [t3] at s3
    refine ⟨?_, ?_, ?_⟩
    · exact sq_of_eq (by field_simp) (s1.div (IsSquare.sq (b * c)))
    · exact sq_of_eq (by field_simp) (s2.div (IsSquare.sq (a * c)))
    · exact sq_of_eq (by field_simp) (s3.div (IsSquare.sq (a * b)))

end TorsionSpec
