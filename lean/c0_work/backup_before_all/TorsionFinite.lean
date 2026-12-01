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

/- FiniteMinimum by finite certificates. For each `d < 193` (resp. `769`) with `d % 24 = 1`, either
`d` is not squarefree or some prime factor `p` has `¬ splitSupport A p`. For a prime with roots `±ρ`
of the defining condition, the certificate is a non-square `1 ± ρ`, checked by Euler's criterion. -/

theorem nonsq_of_euler {p : ℕ} [Fact p.Prime] {a : ZMod p} (h0 : a ≠ 0) (h1 : a ^ (p / 2) ≠ 1) :
    ¬ IsSquare a := fun h => h1 ((ZMod.euler_criterion p h0).mp h)

theorem not_split_noroot {A : Bool} {p : ℕ}
    (h : ∀ r : ZMod p, ¬ (if A then 3 * r ^ 2 = 4 else r ^ 2 = -4)) : ¬ splitSupport A p := by
  rintro ⟨r, u, v, hr, -, -⟩
  exact h r hr

theorem not_split_of_cert {p : ℕ} [Fact p.Prime] (A : Bool) (ρ : ZMod p)
    (hρ : if A then 3 * ρ ^ 2 = 4 else ρ ^ 2 = -4) (h3 : (3 : ZMod p) ≠ 0)
    (hns : ¬ IsSquare (1 + ρ) ∨ ¬ IsSquare (1 - ρ)) : ¬ splitSupport A p := by
  rintro ⟨r, u, v, hr, hu, hv⟩
  have hr2 : r ^ 2 = ρ ^ 2 := by
    cases A
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr hρ
      rw [hr, hρ]
    · simp only [↓reduceIte] at hr hρ
      have : (3 : ZMod p) * (r ^ 2 - ρ ^ 2) = 0 := by linear_combination hr - hρ
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h3
      · exact sub_eq_zero.mp h
  have : (r - ρ) * (r + ρ) = 0 := by linear_combination hr2
  rcases mul_eq_zero.mp this with h | h
  · have hrρ : r = ρ := sub_eq_zero.mp h
    subst hrρ
    rcases hns with hn | hn
    · exact hn ⟨u, by linear_combination (-1 : ZMod p) * hu⟩
    · exact hn ⟨v, by linear_combination (-1 : ZMod p) * hv⟩
  · have hrρ : r = -ρ := eq_neg_of_add_eq_zero_left h
    subst hrρ
    rcases hns with hn | hn
    · exact hn ⟨v, by linear_combination (-1 : ZMod p) * hv⟩
    · exact hn ⟨u, by linear_combination (-1 : ZMod p) * hu⟩

instance fact_5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance fact_73 : Fact (Nat.Prime 73) := ⟨by norm_num⟩
instance fact_97 : Fact (Nat.Prime 97) := ⟨by norm_num⟩
instance fact_193 : Fact (Nat.Prime 193) := ⟨by norm_num⟩
instance fact_241 : Fact (Nat.Prime 241) := ⟨by norm_num⟩
instance fact_313 : Fact (Nat.Prime 313) := ⟨by norm_num⟩
instance fact_337 : Fact (Nat.Prime 337) := ⟨by norm_num⟩
instance fact_409 : Fact (Nat.Prime 409) := ⟨by norm_num⟩
instance fact_433 : Fact (Nat.Prime 433) := ⟨by norm_num⟩
instance fact_457 : Fact (Nat.Prime 457) := ⟨by norm_num⟩
instance fact_577 : Fact (Nat.Prime 577) := ⟨by norm_num⟩
instance fact_601 : Fact (Nat.Prime 601) := ⟨by norm_num⟩
instance fact_673 : Fact (Nat.Prime 673) := ⟨by norm_num⟩

set_option maxRecDepth 100000 in
theorem ns_true_5 : ¬ splitSupport true 5 :=
  not_split_noroot (by decide)

set_option maxRecDepth 100000 in
theorem ns_true_73 : ¬ splitSupport true 73 :=
  not_split_of_cert true (14 : ZMod 73) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_true_97 : ¬ splitSupport true 97 :=
  not_split_of_cert true (39 : ZMod 97) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_5 : ¬ splitSupport false 5 :=
  not_split_of_cert false (1 : ZMod 5) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_7 : ¬ splitSupport false 7 :=
  not_split_noroot (by decide)

set_option maxRecDepth 100000 in
theorem ns_false_11 : ¬ splitSupport false 11 :=
  not_split_noroot (by decide)

set_option maxRecDepth 100000 in
theorem ns_false_13 : ¬ splitSupport false 13 :=
  not_split_of_cert false (3 : ZMod 13) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_17 : ¬ splitSupport false 17 :=
  not_split_of_cert false (8 : ZMod 17) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_73 : ¬ splitSupport false 73 :=
  not_split_of_cert false (19 : ZMod 73) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_97 : ¬ splitSupport false 97 :=
  not_split_of_cert false (44 : ZMod 97) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_193 : ¬ splitSupport false 193 :=
  not_split_of_cert false (31 : ZMod 193) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_241 : ¬ splitSupport false 241 :=
  not_split_of_cert false (113 : ZMod 241) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_313 : ¬ splitSupport false 313 :=
  not_split_of_cert false (50 : ZMod 313) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_337 : ¬ splitSupport false 337 :=
  not_split_of_cert false (41 : ZMod 337) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_409 : ¬ splitSupport false 409 :=
  not_split_of_cert false (123 : ZMod 409) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_433 : ¬ splitSupport false 433 :=
  not_split_of_cert false (75 : ZMod 433) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_457 : ¬ splitSupport false 457 :=
  not_split_of_cert false (218 : ZMod 457) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_577 : ¬ splitSupport false 577 :=
  not_split_of_cert false (48 : ZMod 577) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_601 : ¬ splitSupport false 601 :=
  not_split_of_cert false (250 : ZMod 601) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_673 : ¬ splitSupport false 673 :=
  not_split_of_cert false (116 : ZMod 673) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

theorem finiteMinimum : FiniteMinimum := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨h1, hsf, hmod, hp⟩ := hd
    by_contra hlt
    push Not at hlt
    obtain ⟨k, rfl⟩ : ∃ k, d = 24 * k + 1 := ⟨d / 24, by omega⟩
    have hk : k < 8 := by omega
    interval_cases k
    · omega
    · exact absurd (Nat.isUnit_iff.mp (hsf 5 (by norm_num))) (by norm_num)
    · exact absurd (Nat.isUnit_iff.mp (hsf 7 (by norm_num))) (by norm_num)
    · exact ns_true_73 (hp 73 (by norm_num) (by norm_num)).2
    · exact ns_true_97 (hp 97 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 11 (by norm_num))) (by norm_num)
    · exact ns_true_5 (hp 5 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 13 (by norm_num))) (by norm_num)
  · obtain ⟨h1, hsf, hmod, hp⟩ := hd
    by_contra hlt
    push Not at hlt
    obtain ⟨k, rfl⟩ : ∃ k, d = 24 * k + 1 := ⟨d / 24, by omega⟩
    have hk : k < 32 := by omega
    interval_cases k
    · omega
    · exact absurd (Nat.isUnit_iff.mp (hsf 5 (by norm_num))) (by norm_num)
    · exact absurd (Nat.isUnit_iff.mp (hsf 7 (by norm_num))) (by norm_num)
    · exact ns_false_73 (hp 73 (by norm_num) (by norm_num)).2
    · exact ns_false_97 (hp 97 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 11 (by norm_num))) (by norm_num)
    · exact ns_false_5 (hp 5 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 13 (by norm_num))) (by norm_num)
    · exact ns_false_193 (hp 193 (by norm_num) (by norm_num)).2
    · exact ns_false_7 (hp 7 (by norm_num) (by norm_num)).2
    · exact ns_false_241 (hp 241 (by norm_num) (by norm_num)).2
    · exact ns_false_5 (hp 5 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 17 (by norm_num))) (by norm_num)
    · exact ns_false_313 (hp 313 (by norm_num) (by norm_num)).2
    · exact ns_false_337 (hp 337 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 19 (by norm_num))) (by norm_num)
    · exact ns_false_5 (hp 5 (by norm_num) (by norm_num)).2
    · exact ns_false_409 (hp 409 (by norm_num) (by norm_num)).2
    · exact ns_false_433 (hp 433 (by norm_num) (by norm_num)).2
    · exact ns_false_457 (hp 457 (by norm_num) (by norm_num)).2
    · exact ns_false_13 (hp 13 (by norm_num) (by norm_num)).2
    · exact ns_false_5 (hp 5 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 23 (by norm_num))) (by norm_num)
    · exact ns_false_7 (hp 7 (by norm_num) (by norm_num)).2
    · exact ns_false_577 (hp 577 (by norm_num) (by norm_num)).2
    · exact ns_false_601 (hp 601 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 5 (by norm_num))) (by norm_num)
    · exact ns_false_11 (hp 11 (by norm_num) (by norm_num)).2
    · exact ns_false_673 (hp 673 (by norm_num) (by norm_num)).2
    · exact ns_false_17 (hp 17 (by norm_num) (by norm_num)).2
    · exact ns_false_7 (hp 7 (by norm_num) (by norm_num)).2
    · exact ns_false_5 (hp 5 (by norm_num) (by norm_num)).2

end TorsionSpec
