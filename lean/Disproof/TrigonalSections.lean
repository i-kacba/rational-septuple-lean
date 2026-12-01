import Disproof.Trigonal568
namespace TrigonalSections
set_option maxHeartbeats 0

abbrev Point := (ℤ × ℤ) × (ℤ × ℤ)
/-- Coordinates in the order used for the divisor presentation. -/
def points : Fin 14 → Point := ![⟨⟨-8, 1⟩, ⟨-16, 1⟩⟩, ⟨⟨0, 1⟩, ⟨-24, 1⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩⟩, ⟨⟨16, 3⟩, ⟨-8, 1⟩⟩, ⟨⟨4, 1⟩, ⟨-4, 1⟩⟩, ⟨⟨4, 1⟩, ⟨-8, 1⟩⟩, ⟨⟨4, 1⟩, ⟨1, 0⟩⟩, ⟨⟨6, 1⟩, ⟨-12, 1⟩⟩, ⟨⟨8, 1⟩, ⟨-12, 1⟩⟩, ⟨⟨8, 1⟩, ⟨-16, 1⟩⟩, ⟨⟨8, 1⟩, ⟨-8, 1⟩⟩, ⟨⟨1, 0⟩, ⟨-12, 1⟩⟩, ⟨⟨1, 0⟩, ⟨-16, 1⟩⟩, ⟨⟨1, 0⟩, ⟨1, 0⟩⟩]

/-- Type 0 is a vertical fibre, type 1 is horizontal, and type 2 is a graph.
The four coefficients give the section a + b l + c k + d k l in the affine chart. -/
structure Cut where
  kind : ℕ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  scalar : ℤ
  zeros : List (Fin 14)

def cuts : Fin 12 → Cut := ![⟨0, 0, 0, 1, 0, -1024, [1, 2, 2]⟩,
  ⟨0, -4, 0, 1, 0, 64, [4, 5, 6]⟩,
  ⟨0, -8, 0, 1, 0, 32, [8, 9, 10]⟩,
  ⟨0, 1, 0, 0, 0, 3, [11, 12, 13]⟩,
  ⟨1, 16, 1, 0, 0, -128, [0, 9, 12]⟩,
  ⟨1, 1, 0, 0, 0, 1, [2, 6, 13]⟩,
  ⟨1, 8, 1, 0, 0, 32, [3, 5, 10]⟩,
  ⟨1, 12, 1, 0, 0, 256, [7, 8, 11]⟩,
  ⟨2, -32, 0, 12, 1, -128, [0, 2, 4, 4, 10, 11]⟩,
  ⟨2, -192, -8, 48, 3, 128, [1, 3, 3, 3, 8, 12]⟩,
  ⟨2, -96, -4, 20, 1, 32, [1, 3, 6, 6, 7, 9]⟩,
  ⟨2, -8, 1, 3, 0, -4, [3, 3, 4, 9, 13, 13]⟩]

def curve {R : Type*} [CommRing R] (k r l w : R) : R :=
  (k^2*r-4*k*r^2)*l^3 + (3*k^3+4*k^2*r-80*k*r^2)*l^2*w +
  (84*k^3-576*k^2*r+1024*k*r^2-1024*r^3)*l*w^2 +
  (576*k^3-6016*k^2*r+20480*k*r^2-24576*r^3)*w^3

theorem affine_model (k l : ℚ) : curve k 1 l 1 = Trigonal568.canonical k l 1 := by
  unfold curve Trigonal568.canonical; ring

def param {R : Type*} [CommRing R] (c : Cut) (s t : R) : (R × R) × (R × R) :=
  if c.kind=0 then ((-c.a,c.c),(s,t))
  else if c.kind=1 then ((s,t),(-c.a,c.b))
  else ((s,t),(-((c.a:R)*t+c.c*s),(c.b:R)*t+c.d*s))

def argument (c : Cut) (p : Fin 14) := if c.kind=0 then (points p).2 else (points p).1
def linear (c : Cut) (p : Fin 14) (s t : ℚ) : ℚ :=
  let z := argument c p
  z.2*s-z.1*t

theorem intersections (i : Fin 12) (s t : ℚ) : let c := cuts i; let q := param c s t
    curve q.1.1 q.1.2 q.2.1 q.2.2 = c.scalar*(c.zeros.map (fun p => linear c p s t)).prod := by
  fin_cases i
  · change curve (-(0:ℚ)) (1:ℚ) s t = (-1024:ℚ)*(((1:ℚ)*s-(-24:ℚ)*t)*(((0:ℚ)*s-(1:ℚ)*t)*(((0:ℚ)*s-(1:ℚ)*t)*1)))
    unfold curve; ring
  · change curve (-(-4:ℚ)) (1:ℚ) s t = (64:ℚ)*(((1:ℚ)*s-(-4:ℚ)*t)*(((1:ℚ)*s-(-8:ℚ)*t)*(((0:ℚ)*s-(1:ℚ)*t)*1)))
    unfold curve; ring
  · change curve (-(-8:ℚ)) (1:ℚ) s t = (32:ℚ)*(((1:ℚ)*s-(-12:ℚ)*t)*(((1:ℚ)*s-(-16:ℚ)*t)*(((1:ℚ)*s-(-8:ℚ)*t)*1)))
    unfold curve; ring
  · change curve (-(1:ℚ)) (0:ℚ) s t = (3:ℚ)*(((1:ℚ)*s-(-12:ℚ)*t)*(((1:ℚ)*s-(-16:ℚ)*t)*(((0:ℚ)*s-(1:ℚ)*t)*1)))
    unfold curve; ring
  · change curve s t (-(16:ℚ)) (1:ℚ) = (-128:ℚ)*(((1:ℚ)*s-(-8:ℚ)*t)*(((1:ℚ)*s-(8:ℚ)*t)*(((0:ℚ)*s-(1:ℚ)*t)*1)))
    unfold curve; ring
  · change curve s t (-(1:ℚ)) (0:ℚ) = (1:ℚ)*(((1:ℚ)*s-(0:ℚ)*t)*(((1:ℚ)*s-(4:ℚ)*t)*(((0:ℚ)*s-(1:ℚ)*t)*1)))
    unfold curve; ring
  · change curve s t (-(8:ℚ)) (1:ℚ) = (32:ℚ)*(((3:ℚ)*s-(16:ℚ)*t)*(((1:ℚ)*s-(4:ℚ)*t)*(((1:ℚ)*s-(8:ℚ)*t)*1)))
    unfold curve; ring
  · change curve s t (-(12:ℚ)) (1:ℚ) = (256:ℚ)*(((1:ℚ)*s-(6:ℚ)*t)*(((1:ℚ)*s-(8:ℚ)*t)*(((0:ℚ)*s-(1:ℚ)*t)*1)))
    unfold curve; ring
  · change curve s t (-((-32:ℚ)*t+(12:ℚ)*s)) ((0:ℚ)*t+(1:ℚ)*s) = (-128:ℚ)*(((1:ℚ)*s-(-8:ℚ)*t)*(((1:ℚ)*s-(0:ℚ)*t)*(((1:ℚ)*s-(4:ℚ)*t)*(((1:ℚ)*s-(4:ℚ)*t)*(((1:ℚ)*s-(8:ℚ)*t)*(((0:ℚ)*s-(1:ℚ)*t)*1))))))
    unfold curve; ring
  · change curve s t (-((-192:ℚ)*t+(48:ℚ)*s)) ((-8:ℚ)*t+(3:ℚ)*s) = (128:ℚ)*(((1:ℚ)*s-(0:ℚ)*t)*(((3:ℚ)*s-(16:ℚ)*t)*(((3:ℚ)*s-(16:ℚ)*t)*(((3:ℚ)*s-(16:ℚ)*t)*(((1:ℚ)*s-(8:ℚ)*t)*(((0:ℚ)*s-(1:ℚ)*t)*1))))))
    unfold curve; ring
  · change curve s t (-((-96:ℚ)*t+(20:ℚ)*s)) ((-4:ℚ)*t+(1:ℚ)*s) = (32:ℚ)*(((1:ℚ)*s-(0:ℚ)*t)*(((3:ℚ)*s-(16:ℚ)*t)*(((1:ℚ)*s-(4:ℚ)*t)*(((1:ℚ)*s-(4:ℚ)*t)*(((1:ℚ)*s-(6:ℚ)*t)*(((1:ℚ)*s-(8:ℚ)*t)*1))))))
    unfold curve; ring
  · change curve s t (-((-8:ℚ)*t+(3:ℚ)*s)) ((1:ℚ)*t+(0:ℚ)*s) = (-4:ℚ)*(((3:ℚ)*s-(16:ℚ)*t)*(((3:ℚ)*s-(16:ℚ)*t)*(((1:ℚ)*s-(4:ℚ)*t)*(((1:ℚ)*s-(8:ℚ)*t)*(((0:ℚ)*s-(1:ℚ)*t)*(((0:ℚ)*s-(1:ℚ)*t)*1))))))
    unfold curve; ring

def same (v w : ℤ × ℤ) : Bool := decide (v.1*w.2=v.2*w.1 ∧ v≠(0,0) ∧ w≠(0,0))

theorem named_zeros : ∀ i : Fin 12, let c := cuts i
    c.scalar≠0 ∧ (c.kind=2 → c.a*c.d≠c.b*c.c) ∧ c.zeros.all (fun p =>
      let z := argument c p; let q := param c z.1 z.2
      same q.1 (points p).1 && same q.2 (points p).2) := by decide +kernel

/-- Columns are the fourteen points followed by the two ruling classes. -/
def relations : Matrix (Fin 12) (Fin 16) ℤ := fun i j =>
  let c := cuts i
  if h : j.val<14 then (c.zeros.count ⟨j.val,h⟩ : ℤ)
  else if j.val=14 then (if c.kind=1 then 0 else -1) else (if c.kind=0 then 0 else -1)

def free : Fin 4 → Fin 16 := ![8, 10, 11, 13]
def selectFree : Matrix (Fin 4) (Fin 16) ℤ := fun i j => if free i=j then 1 else 0
def coordinates : Matrix (Fin 16) (Fin 4) ℤ := ![![-78, 10, 21, 48],
   ![79, -12, -21, -45],
   ![-32, 6, 9, 18],
   ![-43, 7, 12, 25],
   ![38, -4, -10, -23],
   ![-6, 1, 2, 4],
   ![-17, 3, 5, 10],
   ![-50, 9, 13, 29],
   ![1, 0, 0, 0],
   ![14, -1, -3, -9],
   ![0, 1, 0, 0],
   ![0, 0, 1, 0],
   ![15, 0, -4, -10],
   ![0, 0, 0, 1],
   ![15, 0, -3, -9],
   ![-49, 9, 14, 29]]
private def witness : Matrix (Fin 16) (Fin 12) ℤ := ![![-4, 30, 28, -36, 9, 16, -30, 23, -8, 27, -23, -14],
   ![4, -31, -28, 36, -9, -17, 31, -24, 9, -27, 24, 13],
   ![-1, 13, 11, -15, 4, 7, -13, 10, -4, 11, -10, -5],
   ![-2, 17, 15, -20, 5, 9, -17, 13, -5, 15, -13, -7],
   ![2, -14, -14, 17, -4, -8, 14, -11, 4, -13, 11, 7],
   ![0, 3, 2, -3, 1, 1, -2, 2, -1, 2, -2, -1],
   ![-1, 7, 6, -8, 2, 4, -7, 5, -2, 6, -5, -3],
   ![-2, 20, 17, -23, 6, 10, -20, 16, -6, 17, -15, -8],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![1, -5, -5, 6, -1, -3, 5, -4, 1, -5, 4, 3],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![1, -5, -6, 7, -1, -3, 5, -4, 1, -5, 4, 3],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![1, -5, -6, 6, -1, -3, 5, -4, 1, -5, 4, 3],
   ![-2, 20, 17, -23, 6, 10, -20, 15, -6, 17, -15, -8]]

/-- Every generator is an integral combination of the selected four modulo the displayed relations. -/
theorem generation : coordinates * selectFree + witness * relations = 1 := by decide +kernel

end TrigonalSections
