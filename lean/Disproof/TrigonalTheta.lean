import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Tritangent sections and the finite arithmetic for 2-saturation. -/
namespace TrigonalTheta

set_option maxHeartbeats 0

def curve {R : Type*} [CommRing R] (x r y w : R) : R :=
  (x^2*r+x*r^2)*y^3 + (3*x^3+x^2*r-3*x*r^2-r^3)*y^2*w +
  (3*x^3-6*x^2*r-2*x*r^2+3*r^3)*y*w^2 + (-4*x^2*r+6*x*r^2-2*r^3)*w^3

def cut {R : Type*} [CommRing R] (a b c d x r : R) : R :=
  curve x r (-(a*r+b*x)) (c*r+d*x)

theorem odd_five {R : Type*} [CommRing R] (hp : (5 : R) = 0) (x r : R) :
    cut 1 2 2 1 x r = x^4*(-r + x)^2 := by
  unfold cut curve
  linear_combination (-6*r^6 - 4*r^5*x + r^4*x^2 + 3*r^3*x^3 + 2*r^2*x^4 + 3*r*x^5 + x^6) * hp

theorem first_thirty_seven {R : Type*} [CommRing R] (hp : (37 : R) = 0) (x r : R) :
    cut 1 18 1 24 x r = 31*(r^3 + 27*r^2*x + 28*r*x^2 + x^3)^2 := by
  unfold cut curve
  linear_combination (-r^6 - 56*r^5*x - 891*r^4*x^2 - 2828*r^3*x^3 + 1364*r^2*x^4 + 172*r*x^5 - 211*x^6) * hp

theorem second_thirty_seven {R : Type*} [CommRing R] (hp : (37 : R) = 0) (x r : R) :
    cut 1 20 31 13 x r = 21*(15*r + x)^2*(9*r^2 + 35*r*x + x^2)^2 := by
  unfold cut curve
  linear_combination (-12033*r^6 - 80635*r^5*x - 168034*r^4*x^2 - 29493*r^3*x^3 - 2387*r^2*x^4 - 95*r*x^5 + 147*x^6) * hp

theorem first_ninety_seven {R : Type*} [CommRing R] (hp : (97 : R) = 0) (x r : R) :
    cut 1 51 13 89 x r = 49*(58*r^3 + 60*r^2*x + 57*r*x^2 + x^3)^2 := by
  unfold cut curve
  linear_combination (-1750*r^6 - 4660*r^5*x - 12974*r^4*x^2 - 13808*r^3*x^3 + 36825*r^2*x^4 - 5690*r*x^5 - 5335*x^6) * hp

theorem second_ninety_seven {R : Type*} [CommRing R] (hp : (97 : R) = 0) (x r : R) :
    cut 1 93 48 50 x r = 2*x^2*(20*r^2 + 87*r*x + x^2)^2 := by
  unfold cut curve
  linear_combination (-2352*r^6 - 7107*r^5*x - 4494*r^4*x^2 + 3150*r^3*x^3 + 1234*r^2*x^4 + 4633*r*x^5 + 6184*x^6) * hp

/-- Legendre symbols of the ratio of two cuts at the three points, divided
by its value at the base point. Division can be replaced by multiplication. -/
private def products {p : ℕ} (a b c d A B C D : ZMod p) : Fin 3 → ZMod p :=
  ![(a+b)*(A+B)*d*D,(a+b+c+d)*(A+B+C+D)*d*D,b*B*d*D]

theorem pairing_bits :
    (∀ i : Fin 3, (products (p:=37) 1 18 1 24 1 20 31 13 i)^18 =
      (![-1,1,1] : Fin 3 → ZMod 37) i) ∧
    (∀ i : Fin 3, (products (p:=97) 1 51 13 89 1 93 48 50 i)^48 = -1) := by
  decide +kernel

abbrev K := QuadraticAlgebra (ZMod 7) (-1) 0
private def emb (a : ZMod 7) : K := algebraMap _ _ a
private def bad (z : K) : Bool := z.norm^3 == -1

theorem scalar_square_passes (a : ZMod 7) (z : K) : bad (emb a*z^2) = false := by
  simp only [bad, emb, map_mul, map_pow, QuadraticAlgebra.norm_algebraMap]
  have h : ∀ a b : ZMod 7, ((a^2*b^2)^3 == -1) = false := by decide
  exact h a z.norm

private def probes : List K := (List.range 7).flatMap fun a =>
  (List.range 3).map fun b => ⟨a,b+1⟩

private def graph (a b c d : ZMod 7) : Bool :=
  a*d==b*c || probes.any fun t => bad (cut (emb a) (emb b) (emb c) (emb d) t 1)

theorem nondegenerate_seven :
    (∀ b c d : ZMod 7, graph 1 b c d = true) ∧
    (∀ c d : ZMod 7, graph 0 1 c d = true) := by decide +kernel

private def proj : Option (ZMod 7) → K × K
  | none => (1,0)
  | some z => (emb z,1)

/-- For a union of two ruling lines the two odd fibre divisors would
both be supported at their common point. -/
theorem degenerate_seven : ∀ i j : Option (ZMod 7),
    let (a,b) := proj i
    let (c,d) := proj j
    probes.any (fun t => bad (curve a b t 1*(d*t-c)) ||
                         bad (curve t 1 c d*(b*t-a))) = true := by decide +kernel

end TrigonalTheta
