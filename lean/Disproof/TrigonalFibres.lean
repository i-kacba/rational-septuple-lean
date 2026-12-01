import Disproof.Trigonal568

/-! Exact ruling fibres supporting the fourteen rational points in the saturation. -/
namespace TrigonalFibres

set_option maxHeartbeats 0

def num (x y : ℚ) := 16*x^2*y^2 - 4*x^2*y + 8*x*y^2 - 20*x*y + 4*x - 8*y^2 + 8
def den (x y : ℚ) := 4*x*y^2 - 2*x*y + x - 2*y^2 - y + 1
def ruling (x k d : ℚ) := 2048*d^4 + 64*d^3*k*x^3 - 1280*d^3*k + 288*d^2*k^2 - 28*d*k^3 + k^4 + x^2*(-448*d^3*k + 128*d^2*k^2 - 12*d*k^3) + x*(1024*d^4 - 768*d^3*k + 288*d^2*k^2 - 48*d*k^3 + 3*k^4)

theorem adjoints (x y : ℚ) : Trigonal568.adjL x y = x*num x y ∧ Trigonal568.adjA x y = x*den x y := by
  unfold Trigonal568.adjL Trigonal568.adjA num den; constructor <;> ring

theorem equation (x y : ℚ) : ruling x (num x y) (den x y) =
    Trigonal568.pencil x y * (256*(12*x^4*y^3 - 3*x^4*y^2 + 16*x^3*y^4 - 14*x^3*y^3 - 3*x^3*y^2 - 3*x^3*y + x^3 - 32*x^2*y^4 + 2*x^2*y^2 + 3*x^2*y + x^2 + 20*x*y^4 + 10*x*y^3 - 2*x*y^2 + 2*x*y - 2*x - 4*y^4 - 4*y^3)) := by
  unfold ruling num den Trigonal568.pencil; ring

theorem common_zero (x y : ℚ) :
    (-8*(2*x - 1)*(4*x^3*y + 2*x^3 - 10*x^2*y + 5*x^2 + 8*x*y - 6*x - 2*y + 1))*num x y + (32*(2*x - 1)*(4*x^4*y + 3*x^4 - 6*x^3*y + 3*x^3 - 2*x^2*y + 5*x^2 + 6*x*y - 9*x - 2*y + 2))*den x y = 32*x*(2*x - 1)*(3*x - 2)*(x^3 + 2*x^2 + x - 2) := by
  unfold num den; ring

theorem ruling_fibres (x : ℚ) (i : Fin 7) :
    ruling x (![(-8 : ℚ),(0 : ℚ),(4 : ℚ),(6 : ℚ),(8 : ℚ),(16 : ℚ),(1 : ℚ)] i) (![(1 : ℚ),(1 : ℚ),(1 : ℚ),(1 : ℚ),(1 : ℚ),(3 : ℚ),(0 : ℚ)] i) =
    ![-512*(x + 2)*(x^2 - 37*x - 48),
      1024*(x + 2),
      256*x*(x - 1)^2,
      16*(x - 1)*(24*x^2 - 18*x + 1),
      512*x*(x - 2)*(x - 1),
      1024*(3*x - 2)*(9*x^2 - 9*x + 1),
      3*x + 1] i := by
  fin_cases i <;> norm_num [ruling] <;> ring

theorem pencil_fibres (y : ℚ) (i : Fin 7) :
    Trigonal568.pencil (![(-2 : ℚ),(0 : ℚ),(1 : ℚ),(2 : ℚ),(2/3 : ℚ),(-1/3 : ℚ),(1/2 : ℚ)] i) y =
    ![-2*(5*y - 1)*(5*y + 3)*(24*y^2 - y + 1),
      -2*(y + 1)^3,
      -(y - 1)*(2*y - 3)*(2*y - 1),
      2*(y - 1)*(72*y^3 - 219*y^2 + 118*y - 19),
      -2*(y - 1)^2*(8*y^2 - 35*y + 39)/243,
      -(2*y + 1)*(200*y^3 + 2090*y^2 + 1799*y + 447)/243,
      -(17*y^2 - 43*y + 38)/32] i := by
  fin_cases i <;> norm_num [Trigonal568.pencil] <;> ring

theorem primitive_pair (p : ℕ) (hp : 1<p) (x : ℚ) :
    ¬ ((x.num : ZMod p)=0 ∧ (x.den : ZMod p)=0) := by
  rintro ⟨a,b⟩
  have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.num p).mp a
  have h₂ := (ZMod.natCast_eq_zero_iff x.den p).mp b
  have := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr h₁) h₂
  rw [x.reduced.gcd_eq_one] at this
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<1) hp) this

private theorem root2 (p : ℕ) (hp : 1<p) (a b c : ℤ)
    (h : ∀ n m : ZMod p, a*n^2*m^0 + b*n^1*m^1 + c*n^0*m^2=0 → n=0 ∧ m=0) (x : ℚ) :
    (a:ℚ)*x^2 + (b:ℚ)*x^1 + (c:ℚ)*x^0≠0 := by
  intro eq
  have hd : (x.den:ℚ)≠0 := by positivity
  conv at eq => lhs; rw [← x.num_div_den]
  field_simp at eq
  have e : a*x.num^2*(x.den:ℤ)^0 + b*x.num^1*(x.den:ℤ)^1 + c*x.num^0*(x.den:ℤ)^2=0 := by
    exact_mod_cast (show a*(x.num:ℚ)^2*(x.den:ℚ)^0 + b*(x.num:ℚ)^1*(x.den:ℚ)^1 + c*(x.num:ℚ)^0*(x.den:ℚ)^2=0 by push_cast at *; linear_combination eq)
  apply primitive_pair p hp x
  apply h
  simpa using congrArg (Int.castRingHom (ZMod p)) e

private theorem root3 (p : ℕ) (hp : 1<p) (a b c d : ℤ)
    (h : ∀ n m : ZMod p, a*n^3*m^0 + b*n^2*m^1 + c*n^1*m^2 + d*n^0*m^3=0 → n=0 ∧ m=0) (x : ℚ) :
    (a:ℚ)*x^3 + (b:ℚ)*x^2 + (c:ℚ)*x^1 + (d:ℚ)*x^0≠0 := by
  intro eq
  have hd : (x.den:ℚ)≠0 := by positivity
  conv at eq => lhs; rw [← x.num_div_den]
  field_simp at eq
  have e : a*x.num^3*(x.den:ℤ)^0 + b*x.num^2*(x.den:ℤ)^1 + c*x.num^1*(x.den:ℤ)^2 + d*x.num^0*(x.den:ℤ)^3=0 := by
    exact_mod_cast (show a*(x.num:ℚ)^3*(x.den:ℚ)^0 + b*(x.num:ℚ)^2*(x.den:ℚ)^1 + c*(x.num:ℚ)^1*(x.den:ℚ)^2 + d*(x.num:ℚ)^0*(x.den:ℚ)^3=0 by push_cast at *; linear_combination eq)
  apply primitive_pair p hp x
  apply h
  simpa using congrArg (Int.castRingHom (ZMod p)) e

theorem nonzero0 (x : ℚ) : x^3 + 2*x^2 + x - 2 ≠ 0 := by
  convert root3 3 (by decide) (1) (2) (1) (-2) (by decide +kernel) x using 1 <;> ring

theorem nonzero1 (x : ℚ) : x^2 - 37*x - 48 ≠ 0 := by
  convert root2 11 (by decide) (1) (-37) (-48) (by decide +kernel) x using 1 <;> ring

theorem nonzero2 (x : ℚ) : 24*x^2 - 18*x + 1 ≠ 0 := by
  convert root2 5 (by decide) (24) (-18) (1) (by decide +kernel) x using 1 <;> ring

theorem nonzero3 (x : ℚ) : 9*x^2 - 9*x + 1 ≠ 0 := by
  convert root2 2 (by decide) (9) (-9) (1) (by decide +kernel) x using 1 <;> ring

theorem nonzero4 (x : ℚ) : 24*x^2 - x + 1 ≠ 0 := by
  convert root2 7 (by decide) (24) (-1) (1) (by decide +kernel) x using 1 <;> ring

theorem nonzero5 (x : ℚ) : 72*x^3 - 219*x^2 + 118*x - 19 ≠ 0 := by
  convert root3 5 (by decide) (72) (-219) (118) (-19) (by decide +kernel) x using 1 <;> ring

theorem nonzero6 (x : ℚ) : 8*x^2 - 35*x + 39 ≠ 0 := by
  convert root2 5 (by decide) (8) (-35) (39) (by decide +kernel) x using 1 <;> ring

theorem nonzero7 (x : ℚ) : 200*x^3 + 2090*x^2 + 1799*x + 447 ≠ 0 := by
  convert root3 11 (by decide) (200) (2090) (1799) (447) (by decide +kernel) x using 1 <;> ring

theorem nonzero8 (x : ℚ) : 17*x^2 - 43*x + 38 ≠ 0 := by
  convert root2 11 (by decide) (17) (-43) (38) (by decide +kernel) x using 1 <;> ring

theorem nonzero9 (x : ℚ) : 64*x^2 - 125 ≠ 0 := by
  convert root2 3 (by decide) (64) (0) (-125) (by decide +kernel) x using 1 <;> ring

end TrigonalFibres
