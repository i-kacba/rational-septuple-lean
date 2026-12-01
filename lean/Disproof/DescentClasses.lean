import Disproof.Elliptic66Local
import Disproof.Elliptic66Support

/-! A finite squareclass list and a primitive congruence test for an isogeny model. -/
namespace DescentClasses

def divisors (B : ℤ) := ((List.range (B.natAbs+1)).filter (fun d => decide
  (0 < d ∧ d ∣ B.natAbs ∧ ¬4 ∣ d ∧ ¬9 ∣ d))).flatMap fun d => [(d:ℤ),-(d:ℤ)]

theorem supported {A B : ℤ} {x y : ℚ} (hB : B≠0) (hx : x≠0) (h : y^2=x*(x^2+A*x+B)) :
    ∃ d∈divisors B, ∃ t : ℚ, x=(d:ℚ)*t^2 := by
  obtain ⟨d,m,n,hd,hm,hn,ha,hb,hs,hdiv,hz⟩ := Elliptic66Support.support hx h
  have Bpos : 0 < B.natAbs := Nat.pos_of_ne_zero (fun e => hB (Int.natAbs_eq_zero.mp e))
  have dm : d≤B.natAbs := Nat.le_of_dvd Bpos hdiv
  have h4 := Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
  have h9 := Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide)
  change ¬4 ∣ d at h4
  change ¬9 ∣ d at h9
  have M : (d:ℤ) ∈ divisors B ∧ -(d:ℤ) ∈ divisors B := by
    constructor <;> apply List.mem_flatMap.mpr <;> refine ⟨d,by simp [dm,hd,hdiv,h4,h9],by simp⟩
  have a : (x.num.natAbs:ℤ)=(m:ℤ)^2*d := by exact_mod_cast ha
  rw [Int.natCast_natAbs] at a
  rcases le_total 0 x.num with hp|hp
  · rw [abs_of_nonneg hp] at a
    refine ⟨d,M.1,(m:ℚ)/n,?_⟩
    rw [← x.num_div_den,a,hb]; push_cast; ring
  · rw [abs_of_nonpos hp] at a
    have e : x.num= -((m:ℤ)^2*d) := by linarith
    refine ⟨-(d:ℤ),M.2,(m:ℚ)/n,?_⟩
    rw [← x.num_div_den,e,hb]; push_cast; ring

/-- A modulus annihilating both primitive coordinates would also annihilate 1. -/
theorem obstruction (N : ℕ) [NeZero N] (j : ZMod N) (jn : j≠0) (A B d C : ℤ)
    (dj : d≠0) (bc : B=d*C)
    (ob : ∀ m n w : ZMod N, w^2=d*m^4+A*m^2*n^2+C*n^4 → j*m=0 ∧ j*n=0)
    {x y t : ℚ} (hx : x≠0) (hy : y^2=x*(x^2+A*x+B)) : x≠d*t^2 := by
  intro eq
  have tn : t≠0 := by intro z; simp_all
  obtain ⟨w,hw⟩ := Elliptic66Local.torsor dj tn bc eq hy
  obtain ⟨u,v,b⟩ := t.isCoprime_num_den.map (Int.castRingHom (ZMod N))
  simp only [Int.coe_castRingHom,Int.cast_natCast] at b
  obtain ⟨s,r⟩ := ob (t.num:ZMod N) (t.den:ZMod N) w
    (by simpa using congrArg (fun z : ℤ => (z:ZMod N)) hw)
  apply jn; linear_combination -j*b+u*s+v*r

theorem inverse_square {B d c x t : ℚ} (hx : x≠0) (h : x=d*t^2) (e : B=d*c^2) :
    IsSquare (B/x) := by
  have dn : d≠0 := by intro z; simp_all
  have tn : t≠0 := by intro z; simp_all
  refine ⟨c/t,?_⟩; rw [e,h]; field_simp

end DescentClasses
