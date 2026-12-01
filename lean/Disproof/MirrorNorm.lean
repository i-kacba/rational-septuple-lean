import Disproof.MirrorPacking

namespace MirrorNorm
open Polynomial MirrorPacking

def horner {R : Type*} [CommRing R] (cs : List ℤ) (x : R) : R :=
  cs.foldr (fun (a : ℤ) (z : R) => (a:R)+x*z) 1

private theorem list_monic (cs : List ℤ) : (horner cs (X : ℤ[X])).Monic := by
  induction cs with
  | nil => exact (monic_one : (1 : ℤ[X]).Monic)
  | cons a cs ih =>
    change ((a : ℤ[X]) + X*horner cs X).Monic
    apply (monic_X.mul ih).add_of_right
    calc
      degree (a : ℤ[X]) ≤ 0 := degree_intCast_le a
      _ < degree (X*horner cs (X : ℤ[X])) := by
        rw [degree_mul,degree_X,degree_eq_natDegree ih.ne_zero]
        exact_mod_cast (by omega : 0 < 1+(horner cs (X : ℤ[X])).natDegree)

private theorem eval_horner (cs : List ℤ) (u : ℚ) :
    aeval u (horner cs (X : ℤ[X])) = horner cs u := by
  induction cs with
  | nil => simp [horner]
  | cons a cs ih =>
    change aeval u ((a:ℤ[X])+X*horner cs X)=(a:ℚ)+u*horner cs u
    simp [ih]

/-- A rational spoke strictly between 0 and 2, different from 1, cannot be
a root of any monic integer polynomial encoded by its lower coefficients. -/
theorem integer_guard (cs : List ℤ) (u : ℚ) (hu : 0<u) (h2 : u<2) (h1 : u≠1) :
    horner cs u ≠ 0 := by
  intro h
  have hi : IsIntegral ℤ u := ⟨_,list_monic cs,(eval_horner cs u).trans h⟩
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (k : ℚ) = u at hk
  rw [← hk] at hu h2 h1
  have h0 : (0 : ℤ)<k := by exact_mod_cast hu
  have h3 : k<(2 : ℤ) := by exact_mod_cast h2
  have hk1 : k=1 := by omega
  simp [hk1] at h1

theorem spoke_bound {L u e : ℚ} (hl : 0<L) (h1 : L<1) (hu : 0<u) (he : 0≤e)
    (relation : (1-L)*e=2-u-L/u) : u<2 := by
  have := mul_nonneg (sub_nonneg.mpr h1.le) he
  have := div_pos hl hu
  linarith

/-- A positive-definite quadratic norm and a Bezout eliminant handle the whole
singular plane, including points that fail to lift to the normalization. -/
theorem norm_guard (cs : List ℤ) (u a b s t c : ℚ) (hu : 0<u) (h2 : u<2)
    (h1 : u≠1) (hc : c≠0) (bez : s*a+t*b=c*horner cs u) : a^2+2*b^2≠0 := by
  intro h
  have hb : b=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
  have ha : a=0 := by rw [hb] at h; nlinarith [sq_nonneg a]
  rw [ha,hb,mul_zero,mul_zero,zero_add] at bez
  exact (mul_ne_zero hc (integer_guard cs u hu h2 h1)) bez.symm

end MirrorNorm
