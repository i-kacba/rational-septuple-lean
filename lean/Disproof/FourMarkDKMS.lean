import Mathlib

namespace FourMarkDKMS

def plane {R : Type*} [CommRing R] (v u : R) :=
  v^4*u^2 - 2*v^4*u + v^4 - 14*v^3*u^3 + 12*v^3*u^2 - 2*v^3 +
  v^2*u^4 + 12*v^2*u^3 - 17*v^2*u^2 + 4*v^2*u + v^2 -
  2*v*u^4 + 4*v*u^2 - 2*v*u + u^4 - 2*u^3 + u^2

def A (a : ℚ) := a^2*(a^2-4*a+1)
def B (a : ℚ) := -a^4+2*a^3-a^2+2*a-1
def cut (a v : ℚ) := A a*v^2+B a*v+(a-1)^2
def octic (a : ℚ) := a^8-4*a^7+2*a^6+16*a^5-29*a^4+16*a^3+2*a^2-4*a+1

def quartic {R : Type*} [CommRing R] (x : R) := x^4+4*x^3-2*x^2+4*x+1
def quintic {R : Type*} [CommRing R] (x : R) := (4*x+1)*quartic x

theorem signed_factor (a v : ℚ) : plane v (a^2*v) = v^2*cut a v*cut (-a) v := by
  unfold plane cut A B; ring

theorem to_octic {a v : ℚ} (h : cut a v=0) :
    (2*A a*v+B a)^2=octic a := by
  unfold cut at h
  unfold octic A B at *
  linear_combination 4*(a^2*(a^2-4*a+1))*h

theorem to_genus_two {a w : ℚ} (ha : a≠1) (hw : w^2=octic a) :
    (w*(a+1)/(a-1)^5)^2=quintic (a/(a-1)^2) := by
  unfold quintic quartic octic at *
  field_simp [sub_ne_zero.mpr ha]
  linear_combination (a+1)^2 * hw

theorem reduction_points : ∀ x y : ZMod 7, y^2=quintic x ↔
    (x=0 ∧ (y=1 ∨ y=6)) ∨ ((x=2 ∨ x=4 ∨ x=5) ∧ y=0) := by decide +kernel

theorem rational_points : ∀ P : Fin 5,
    let a : Fin 5 → ℚ := ![0,0,2,2,-1/4]
    let b : Fin 5 → ℚ := ![1,-1,21,-21,0]
    (b P)^2=quintic (a P) := by decide +kernel

theorem no_other_rational_branch (x : ℚ) : quartic x≠0 := by
  intro h
  -- The primitive binary quartic has no projective zero modulo three.
  have hd : (x.den:ℚ)≠0 := by positivity
  unfold quartic at h
  conv at h => lhs; rw [← x.num_div_den]
  field_simp at h
  have E : x.num^4+4*x.num^3*(x.den:ℤ)-2*x.num^2*(x.den:ℤ)^2+
      4*x.num*(x.den:ℤ)^3+(x.den:ℤ)^4=0 := by
    exact_mod_cast (show (x.num:ℚ)^4+4*(x.num:ℚ)^3*x.den-2*(x.num:ℚ)^2*(x.den:ℚ)^2+
      4*(x.num:ℚ)*(x.den:ℚ)^3+(x.den:ℚ)^4=0 by linear_combination h)
  have e := congrArg (Int.castRingHom (ZMod 3)) E
  have t : ∀ a b : ZMod 3, a^4+4*a^3*b-2*a^2*b^2+4*a*b^3+b^4=0 →
      a=0 ∧ b=0 := by decide
  have H := t x.num x.den (by simpa using e)
  have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd x.num 3).mp H.1
  have hb := (ZMod.natCast_eq_zero_iff x.den 3).mp H.2
  have hn' : 3 ∣ x.num.natAbs := Int.natAbs_dvd_natAbs.mpr hn
  have := Nat.dvd_gcd hn' hb
  rw [x.reduced.gcd_eq_one] at this
  omega

def Classified := ∀ x y : ℚ, y^2=quintic x → x=0 ∨ x=2 ∨ x= -1/4

private theorem signed_guard (H : Classified) {a v : ℚ} (hv : 0<v) (hv1 : v≠1)
    (hu1 : a^2*v≠1) (hne : a^2*v≠v) (ha0 : a≠0) (h : cut a v=0) : False := by
  have ha : a≠1 := by intro e; subst a; simp at hne
  have he := to_genus_two ha (to_octic h)
  rcases H _ _ he with hx|hx|hx
  · exact ha0 ((div_eq_zero_iff.mp hx).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr ha)))
  · field_simp [sub_ne_zero.mpr ha] at hx
    have e : (a-2)*(2*a-1)=0 := by linear_combination -hx
    rcases mul_eq_zero.mp e with e|e
    · have a2 : a=2 := by linarith
      subst a
      have f : (3*v+1)*(4*v-1)=0 := by unfold cut A B at h; linear_combination -h
      rcases mul_eq_zero.mp f with f|f
      · linarith
      · apply hu1; linarith
    · have a2 : a=1/2 := by linarith
      subst a
      have f : (v-1)*(3*v+4)=0 := by unfold cut A B at h; linear_combination -16*h
      rcases mul_eq_zero.mp f with f|f
      · exact hv1 (sub_eq_zero.mp f)
      · linarith
  · field_simp [sub_ne_zero.mpr ha] at hx
    have e : (a+1)^2=0 := by linear_combination hx
    have a1 : a= -1 := by nlinarith
    subst a; simp at hne

theorem no_ordinary (H : Classified) (a v : ℚ) (hv : 0<v) (hv1 : v≠1) (ha : a≠0)
    (hu1 : a^2*v≠1) (hne : a^2*v≠v) (h : plane v (a^2*v)=0) : False := by
  rw [signed_factor] at h
  rcases mul_eq_zero.mp h with h|h
  · exact signed_guard H hv hv1 hu1 hne ha
      ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (ne_of_gt hv)))
  · apply signed_guard H hv hv1 (a:= -a) _ _ (neg_ne_zero.mpr ha) h
    · simpa using hu1
    · simpa using hne

end FourMarkDKMS
