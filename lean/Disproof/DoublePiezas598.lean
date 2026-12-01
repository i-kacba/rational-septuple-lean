import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! The H27 598 (8,8) plane factor and its canonical genus-five cover.
The arithmetic finiteness input is isolated in `BoundaryOnly`, never postulated. -/

namespace DoublePiezas598

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def plane {K : Type*} [CommRing K] (t w : K) : K :=
  -2 * t^8 + w * (2 * t^8 - 4 * t^7 + w * (-4 * t^8 - 6 * t^7 + 6 * t^6 + w * (4 * t^8 + 10 * t^7 - 16 * t^6 + 6 * t^5 + w * (-2 * t^8 - 9 * t^7 + 7 * t^6 + 21 * t^5 - 11 * t^4 + w * (2 * t^8 + t^7 + 3 * t^6 - 27 * t^5 + 21 * t^4 + 6 * t^3 + w * (-t^7 + t^6 + 3 * t^5 + 7 * t^4 - 16 * t^3 + 6 * t^2 + w * (t^7 - t^6 + t^5 - 9 * t^4 + 10 * t^3 - 6 * t^2 - 4 * t + w * (2 * t^5 - 2 * t^4 + 4 * t^3 - 4 * t^2 + 2 * t - 2))))))))

def quotient (s p : ℚ) : ℚ :=
  p * (p * (p * (-7 * p - 22 * s^2 + 25 * s - 13) - 10 * s^4 + 42 * s^3 - 69 * s^2 + 50 * s - 5) + 12 * s^6 - 20 * s^5 + 34 * s^4 - 29 * s^3 + 9 * s^2 - 7 * s + 1) - 2 * s^8 + 2 * s^7 - 4 * s^6 + 4 * s^5 - 2 * s^4 + 2 * s^3

def adjX (s p : ℚ) : ℚ :=
  p * (3 * p + 4 * s^2 - 2 * s + 2) - 2 * s^4 - 2 * s^3 - s^2 + 2 * s - 1

def adjY (s p : ℚ) : ℚ :=
  p * (3 * p + 5 * s^2 - 3 * s - 4) - s^4 + 2 * s^3 + s^2 - s + 1

def adjZ (s p : ℚ) : ℚ :=
  p * (-p - s^2 - 7 * s + 6) + s^3 - s^2 + s - 1

def antiU (s p : ℚ) : ℚ :=
  p * (p * (4 * s - 12) + 3 * s^3 + 11 * s^2 - 8 * s + 4) - s^5 - 2 * s^4 + 2 * s^3 - s^2

def antiV (s p : ℚ) : ℚ :=
  p * (p * (3 * s + 16) + 7 * s^3 - s^2 - 20 * s) - 2 * s^5 - s^4 + 5 * s^3 + s^2 + s

def q1 {K : Type*} [CommRing K] (X Y Z : K) : K :=
  4 * Y * Z + 4 * Z^2 + (X + Y)^2

def q2 {K : Type*} [CommRing K] (X Y Z : K) : K :=
  X * Z - 2 * Y^2 - 3 * Y * Z - 2 * Z^2

def q3 {K : Type*} [CommRing K] (X Y Z : K) : K :=
  4 * X * Z + 12 * Y * Z + 9 * Z^2 + 4 * (X + Y)^2

def quartic (X Y Z : ℚ) : ℚ :=
  X * (X * (X * (X + 4 * Y + Z) + 6 * Y^2 + 9 * Y * Z + 6 * Z^2) + 4 * Y^3 + 16 * Y^2 * Z + 18 * Y * Z^2 + 5 * Z^3) + 4 * Y^3 * Z + 14 * Y^2 * Z^2 + 18 * Y * Z^3 + 8 * Z^4

def Model {K : Type*} [CommRing K] (X Y Z U V : K) : Prop :=
  U^2 = q1 X Y Z ∧ U*V = q2 X Y Z ∧ V^2 = q3 X Y Z

/-- The four projective projections of the eight boundary points. The equations also
contain the origin of the affine cone, so the final exclusion covers base points. -/
def Boundary (X Y Z : ℚ) : Prop :=
  (X=0 ∧ Z=0) ∨ (X+2*Y=0 ∧ Z=0) ∨ (X=0 ∧ Y+Z=0) ∨ (X-Z=0 ∧ Y+Z=0)

def BoundaryOnly : Prop := ∀ X Y Z U V : ℚ, Model X Y Z U V → Boundary X Y Z

theorem reciprocal_swap {t w : ℚ} (ht : t ≠ 0) (hw : w ≠ 0) :
    quotient (1/t+1/w) (1/t*(1/w)) * t^8 * w^8 = plane t w := by
  unfold quotient plane
  field_simp
  ring

theorem quartic_determinant (X Y Z : ℚ) :
    q1 X Y Z * q3 X Y Z - (q2 X Y Z)^2 = 4 * quartic X Y Z := by
  unfold q1 q2 q3 quartic
  ring

theorem anti_u_square {s p : ℚ} (h : quotient s p = 0) :
    (antiU s p)^2 = (s^2-4*p) * q1 (adjX s p) (adjY s p) (adjZ s p) := by
  simp only [antiU, adjX, adjY, adjZ, q1, quotient] at *
  linear_combination (-16 * p + 4 * s^2) * h

theorem anti_uv {s p : ℚ} (h : quotient s p = 0) :
    antiU s p * antiV s p = (s^2-4*p) * q2 (adjX s p) (adjY s p) (adjZ s p) := by
  simp only [antiU, antiV, adjX, adjY, adjZ, q2, quotient] at *
  linear_combination (8 * p - 2 * s^2) * h

theorem anti_v_square {s p : ℚ} (h : quotient s p = 0) :
    (antiV s p)^2 = (s^2-4*p) * q3 (adjX s p) (adjY s p) (adjZ s p) := by
  simp only [antiV, adjX, adjY, adjZ, q3, quotient] at *
  linear_combination (-60 * p + 16 * s^2 + 4 * s + 4) * h

theorem to_model {r w : ℚ} (h : quotient (r+w) (r*w) = 0) (hne : r ≠ w) :
    Model (adjX (r+w) (r*w)) (adjY (r+w) (r*w)) (adjZ (r+w) (r*w))
      (antiU (r+w) (r*w)/(r-w)) (antiV (r+w) (r*w)/(r-w)) := by
  have d : r-w ≠ 0 := sub_ne_zero.mpr hne
  have e : (r+w)^2-4*(r*w) = (r-w)^2 := by ring
  have a := anti_u_square h
  have b := anti_uv h
  have c := anti_v_square h
  rw [e] at a b c
  exact ⟨by field_simp; linear_combination a, by field_simp; linear_combination b,
    by field_simp; linear_combination c⟩

theorem cubic_nonzero (s : ℚ) : s^3-11*s^2+12*s-4 ≠ 0 := by
  intro hs
  have hd : (s.den : ℚ) ≠ 0 := by positivity
  have e := hs
  conv at e => lhs; rw [← s.num_div_den]
  field_simp at e
  have z : s.num^3-11*s.num^2*(s.den:ℤ)+12*s.num*(s.den:ℤ)^2-4*(s.den:ℤ)^3 = 0 := by
    exact_mod_cast (show (s.num:ℚ)^3-11*(s.num:ℚ)^2*s.den+12*s.num*(s.den:ℚ)^2-4*(s.den:ℚ)^3=0 by linear_combination e)
  have hz := congrArg (Int.castRingHom (ZMod 3)) z
  have test : ∀ a b : ZMod 3, a^3-11*a^2*b+12*a*b^2-4*b^3=0 → a=0 ∧ b=0 := by decide
  have h := test s.num s.den (by simpa using hz)
  have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd s.num 3).mp h.1
  have hb := (ZMod.natCast_eq_zero_iff s.den 3).mp h.2
  have hn' : 3 ∣ s.num.natAbs := by exact Int.natAbs_dvd_natAbs.mpr hn
  have := Nat.dvd_gcd hn' hb
  rw [s.reduced.gcd_eq_one] at this
  omega

theorem boundary_1_guard {s p r : ℚ} (ha : adjX s p = 0) (hb : adjZ s p = 0)
    (hq : quotient s p = 0) (hp : p = r*(s-r)) :
    r=0 ∨ r=1 ∨ r=(-1) ∨ r=2 := by
  simp only [adjX, adjZ] at ha hb
  have elim : 6 * (s - 1) * (s + 2)^3 * (3 * s - 1) * (s^3 - 11 * s^2 + 12 * s - 4) = 0 := by
    linear_combination (s^2 - 23 * s + 20)^2 * ha - (p * (3 * s^2 - 69 * s + 60) + 10 * s^4 - 97 * s^3 + 140 * s^2 - 101 * s + 52) * (3 * hb - (-1) * ha)
  have hc := cubic_nonzero s
  simp only [mul_eq_zero, or_assoc] at elim
  rcases elim with h | h | h | h | h
  all_goals try exact False.elim (hc h)
  all_goals try replace h := eq_zero_of_pow_eq_zero h
  all_goals try norm_num at h
  all_goals first
    | have hs : s = (1:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : p + 2 = 0 := by
        linear_combination (-1/2) * ha + (-3/2) * hb + (0) * hq
      have hp' : p = -2 := by nlinarith [hg]
      have hr : (r-(-1)) * (r-(2)) = 0 := by nlinarith
      rcases mul_eq_zero.mp hr with hr | hr
      · right; right; left; linarith only [hr]
      · right; right; right; linarith only [hr]
    | have hs : s = (1/3:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : (9 * p - 2)/9 = 0 := by
        linear_combination (9/112) * ha + (27/112) * hb + (0) * hq
      have hp' : p = 2/9 := by nlinarith [hg]
      exfalso
      nlinarith [sq_nonneg (6*r-1)]
    | have hs : s = (-2:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : p - 1 = 0 := by
        linear_combination (1/70) * ha + (3/70) * hb + (0) * hq
      have hp' : p = 1 := by nlinarith [hg]
      have hr : (r-(-1))^2 = 0 := by nlinarith
      replace hr := eq_zero_of_pow_eq_zero hr
      right; right; left; linarith only [hr]

theorem boundary_2_guard {s p r : ℚ} (ha : adjX s p + 2*adjY s p = 0) (hb : adjZ s p = 0)
    (hq : quotient s p = 0) (hp : p = r*(s-r)) :
    r=0 ∨ r=1 ∨ r=(-1) ∨ r=2 := by
  simp only [adjX, adjY, adjZ] at ha hb
  have elim : 36 * (s - 1) * (s + 2)^2 * (3 * s - 1)^2 * (s^3 - 11 * s^2 + 12 * s - 4) = 0 := by
    linear_combination (5 * s^2 - 71 * s + 48)^2 * ha - (p * (45 * s^2 - 639 * s + 432) + 106 * s^4 - 1133 * s^3 + 1282 * s^2 - 39 * s - 216) * (9 * hb - (-1) * ha)
  have hc := cubic_nonzero s
  simp only [mul_eq_zero, or_assoc] at elim
  rcases elim with h | h | h | h | h
  all_goals try exact False.elim (hc h)
  all_goals try replace h := eq_zero_of_pow_eq_zero h
  all_goals try norm_num at h
  all_goals first
    | have hs : s = (1:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : p = 0 := by
        linear_combination (-1/18) * ha + (-1/2) * hb + (0) * hq
      have hp' : p = 0 := by nlinarith [hg]
      have hr : (r-(0)) * (r-(1)) = 0 := by nlinarith
      rcases mul_eq_zero.mp hr with hr | hr
      · left; linarith only [hr]
      · right; left; linarith only [hr]
    | have hs : s = (-2:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : p - 1 = 0 := by
        linear_combination (1/210) * ha + (3/70) * hb + (0) * hq
      have hp' : p = 1 := by nlinarith [hg]
      have hr : (r-(-1))^2 = 0 := by nlinarith
      replace hr := eq_zero_of_pow_eq_zero hr
      right; right; left; linarith only [hr]
    | have hs : s = (1/3:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : (9 * p - 2)/9 = 0 := by
        linear_combination (9/224) * ha + (81/224) * hb + (0) * hq
      have hp' : p = 2/9 := by nlinarith [hg]
      exfalso
      nlinarith [sq_nonneg (6*r-1)]

theorem boundary_3_guard {s p r : ℚ} (ha : adjX s p = 0) (hb : adjY s p + adjZ s p = 0)
    (hq : quotient s p = 0) (hp : p = r*(s-r)) :
    r=0 ∨ r=1 ∨ r=(-1) ∨ r=2 := by
  simp only [adjX, adjY, adjZ] at ha hb
  have elim : -3 * s * (s + 2)^2 * (3 * s - 1) * (5 * s - 4) * (s^3 - 11 * s^2 + 12 * s - 4) = 0 := by
    linear_combination (4 * s^2 - 26 * s + 2)^2 * ha - (p * (12 * s^2 - 78 * s + 6) + 13 * s^4 - 151 * s^3 + 62 * s^2 - 44 * s - 2) * (3 * hb - (2) * ha)
  have hc := cubic_nonzero s
  simp only [mul_eq_zero, or_assoc] at elim
  rcases elim with h | h | h | h | h | h
  all_goals try exact False.elim (hc h)
  all_goals try replace h := eq_zero_of_pow_eq_zero h
  all_goals try norm_num at h
  all_goals first
    | have hs : s = (0:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : p + 1 = 0 := by
        linear_combination (-1) * ha + (3/2) * hb + (0) * hq
      have hp' : p = -1 := by nlinarith [hg]
      have hr : (r-(-1)) * (r-(1)) = 0 := by nlinarith
      rcases mul_eq_zero.mp hr with hr | hr
      · right; right; left; linarith only [hr]
      · right; left; linarith only [hr]
    | have hs : s = (1/3:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : (9 * p - 2)/9 = 0 := by
        linear_combination (9/28) * ha + (-27/56) * hb + (0) * hq
      have hp' : p = 2/9 := by nlinarith [hg]
      exfalso
      nlinarith [sq_nonneg (6*r-1)]
    | have hs : s = (4/5:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : (1:ℚ) = 0 := by
        linear_combination (-625 * (109375 * p^3 + 158750 * p^2 - 59025 * p + 23552)/8912512) * ha + (1875 * (109375 * p^3 + 158750 * p^2 - 59025 * p + 23552)/17825024) * hb + (-390625/43904) * hq
      norm_num at hg
    | have hs : s = (-2:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : p - 1 = 0 := by
        linear_combination (-1/35) * ha + (3/70) * hb + (0) * hq
      have hp' : p = 1 := by nlinarith [hg]
      have hr : (r-(-1))^2 = 0 := by nlinarith
      replace hr := eq_zero_of_pow_eq_zero hr
      right; right; left; linarith only [hr]

theorem boundary_4_guard {s p r : ℚ} (ha : adjX s p - adjZ s p = 0) (hb : adjY s p + adjZ s p = 0)
    (hq : quotient s p = 0) (hp : p = r*(s-r)) :
    r=0 ∨ r=1 ∨ r=(-1) ∨ r=2 := by
  simp only [adjX, adjY, adjZ] at ha hb
  have elim : -8 * s * (s + 2)^2 * (3 * s - 1)^2 * (s^3 - 11 * s^2 + 12 * s - 4) = 0 := by
    linear_combination (6 * s^2 - 50 * s + 16)^2 * ha - (p * (24 * s^2 - 200 * s + 64) + 30 * s^4 - 292 * s^3 - 194 * s^2 + 288 * s - 64) * (4 * hb - (2) * ha)
  have hc := cubic_nonzero s
  simp only [mul_eq_zero, or_assoc] at elim
  rcases elim with h | h | h | h | h
  all_goals try exact False.elim (hc h)
  all_goals try replace h := eq_zero_of_pow_eq_zero h
  all_goals try norm_num at h
  all_goals first
    | have hs : s = (0:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : p = 0 := by
        linear_combination (-1/8) * ha + (1/4) * hb + (0) * hq
      have hp' : p = 0 := by nlinarith [hg]
      have hr : (r-(0))^2 = 0 := by nlinarith
      replace hr := eq_zero_of_pow_eq_zero hr
      left; linarith only [hr]
    | have hs : s = (-2:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : p - 1 = 0 := by
        linear_combination (-1/70) * ha + (1/35) * hb + (0) * hq
      have hp' : p = 1 := by nlinarith [hg]
      have hr : (r-(-1))^2 = 0 := by nlinarith
      replace hr := eq_zero_of_pow_eq_zero hr
      right; right; left; linarith only [hr]
    | have hs : s = (1/3:ℚ) := by linarith
      subst s
      unfold quotient at hq
      have hg : (9 * p - 2)^2/81 = 0 := by
        linear_combination (0) * ha + (1/2) * hb + (0) * hq
      have hp' : p = 2/9 := by nlinarith [hg]
      exfalso
      nlinarith [sq_nonneg (6*r-1)]

theorem boundary_excludes_ordinary {r w : ℚ} (hq : quotient (r+w) (r*w)=0)
    (hb : Boundary (adjX (r+w) (r*w)) (adjY (r+w) (r*w)) (adjZ (r+w) (r*w))) :
    r=0 ∨ r=1 ∨ r=(-1) ∨ r=2 := by
  have hp : r*w = r*((r+w)-r) := by ring
  rcases hb with h | h | h | h
  · exact boundary_1_guard h.1 h.2 hq hp
  · exact boundary_2_guard h.1 h.2 hq hp
  · exact boundary_3_guard h.1 h.2 hq hp
  · exact boundary_4_guard h.1 h.2 hq hp

theorem no_ordinary_598_of_boundary_only (hb : BoundaryOnly) {t w : ℚ}
    (ht : t≠0) (hw : w≠0) (hn : t ≠ w) (h : plane t w=0) :
    t=1 ∨ t=(-1) ∨ t=1/2 := by
  have e := reciprocal_swap ht hw
  rw [h] at e
  have hq := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (pow_ne_zero 8 hw))).resolve_right (pow_ne_zero 8 ht)
  have hn' : 1/t ≠ 1/w := by simpa only [one_div, ne_eq, inv_inj] using hn
  have he := boundary_excludes_ordinary hq (hb _ _ _ _ _ (to_model hq hn'))
  rcases he with he | he | he | he <;> field_simp at he <;> first | left; linarith | right; left; linarith | right; right; linarith


theorem plane_swap (t w : ℚ) : plane t w = plane w t := by unfold plane; ring

theorem plane_diagonal (t : ℚ) : plane t t = t^8 * (t-1)^2 * (t+1)^4 := by
  unfold plane; ring

/-- All finite rational points of the original singular bidegree-(8,8) equation,
assuming the rational-point classification of its three-quadrics model. -/
theorem affine_locus (hb : BoundaryOnly) (t w : ℚ) :
    plane t w=0 ↔ (t,w) ∈ ([(0,0),(1,1),(-1,-1),(1,-1),(-1,1),(1/2,-1),(-1,1/2)] : List (ℚ × ℚ)) := by
  constructor
  · intro h
    have h' := (plane_swap t w).symm.trans h
    by_cases he : t=w
    · subst w; rw [plane_diagonal] at h
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · have ht := eq_zero_of_pow_eq_zero h; subst t; decide
        · have ht := eq_zero_of_pow_eq_zero h; have : t=1 := by linarith
          subst t; decide
      · have ht := eq_zero_of_pow_eq_zero h; have : t=(-1) := by linarith
        subst t; decide
    · have nz {a b : ℚ} (e : plane a b=0) (ne : a≠b) : a≠0 := by
        rintro rfl
        have h0 : plane 0 b = -2*b^8 := by unfold plane; ring
        have hb0 : b^8=0 := by linarith
        exact ne (eq_zero_of_pow_eq_zero hb0).symm
      have ht := nz h he
      have hw := nz h' (Ne.symm he)
      have hx := no_ordinary_598_of_boundary_only hb ht hw he h
      have hy := no_ordinary_598_of_boundary_only hb hw ht (Ne.symm he) h'
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> norm_num [plane] at *
  · intro he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h|h|h|h|h|h|h <;> cases h <;> norm_num [plane]

theorem infinity_coefficient (w : ℚ) :
    (plane Polynomial.X (Polynomial.C w)).coeff 8 = 2*(w-1)*(w^2+1)^2 := by
  have h : plane Polynomial.X (Polynomial.C w) =
      Polynomial.C (-2 * w^8) * Polynomial.X^0
      + Polynomial.C (2 * w^7 * (w - 2)) * Polynomial.X^1
      + Polynomial.C (-2 * w^6 * (2 * w^2 + 3 * w - 3)) * Polynomial.X^2
      + Polynomial.C (2 * w^5 * (2 * w^3 + 5 * w^2 - 8 * w + 3)) * Polynomial.X^3
      + Polynomial.C (-w^4 * (2 * w - 1) * (w^3 + 5 * w^2 - w - 11)) * Polynomial.X^4
      + Polynomial.C (w^3 * (2 * w^5 + w^4 + 3 * w^3 - 27 * w^2 + 21 * w + 6)) * Polynomial.X^5
      + Polynomial.C (-w^2 * (w - 1) * (w^4 - 3 * w^2 - 10 * w + 6)) * Polynomial.X^6
      + Polynomial.C (w * (w - 2) * (w^5 + w^4 + 3 * w^3 - 3 * w^2 + 4 * w + 2)) * Polynomial.X^7
      + Polynomial.C (2 * (w - 1) * (w^2 + 1)^2) * Polynomial.X^8 := by
    unfold plane
    simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat,map_one]
    ring
  rw [h]
  simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  norm_num

/-- The coefficient of t⁸, controlling the fibre at infinity for finite w. -/
theorem infinity_fibre (w : ℚ) : 2*(w-1)*(w^2+1)^2=0 ↔ w=1 := by
  have h : w^2+1 ≠ 0 := by positivity
  constructor
  · intro e
    have h' := (mul_eq_zero.mp e).resolve_right (pow_ne_zero 2 h)
    rcases mul_eq_zero.mp h' with h2|hw; norm_num at h2; linarith
  · rintro rfl; norm_num

/-- Matrix of the ternary quadric q1 + 2a q2 + a² q3. -/
def pencil (a : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1+4*a^2, 1+4*a^2, a+2*a^2;
     1+4*a^2, 1-4*a+4*a^2, 2-3*a+6*a^2;
     a+2*a^2, 2-3*a+6*a^2, 4-4*a+9*a^2]

def prymSextic (a : ℚ) := 16*a^6+16*a^4+8*a^2+1

theorem pencil_form (a x y z : ℚ) :
    let v : Fin 3 → ℚ := ![x,y,z]
    dotProduct v ((pencil a).mulVec v) = q1 x y z + 2*a*q2 x y z + a^2*q3 x y z := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pencil, q1, q2, q3]
  ring

theorem prym_determinant (a : ℚ) : -(pencil a).det = 4 * prymSextic a := by
  simp [pencil, Matrix.det_fin_three, prymSextic]
  ring

theorem forward_elliptic {a v : ℚ} (h : v^2 = prymSextic a) :
    (16*v)^2 = (16*a^2)^3 + 16*(16*a^2)^2 + 128*(16*a^2) + 256 := by
  unfold prymSextic at h
  linear_combination 256*h

theorem reciprocal_elliptic {a v : ℚ} (ha : a ≠ 0) (h : v^2 = prymSextic a) :
    (v/a^3)^2 = (1/a^2)^3 + 8*(1/a^2)^2 + 16*(1/a^2) + 16 := by
  unfold prymSextic at h
  field_simp
  linear_combination h

/-- The reduced partial derivatives of the quartic have no common projective zero,
including over the algebraic closure of the residue field. -/
theorem smooth_partials_three {K : Type*} [Field K] {x y z : K}
    (hx : x^3+y^3+y^2*z-z^3=0) (hy : x^3-x*y*z+y*z^2=0)
    (hz : x^3+x*y^2+y^3+y^2*z-z^3=0) : x=0 ∧ y=0 ∧ z=0 := by
  have h : x*y^2=0 := by linear_combination hz-hx
  rcases mul_eq_zero.mp h with h | h
  · subst x
    simp at hy
    rcases hy with h | h
    · subst y; simp at hx; exact ⟨rfl,rfl,hx⟩
    · subst z; simp at hx; exact ⟨rfl,hx,rfl⟩
  · have h := eq_zero_of_pow_eq_zero h
    subst y; simp at hy; subst x; simp at hx; exact ⟨rfl,rfl,hx⟩

/-- Affine cones on the eight integral projective representatives. -/
def boundaryEight {K : Type*} [CommRing K] (k : K) : List (K × K × K × K × K) :=
  [(0,k,0,k,-2*k),(0,k,0,-k,2*k),(2*k,-k,0,k,-2*k),(2*k,-k,0,-k,2*k),
   (0,-k,k,-k,k),(0,-k,k,k,-k),(k,-k,k,0,k),(k,-k,k,0,-k)]

theorem eight_are_points (k x y z u v : ℚ) (h : (x,y,z,u,v) ∈ boundaryEight k) :
    Model x y z u v ∧ Boundary x y z := by
  simp only [boundaryEight,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h <;> cases h <;> constructor
  all_goals first
    | exact ⟨by unfold q1; ring, by unfold q2; ring, by unfold q3; ring⟩
    | simp [Boundary]

theorem residue_three_complete : ∀ x y z u v : ZMod 3, Model x y z u v →
    ∃ k : ZMod 3, (x,y,z,u,v) ∈ boundaryEight k := by
  unfold Model
  decide

end DoublePiezas598
