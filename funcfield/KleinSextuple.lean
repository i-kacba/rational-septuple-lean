import Mathlib

/-!
Klein sextuple over Q(i)(t) (funcfield/REPORT.md): with s = (t^2+1)/(2t), tau = s^2 the entries
  x0 = 3i tau, x1 = 3i/tau, x2 = i(2-tau)/3, x3 = i(2tau-1)/(3tau),
  x4 = ((4-3i)tau+4+3i)/(3(tau-1)), x5 = (-(4+3i)tau-4+3i)/(3(tau-1))
are rational functions of degree 4 in t, and every x_a x_b + 1 is the square of an explicit rational
function over Q(i, sqrt 2).  Each theorem below is the cleared-denominator identity
  (N_a N_b + D_a D_b) * V^2 = (kappa * U)^2 * D_a * D_b,   x_a = N_a/D_a,  x_a x_b + 1 = (kappa U/V)^2,
valid in every field of characteristic 0 containing i, w with i^2 = -1, w^2 = 2.
-/

namespace FuncField.KleinSextuple

theorem pair_01 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((3*i*t^4 + 6*i*t^2 + 3*i) * (12*i*t^2) + (4*t^2) * (t^4 + 2*t^2 + 1)) * (1) ^ 2 =
      ((2*i*w) * (1)) ^ 2 * (4*t^2) * (t^4 + 2*t^2 + 1) := by
  linear_combination (-16*t^6*w^2 + 36*t^6 - 32*t^4*w^2 + 72*t^4 - 16*t^2*w^2 + 36*t^2) * hi + (16*t^6 + 32*t^4 + 16*t^2) * hw

theorem pair_02 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((3*i*t^4 + 6*i*t^2 + 3*i) * (-i*t^4 + 6*i*t^2 - i) + (4*t^2) * (12*t^2)) * (4*t^2) ^ 2 =
      ((1) * (t^4 - 2*t^2 + 1)) ^ 2 * (4*t^2) * (12*t^2) := by
  linear_combination (-48*t^12 + 192*t^10 + 480*t^8 + 192*t^6 - 48*t^4) * hi + (0) * hw

theorem pair_03 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((3*i*t^4 + 6*i*t^2 + 3*i) * (2*i*t^4 + 2*i) + (4*t^2) * (3*t^4 + 6*t^2 + 3)) * (2*t) ^ 2 =
      ((i*w) * (t^2 - 1)) ^ 2 * (4*t^2) * (3*t^4 + 6*t^2 + 3) := by
  linear_combination (-12*t^10*w^2 + 24*t^10 + 48*t^8 + 24*t^6*w^2 + 48*t^6 + 48*t^4 - 12*t^2*w^2 + 24*t^2) * hi + (12*t^10 - 24*t^6 + 12*t^2) * hw

theorem pair_04 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((3*i*t^4 + 6*i*t^2 + 3*i) * (-3*i*t^4 + 6*i*t^2 - 3*i + 4*t^4 + 24*t^2 + 4) + (4*t^2) * (3*t^4 - 6*t^2 + 3)) * (2*i*t^3 - 2*i*t + 4*t^3 - 4*t) ^ 2 =
      ((i + 2) * (i*t^4 + 6*i*t^2 + i + 2*t^4 + 4*t^2 + 2)) ^ 2 * (4*t^2) * (3*t^4 - 6*t^2 + 3) := by
  linear_combination (-48*i^2*t^14 - 48*i^2*t^12 - 144*i^2*t^10 + 480*i^2*t^8 - 144*i^2*t^6 - 48*i^2*t^4 - 48*i^2*t^2 - 192*i*t^14 - 192*i*t^12 - 576*i*t^10 + 1920*i*t^8 - 576*i*t^6 - 192*i*t^4 - 192*i*t^2 - 192*t^14 - 192*t^12 - 576*t^10 + 1920*t^8 - 576*t^6 - 192*t^4 - 192*t^2) * hi + (0) * hw

theorem pair_05 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((3*i*t^4 + 6*i*t^2 + 3*i) * (-3*i*t^4 + 6*i*t^2 - 3*i - 4*t^4 - 24*t^2 - 4) + (4*t^2) * (3*t^4 - 6*t^2 + 3)) * (-2*i*t^3 + 2*i*t + 4*t^3 - 4*t) ^ 2 =
      ((2 - i) * (-i*t^4 - 6*i*t^2 - i + 2*t^4 + 4*t^2 + 2)) ^ 2 * (4*t^2) * (3*t^4 - 6*t^2 + 3) := by
  linear_combination (-48*i^2*t^14 - 48*i^2*t^12 - 144*i^2*t^10 + 480*i^2*t^8 - 144*i^2*t^6 - 48*i^2*t^4 - 48*i^2*t^2 + 192*i*t^14 + 192*i*t^12 + 576*i*t^10 - 1920*i*t^8 + 576*i*t^6 + 192*i*t^4 + 192*i*t^2 - 192*t^14 - 192*t^12 - 576*t^10 + 1920*t^8 - 576*t^6 - 192*t^4 - 192*t^2) * hi + (0) * hw

theorem pair_12 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((12*i*t^2) * (-i*t^4 + 6*i*t^2 - i) + (t^4 + 2*t^2 + 1) * (12*t^2)) * (t^2 + 1) ^ 2 =
      ((w) * (t^2 - 1)) ^ 2 * (t^4 + 2*t^2 + 1) * (12*t^2) := by
  linear_combination (-12*t^10 + 48*t^8 + 120*t^6 + 48*t^4 - 12*t^2) * hi + (-12*t^10 + 24*t^6 - 12*t^2) * hw

theorem pair_13 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((12*i*t^2) * (2*i*t^4 + 2*i) + (t^4 + 2*t^2 + 1) * (3*t^4 + 6*t^2 + 3)) * (t^4 + 2*t^2 + 1) ^ 2 =
      ((1) * (t^4 - 2*t^2 + 1)) ^ 2 * (t^4 + 2*t^2 + 1) * (3*t^4 + 6*t^2 + 3) := by
  linear_combination (24*t^14 + 96*t^12 + 168*t^10 + 192*t^8 + 168*t^6 + 96*t^4 + 24*t^2) * hi + (0) * hw

theorem pair_14 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((12*i*t^2) * (-3*i*t^4 + 6*i*t^2 - 3*i + 4*t^4 + 24*t^2 + 4) + (t^4 + 2*t^2 + 1) * (3*t^4 - 6*t^2 + 3)) * (t^4 - 1) ^ 2 =
      ((1) * (8*i*t^2 + t^4 + 6*t^2 + 1)) ^ 2 * (t^4 + 2*t^2 + 1) * (3*t^4 - 6*t^2 + 3) := by
  linear_combination (-36*t^14 - 120*t^12 + 36*t^10 + 240*t^8 + 36*t^6 - 120*t^4 - 36*t^2) * hi + (0) * hw

theorem pair_15 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((12*i*t^2) * (-3*i*t^4 + 6*i*t^2 - 3*i - 4*t^4 - 24*t^2 - 4) + (t^4 + 2*t^2 + 1) * (3*t^4 - 6*t^2 + 3)) * (t^4 - 1) ^ 2 =
      ((1) * (-8*i*t^2 + t^4 + 6*t^2 + 1)) ^ 2 * (t^4 + 2*t^2 + 1) * (3*t^4 - 6*t^2 + 3) := by
  linear_combination (-36*t^14 - 120*t^12 + 36*t^10 + 240*t^8 + 36*t^6 - 120*t^4 - 36*t^2) * hi + (0) * hw

theorem pair_23 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((-i*t^4 + 6*i*t^2 - i) * (2*i*t^4 + 2*i) + (12*t^2) * (3*t^4 + 6*t^2 + 3)) * (6*t^3 + 6*t) ^ 2 =
      ((w) * (t^4 + 6*t^2 + 1)) ^ 2 * (12*t^2) * (3*t^4 + 6*t^2 + 3) := by
  linear_combination (-72*t^14 + 288*t^12 + 648*t^10 + 576*t^8 + 648*t^6 + 288*t^4 - 72*t^2) * hi + (-36*t^14 - 504*t^12 - 2268*t^10 - 3600*t^8 - 2268*t^6 - 504*t^4 - 36*t^2) * hw

theorem pair_24 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((-i*t^4 + 6*i*t^2 - i) * (-3*i*t^4 + 6*i*t^2 - 3*i + 4*t^4 + 24*t^2 + 4) + (12*t^2) * (3*t^4 - 6*t^2 + 3)) * (-12*i*t^3 + 12*i*t + 6*t^3 - 6*t) ^ 2 =
      ((1 - 2*i) * (-2*i*t^4 + 12*i*t^2 - 2*i + t^4 + 6*t^2 + 1)) ^ 2 * (12*t^2) * (3*t^4 - 6*t^2 + 3) := by
  linear_combination (-144*i^2*t^14 + 3744*i^2*t^12 - 22896*i^2*t^10 + 38592*i^2*t^8 - 22896*i^2*t^6 + 3744*i^2*t^4 - 144*i^2*t^2 + 144*i*t^14 - 3744*i*t^12 + 22896*i*t^10 - 38592*i*t^8 + 22896*i*t^6 - 3744*i*t^4 + 144*i*t^2 - 36*t^14 + 936*t^12 - 5724*t^10 + 9648*t^8 - 5724*t^6 + 936*t^4 - 36*t^2) * hi + (0) * hw

theorem pair_25 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((-i*t^4 + 6*i*t^2 - i) * (-3*i*t^4 + 6*i*t^2 - 3*i - 4*t^4 - 24*t^2 - 4) + (12*t^2) * (3*t^4 - 6*t^2 + 3)) * (12*i*t^3 - 12*i*t + 6*t^3 - 6*t) ^ 2 =
      ((2*i + 1) * (2*i*t^4 - 12*i*t^2 + 2*i + t^4 + 6*t^2 + 1)) ^ 2 * (12*t^2) * (3*t^4 - 6*t^2 + 3) := by
  linear_combination (-144*i^2*t^14 + 3744*i^2*t^12 - 22896*i^2*t^10 + 38592*i^2*t^8 - 22896*i^2*t^6 + 3744*i^2*t^4 - 144*i^2*t^2 - 144*i*t^14 + 3744*i*t^12 - 22896*i*t^10 + 38592*i*t^8 - 22896*i*t^6 + 3744*i*t^4 - 144*i*t^2 - 36*t^14 + 936*t^12 - 5724*t^10 + 9648*t^8 - 5724*t^6 + 936*t^4 - 36*t^2) * hi + (0) * hw

theorem pair_34 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((2*i*t^4 + 2*i) * (-3*i*t^4 + 6*i*t^2 - 3*i + 4*t^4 + 24*t^2 + 4) + (3*t^4 + 6*t^2 + 3) * (3*t^4 - 6*t^2 + 3)) * (3*i*t^4 - 3*i + 12*t^4 - 12) ^ 2 =
      ((i + 4) * (i*t^4 + 6*i*t^2 + i + 4*t^4 + 4)) ^ 2 * (3*t^4 + 6*t^2 + 3) * (3*t^4 - 6*t^2 + 3) := by
  linear_combination (-63*i^2*t^16 - 324*i^2*t^12 + 774*i^2*t^8 - 324*i^2*t^4 - 63*i^2 - 504*i*t^16 - 2592*i*t^12 + 6192*i*t^8 - 2592*i*t^4 - 504*i - 1008*t^16 - 5184*t^12 + 12384*t^8 - 5184*t^4 - 1008) * hi + (0) * hw

theorem pair_35 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((2*i*t^4 + 2*i) * (-3*i*t^4 + 6*i*t^2 - 3*i - 4*t^4 - 24*t^2 - 4) + (3*t^4 + 6*t^2 + 3) * (3*t^4 - 6*t^2 + 3)) * (-3*i*t^4 + 3*i + 12*t^4 - 12) ^ 2 =
      ((4 - i) * (-i*t^4 - 6*i*t^2 - i + 4*t^4 + 4)) ^ 2 * (3*t^4 + 6*t^2 + 3) * (3*t^4 - 6*t^2 + 3) := by
  linear_combination (-63*i^2*t^16 - 324*i^2*t^12 + 774*i^2*t^8 - 324*i^2*t^4 - 63*i^2 + 504*i*t^16 + 2592*i*t^12 - 6192*i*t^8 + 2592*i*t^4 + 504*i - 1008*t^16 - 5184*t^12 + 12384*t^8 - 5184*t^4 - 1008) * hi + (0) * hw

theorem pair_45 {R : Type*} [CommRing R] (i w t : R) (hi : i ^ 2 = -1) (hw : w ^ 2 = 2) :
    ((-3*i*t^4 + 6*i*t^2 - 3*i + 4*t^4 + 24*t^2 + 4) * (-3*i*t^4 + 6*i*t^2 - 3*i - 4*t^4 - 24*t^2 - 4) + (3*t^4 - 6*t^2 + 3) * (3*t^4 - 6*t^2 + 3)) * (3*t^4 - 6*t^2 + 3) ^ 2 =
      ((4*i) * (t^4 + 6*t^2 + 1)) ^ 2 * (3*t^4 - 6*t^2 + 3) * (3*t^4 - 6*t^2 + 3) := by
  linear_combination (-63*t^16 - 1800*t^14 + 2844*t^12 + 5832*t^10 - 13626*t^8 + 5832*t^6 + 2844*t^4 - 1800*t^2 - 63) * hi + (0) * hw

end FuncField.KleinSextuple
