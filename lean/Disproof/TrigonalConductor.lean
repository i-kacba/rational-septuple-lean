import Disproof.TrigonalNode

namespace TrigonalConductor
open TrigonalTheta TrigonalNode

set_option maxHeartbeats 0

theorem binary_fibre {K : Type*} [CommRing K] (hp : (2:K)=0) (x r y w : K) :
    curve x r y w = y*(y+w)*(x+r)*((x^2+x*r+r^2)*w+x*r*y) := by
  unfold curve
  linear_combination (x^3*y^2*w+x^3*y*w^2-x^2*r*y^2*w-4*x^2*r*y*w^2-2*x^2*r*w^3-3*x*r^2*y^2*w-2*x*r^2*y*w^2+3*x*r^2*w^3-r^3*y^2*w+r^3*y*w^2-r^3*w^3)*hp

def exceptional {K : Type*} [CommRing K] (s t a : K) := a^2*s+a^2*t+a*s^2+a*t^2+s*t^2

theorem exceptional_count :
    ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter (fun z => exceptional z.1 z.2 1=0)).card=3 ∧
    exceptional (1:ZMod 2) 0 0=0 ∧ exceptional (0:ZMod 2) 1 0=0 ∧ exceptional (1:ZMod 2) 1 0≠0 := by decide +kernel

theorem exceptional_affine_shift {K : Type*} [CommRing K] (hp : (2:K)=0) (s t d : K) :
    exceptional s (t+d) 1 = exceptional s t 1 + d + (s+1)*d^2 := by
  unfold exceptional
  linear_combination ((s+1)*d*t)*hp

def strictChart {K : Type*} [CommRing K] (s u v : K) : K := s^2*v^3 + 3*s^2*v^2 + 3*s*v^3 + 13*s*v^2 + 9*s*v + u^2*v + u^2 + 3*u*v^2 + 10*u*v + 5*u + 2*v^3 + 17*v^2 + 26*v + 6

theorem blowup {K : Type*} [CommRing K] (s u v : K) (hp : s*u=2) :
    curve (1+s) 1 (1+s*v) 1 = s^3*strictChart s u v := by
  unfold curve strictChart
  linear_combination (-s^2*u*v - s^2*u - 3*s^2*v^2 - 10*s^2*v - 5*s^2 - 2*s*v - 2*s)*hp

theorem on_exceptional {K : Type*} [CommRing K] (hp : (2:K)=0) (u v : K) :
    strictChart 0 u v = exceptional 1 v u := by
  unfold strictChart exceptional
  linear_combination (u*v^2 + 5*u*v + 2*u + v^3 + 8*v^2 + 13*v + 3)*hp

theorem three_branches {K : Type*} [CommRing K] (hp : (2:K)=0) (s v : K) :
    strictChart s 0 v = v*(s*v+1)*(s*v+s+v) := by
  unfold strictChart
  linear_combination (s^2*v^2 + s*v^3 + 6*s*v^2 + 4*s*v + v^3 + 8*v^2 + 13*v + 3)*hp

theorem first_node {K : Type*} [CommRing K] (hp : (32189:K)=0) (x : K) :
    (-4329*x^9 - 12257*x^8 - 9465*x^7 + 14191*x^6 + 9174*x^5 + 15293*x^4 + 15732*x^3 - 11236*x^2 + 14296*x + 2227)*dFirst x + (8408*x^10 - 8347*x^9 - 10325*x^8 - 7333*x^7 - 2108*x^6 + 5717*x^5 + 14272*x^4 - 521*x^3 + 8249*x^2 + 1825*x - 14425)*derFirst x = x-7790 := by
  unfold dFirst derFirst
  linear_combination (243*x^21 - 135*x^20 - 1692*x^19 + 1944*x^18 + 1370*x^17 - 3023*x^16 + 1057*x^15 + 632*x^14 - 1833*x^13 + 2987*x^12 - 1470*x^11 - 2525*x^10 + 5362*x^9 - 2888*x^8 - 2535*x^7 + 3946*x^6 - 1080*x^5 - 874*x^4 + 624*x^3 - 125*x^2 - 3*x + 3)*hp

theorem second_node {K : Type*} [CommRing K] (hp : (32189:K)=0) (y : K) :
    (-12441*y^9 - 10915*y^8 + 15044*y^7 - 15483*y^6 - 5820*y^5 + 15948*y^4 + 11185*y^3 - 10163*y^2 - 10988*y - 938)*dSecond y + (9084*y^10 - 5492*y^9 + 6674*y^8 + 4636*y^7 - 8945*y^6 - 7150*y^5 - 11736*y^4 - 10190*y^3 + 8653*y^2 - 13106*y - 771)*derSecond y = y-8567 := by
  unfold dSecond derSecond
  linear_combination (3*y^21 - 35*y^20 + 88*y^19 + 57*y^18 - 566*y^17 + 986*y^16 - 703*y^15 - 261*y^14 + 971*y^13 - 545*y^12 + 122*y^11 + 239*y^10 - 1096*y^9 + 916*y^8 - 175*y^7 - 351*y^6 + 120*y^5 - 138*y^4 + 236*y^3 - 196*y^2 + 51*y + 3)*hp

private theorem nonsplit : (2044^2-4*7653*17732 : ZMod 32189)^16094 = -1 := by
  let b : ZMod 32189 := 2044^2-4*7653*17732
  change b^16094 = -1
  have h1 : b^1 = 16678 := by decide +kernel
  have h3 : b^3 = 15168 := by
    rw [show 3 = (1+1)+1 by decide, pow_succ, pow_add, h1]
    decide +kernel
  have h7 : b^7 = 4802 := by
    rw [show 7 = (3+3)+1 by decide, pow_succ, pow_add, h3]
    decide +kernel
  have h15 : b^15 = 11345 := by
    rw [show 15 = (7+7)+1 by decide, pow_succ, pow_add, h7]
    decide +kernel
  have h31 : b^31 = 31210 := by
    rw [show 31 = (15+15)+1 by decide, pow_succ, pow_add, h15]
    decide +kernel
  have h62 : b^62 = 24960 := by
    rw [show 62 = (31+31) by decide, pow_add, h31]
    decide +kernel
  have h125 : b^125 = 15773 := by
    rw [show 125 = (62+62)+1 by decide, pow_succ, pow_add, h62]
    decide +kernel
  have h251 : b^251 = 9805 := by
    rw [show 251 = (125+125)+1 by decide, pow_succ, pow_add, h125]
    decide +kernel
  have h502 : b^502 = 21671 := by
    rw [show 502 = (251+251) by decide, pow_add, h251]
    decide +kernel
  have h1005 : b^1005 = 31777 := by
    rw [show 1005 = (502+502)+1 by decide, pow_succ, pow_add, h502]
    decide +kernel
  have h2011 : b^2011 = 71 := by
    rw [show 2011 = (1005+1005)+1 by decide, pow_succ, pow_add, h1005]
    decide +kernel
  have h4023 : b^4023 = 28319 := by
    rw [show 4023 = (2011+2011)+1 by decide, pow_succ, pow_add, h2011]
    decide +kernel
  have h8047 : b^8047 = 29540 := by
    rw [show 8047 = (4023+4023)+1 by decide, pow_succ, pow_add, h4023]
    decide +kernel
  have h16094 : b^16094 = (-1) := by
    rw [show 16094 = (8047+8047) by decide, pow_add, h8047]
    decide +kernel
  exact h16094

theorem odd_node :
    curve (7790:ZMod 32189) 1 8567 1=0 ∧
    (curve (7790:ℤ) 1 8567 1 / 32189) % 32189=19687 ∧
    (2044^2-4*7653*17732 : ZMod 32189)^16094 = -1 ∧
    (9^2-4*2*14 : ZMod 19)^9=1 := by
  exact ⟨by decide +kernel, by decide +kernel, nonsplit, by decide +kernel⟩

theorem odd_tangent {K : Type*} [CommRing K] (hp : (32189:K)=0) (s t : K) :
    curve (7790+s) 1 (8567+t) 1 = 3*s^3*t^2 - 12973*s^3*t + 1219*s^3 + s^2*t^3 - 755*s^2*t^2 + 1827*s^2*t + 7653*s^2 + 15581*s*t^3 + 5646*s*t^2 + 2044*s*t + 15625*t^3 - 14457*t^2 := by
  unfold curve
  linear_combination (2*s^3*t + 6841*s^3 + 3*s^2*t^2 + 44162*s^2*t + 179410777*s^2 + 29408*s*t^2 + 397318871*s*t + 1549812757332*s + 1885*t^3 + 92518884*t^2 + 1170115538551*t + 4419617774829770)*hp

/-- The two coordinate changes used by the finite-field point counter. -/
theorem depressed {K : Type*} [CommRing K] (h c d z : K) :
    (z-h)^3+3*h*(z-h)^2+c*(z-h)+d =
    z^3+(c-3*h^2)*z+(d-c*h+2*h^3) := by ring

theorem root_table {K : Type*} [Field K] (p q z : K) (hp : p≠0) (hq : q≠0) :
    (q/p*z)^3+p*(q/p*z)+q=0 ↔ q^2*z^3+p^3*(z+1)=0 := by
  field_simp [hp]
  constructor
  · intro h
    have h' : q*(q^2*z^3+p^3*(z+1))=0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hq
  · intro h
    linear_combination q*h

end TrigonalConductor
