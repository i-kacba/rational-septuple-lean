import Disproof.TrigonalTheta
import Mathlib.Algebra.Polynomial.Derivative

namespace TrigonalNode

set_option maxHeartbeats 0

def disc {R : Type*} [CommRing R] (a b c d : R) := b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

def dFirst {R : Type*} [CommRing R] (x : R) : R := 81*x^12 + 54*x^11 - 477*x^10 + 414*x^9 + 499*x^8 - 912*x^7 + 258*x^6 + 392*x^5 - 333*x^4 + 90*x^3 + 3*x^2 - 6*x + 1

def derFirst {R : Type*} [CommRing R] (x : R) : R := 972*x^11 + 594*x^10 - 4770*x^9 + 3726*x^8 + 3992*x^7 - 6384*x^6 + 1548*x^5 + 1960*x^4 - 1332*x^3 + 270*x^2 + 6*x - 6

theorem discriminantFirst {R : Type*} [CommRing R] (x : R) :
    disc (x^2 + x) (3*x^3 + x^2 - 3*x - 1) (3*x^3 - 6*x^2 - 2*x + 3) (-4*x^2 + 6*x - 2) = dFirst x := by unfold disc dFirst; ring

theorem derivativeFirst {R : Type*} [CommRing R] :
    Polynomial.derivative (dFirst (Polynomial.X : Polynomial R)) = derFirst Polynomial.X := by
  simp [dFirst, derFirst, Polynomial.derivative_pow, Polynomial.derivative_mul] <;> norm_num [Polynomial.C_ofNat] <;> ring

theorem goodFirst {R : Type*} [CommRing R] (x : R) :
    (-93965493020950749881891628*x^10 - 84375693831998037952727190*x^9 + 441867151204012604208020760*x^8 - 227512249042018041034556886*x^7 - 472559156720737919639727666*x^6 + 487111339136179627482893586*x^5 + 16464535151876696881448466*x^4 - 202365802576846330153773930*x^3 + 64746920333465720652259566*x^2 + 1234352915588973759493764*x - 1085477360101147511672090) * dFirst x + (7830457751745895823490969*x^11 + 7466333249985719597365653*x^10 - 44382932537298589452518514*x^9 + 26773415747715394876667760*x^8 + 58091728744229162782910043*x^7 - 72252749981323999343440659*x^6 + 947110844406089906187405*x^5 + 40972552060572655808229027*x^4 - 19664981611256111043467520*x^3 + 1152611730704926368324138*x^2 + 1092232130628314383979521*x - 198970715404328754274863) * derFirst x = (2:R)^15 * (19:R)^1 * (17551:R)^3 * (32189:R)^1 := by
  unfold dFirst derFirst; ring

theorem nodeFirst {R : Type*} [CommRing R] (hp : (19:R)=0) (x : R) :
    (4*x^8 + 11*x^7 + 14*x^6 + 6*x^5 + 11*x^4 + 15*x^3 + 11*x^2 + 6*x + 17) * dFirst x + (6*x^9 + x^8 + 16*x^7 + 18*x^6 + x^5 + 15*x^4 + 10*x^3 + 2*x^2 + x + 14) * derFirst x = x - 10 := by
  unfold dFirst derFirst
  linear_combination (324*x^20 + 297*x^19 - 666*x^18 + 2223*x^17 - 1889*x^16 - 2042*x^15 + 7612*x^14 - 4411*x^13 - 3819*x^12 + 8354*x^11 - 2174*x^10 - 5577*x^9 + 5288*x^8 + 2042*x^7 - 4676*x^6 + 1547*x^5 + 1129*x^4 - 891*x^3 + 200*x^2 - x - 3) * hp

def dSecond {R : Type*} [CommRing R] (y : R) : R := y^12 - 12*y^11 + 24*y^10 + 64*y^9 - 262*y^8 + 208*y^7 + 132*y^6 - 128*y^5 - 27*y^4 - 36*y^3 + 228*y^2 - 192*y + 64

def derSecond {R : Type*} [CommRing R] (y : R) : R := 12*y^11 - 132*y^10 + 240*y^9 + 576*y^8 - 2096*y^7 + 1456*y^6 + 792*y^5 - 640*y^4 - 108*y^3 - 108*y^2 + 456*y - 192

theorem discriminantSecond {R : Type*} [CommRing R] (y : R) :
    disc (3*y^2 + 3*y) (y^3 + y^2 - 6*y - 4) (y^3 - 3*y^2 - 2*y + 6) (-y^2 + 3*y - 2) = dSecond y := by unfold disc dSecond; ring

theorem derivativeSecond {R : Type*} [CommRing R] :
    Polynomial.derivative (dSecond (Polynomial.X : Polynomial R)) = derSecond Polynomial.X := by
  simp [dSecond, derSecond, Polynomial.derivative_pow, Polynomial.derivative_mul] <;> norm_num [Polynomial.C_ofNat] <;> ring

theorem goodSecond {R : Type*} [CommRing R] (y : R) :
    (8378303989225495270747524*y^10 - 70603703805042781902385176*y^9 - 49313267805212230356302280*y^8 + 621935265156451813229091432*y^7 - 147109603155909554415477976*y^6 - 1575017905624991850135928696*y^5 + 256131722459408604785101344*y^4 + 1519451080062570377095777680*y^3 + 893252030681836267445262108*y^2 - 8168203179453684066409416*y - 290961409708841411250051456) * dSecond y + (-698191999102124605895627*y^11 + 6581833982855689764427725*y^10 + 3113140993728992945762481*y^9 - 68496999669893184233453455*y^8 + 38691608491204461694823095*y^7 + 196995202069698078593814719*y^6 - 91950102670695945768705041*y^5 - 258236967934699100972466737*y^4 - 100058451077920303334291692*y^3 + 81387753361676458543640660*y^2 + 24656033479689801962282720*y - 110982164983579107901318848) * derSecond y = (2:R)^12 * (3:R)^1 * (19:R)^1 * (647:R)^3 * (1097:R)^3 * (32189:R)^1 := by
  unfold dSecond derSecond; ring

theorem nodeSecond {R : Type*} [CommRing R] (hp : (19:R)=0) (y : R) :
    (8*y^9 + 10*y^8 + 18*y^7 + 8*y^6 + 10*y^5 + 8*y^4 + 6*y^2 + 15*y + 1) * dSecond y + (12*y^10 + 3*y^9 + 4*y^8 + 15*y^7 + 11*y^6 + 4*y^5 + 3*y^4 + 6*y^3 + 16*y^2 + 13*y + 16) * derSecond y = y - 6 := by
  unfold dSecond derSecond
  linear_combination (8*y^21 - 86*y^20 + 138*y^19 + 412*y^18 - 1338*y^17 + 840*y^16 + 808*y^15 - 1114*y^14 + 81*y^13 + 773*y^12 + 674*y^11 - 304*y^10 - 880*y^9 + 770*y^8 - 72*y^7 + 1082*y^6 + 49*y^5 - 521*y^4 + 276*y^3 - 60*y^2 + 293*y - 158) * hp

theorem lift_value : TrigonalTheta.curve (10:ℤ) 1 6 1 = 19*7800 ∧ (7800:ℕ)%19=10 := by decide

theorem tangent_cone {R : Type*} [CommRing R] (hp : (19:R)=0) (s t : R) :
    TrigonalTheta.curve (10+s) 1 (6+t) 1 = (3*t^2 + t + 12)*s^3 + (t^3 + 14*t^2 + 11*t + 2)*s^2 + (2*t^3 + 3*t^2 + 9*t)*s + (15*t^3 + 14*t^2) := by
  unfold TrigonalTheta.curve
  linear_combination ((2*t + 6)*s^3 + (5*t^2 + 67*t + 210)*s^2 + (t^3 + 68*t^2 + 739*t + 2218)*s + (5*t^3 + 265*t^2 + 2689*t + 7800)) * hp

theorem hessian : (4*9-9^2 : ZMod 19) ≠ 0 := by decide

end TrigonalNode
