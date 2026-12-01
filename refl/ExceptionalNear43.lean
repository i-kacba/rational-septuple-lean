import Mathlib

namespace ExceptionalNear43

def q4 (a b c d : ℚ) : ℚ := (a+b+c+d)^2-4*(1+(a*b+a*c+a*d+b*c+b*d+c*d)+a*b*c*d)
def q5 (a b c d z : ℚ) : ℚ := (a+b+c+d+z-a*b*c*d*z)^2-4*(1+(a*b+a*c+a*d+b*c+b*d+c*d)+(a+b+c+d)*z+a*b*c*d+(a*b*c+a*b*d+a*c*d+b*c*d)*z)
def A2 (l : ℚ) : ℚ := 8*(l^2-1)^2*(3*l^3+l^2+5*l-1)*(5*l^5-11*l^4+2*l^3-22*l^2-7*l+1)
def A1 (l : ℚ) : ℚ := (l^2-1)*(25*l^12-30*l^10-1553*l^8-4356*l^6-3033*l^4+770*l^2-15)
def T (l : ℚ) : ℚ := (l^2-1)^3*(5*l^4+10*l^2+1)

/-- Forward polynomial identities verified over the genus-three function field by exceptional_near43.py. -/
def MarkedChart : Prop := ∀ l W : ℚ, W^2=(5*l^4+10*l^2+1)*(5*l^4-22*l^2+33) →
  l^2-1≠0 → A2 l≠0 →
  let a := (-(A1 l)+T l*W)/(2*A2 l)
  let r := (3*l^2+1)/(2*(l^2-1))
  let b := (r^2-1)/a
  let S := a+b
  let c := S+l*(l^2+3)/(l^2-1)
  let M := S+(2*r^2-1)*c
  let P := (r^2-1)*(l^2-1)
  let d := ((P^2-6*P-3)/4-2*a*M)/(b-a)
  let m := 2*M-d
  let E := l^2*(r-1)-(r+1)
  let F := l^2*(2*r-1)^2*(r+1)-(2*r+1)^2*(r-1)
  let e := 4*l*(l*S+l^2*(r-1)+(r+1))/E^2
  let f := 4*l*(4*r^2-1)*(l*(4*r^2-1)*S+l^2*(2*r-1)^2*(r+1)+(2*r+1)^2*(r-1))/F^2
  a≠0 → b-a≠0 → E≠0 → F≠0 →
    (a*b*d*m-1)^2=4*(1+b*d)*(1+a*m) ∧ q5 a b d m e=0 ∧ q5 a b d m f=0 ∧
    q4 d e m c=0 ∧ q4 d b a c=0 ∧ q4 b a m c=0 ∧ 1+d*m=l^2

theorem inverse (l W a b c d m : ℚ) (hl : l^2-1≠0) (hs : l^2+3≠0) (hT : T l≠0) (hA : A2 l≠0)
    (hprod : 1+d*m=l^2) (hc : c=a+b+l*(l^2+3)/(l^2-1)) (ha : a=(-(A1 l)+T l*W)/(2*A2 l)) :
    (c-a-b)*((1+d*m)-1)/((1+d*m)+3)=l ∧ (2*A2 l*a+A1 l)/T l=W := by
  rw [hprod,hc,ha]; constructor <;> field_simp [hl,hs,hT,hA] <;> ring

end ExceptionalNear43
