import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Four regular quintuple omissions from six entries, and two regular fourths. -/
namespace FourOmissions

def cut (s₁ s₂ s₅ s₆ x : ℚ) :=
  -3*x^4+2*s₁*x^3+(s₁^2+2*s₆-4*(1+s₂))*x^2-(2*s₁*s₆+4*s₅)*x+s₆^2+4*s₆

theorem omit_entry (x b₁ b₂ b₄ b₅ : ℚ) :
    cut (x+b₁) (b₂+x*b₁) (b₅+x*b₄) (x*b₅) x =
      x^2*((b₁-b₅)^2-4*(1+b₂+b₄)) := by unfold cut; ring

private theorem cubic_zero {A B C D p q r s : ℚ}
    (root : ∀ x ∈ [p,q,r,s], A*x^3+B*x^2+C*x+D=0)
    (hpq : p≠q) (hpr : p≠r) (hps : p≠s) (hqr : q≠r) (hqs : q≠s) (hrs : r≠s) :
    A=0 ∧ B=0 ∧ C=0 ∧ D=0 := by
  have pair (x : ℚ) (hx : x ∈ [p,q,r,s]) (hne : p≠x) :
      A*(p^2+p*x+x^2)+B*(p+x)+C=0 := by
    apply (mul_eq_zero.mp (show (p-x)*(A*(p^2+p*x+x^2)+B*(p+x)+C)=0 by
      linear_combination root p (by simp)-root x hx)).resolve_left (sub_ne_zero.mpr hne)
  have Q := pair q (by simp) hpq
  have triple (x : ℚ) (hx : x ∈ [p,q,r,s]) (hp : p≠x) (hq : q≠x) :
      A*(p+q+x)+B=0 := by
    apply (mul_eq_zero.mp (show (q-x)*(A*(p+q+x)+B)=0 by
      linear_combination Q - pair x hx hp)).resolve_left (sub_ne_zero.mpr hq)
  have R := triple r (by simp) hpr hqr
  have S := triple s (by simp) hps hqs
  have hA := (mul_eq_zero.mp (show (r-s)*A=0 by linear_combination R-S)).resolve_left (sub_ne_zero.mpr hrs)
  have hB : B=0 := by simpa [hA] using R
  have hC : C=0 := by simpa [hA,hB] using Q
  exact ⟨hA,hB,hC,by simpa [hA,hB,hC] using root p (by simp)⟩

def e₁ (p q r s : ℚ) := p+q+r+s
def e₂ (p q r s : ℚ) := p*q+p*r+p*s+q*r+q*s+r*s
def e₃ (p q r s : ℚ) := p*q*r+p*q*s+p*r*s+q*r*s

theorem four_roots {a b c d t u : ℚ}
    (ht : t≠0) (hn : a*b*c*d≠0)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (H : ∀ x ∈ [a,b,c,d], cut (e₁ a b c d+u) (e₂ a b c d+u*e₁ a b c d+t)
      (t*e₃ a b c d+u*(a*b*c*d)) (t*(a*b*c*d)) x=0) :
    e₁ a b c d=2*u ∧ e₂ a b c d=u^2-12-4*t-6/t ∧
    e₃ a b c d=u*(6*t+4)/t^2 ∧ a*b*c*d= -(3+4*t)/t^2 := by
  let E := e₁ a b c d
  let F := e₂ a b c d
  let G := e₃ a b c d
  let K := a*b*c*d
  let S := E+u
  let T := F+u*E+t
  let V := t*G+u*K
  let W := t*K
  have roots : ∀ x ∈ [a,b,c,d], (2*S-3*E)*x^3+(S^2+2*W-4*(1+T)+3*F)*x^2+
      (-(2*S*W+4*V)-3*G)*x+(W^2+4*W+3*K)=0 := by
    intro x hx
    have poly : x^4-E*x^3+F*x^2-G*x+K=(x-a)*(x-b)*(x-c)*(x-d) := by
      dsimp [E,F,G,K,e₁,e₂,e₃]; ring
    have h := H x hx
    change cut S T V W x=0 at h
    unfold cut at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have zero : (x-a)*(x-b)*(x-c)*(x-d)=0 := by rcases hx with h|h|h|h <;> simp [h]
    linear_combination h+3*(poly.trans zero)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cubic_zero roots hab hac had hbc hbd hcd
  change E=2*u ∧ F=_ ∧ G=_ ∧ K=_
  dsimp only [S,T,V,W] at h₁ h₂ h₃ h₄
  have a₁ : E=2*u := by linarith only [h₁]
  have a₄ : t^2*K+4*t+3=0 := by
    exact (mul_eq_zero.mp (show K*(t^2*K+4*t+3)=0 by linear_combination h₄)).resolve_left hn
  have hK : 3+4*t≠0 := by
    intro h
    have : t^2*K=0 := by linarith only [a₄,h]
    exact (mul_ne_zero (pow_ne_zero _ ht) hn) this
  rw [a₁] at h₂ h₃
  refine ⟨a₁,?_,?_,?_⟩
  · field_simp [ht]
    linear_combination -t*h₂ + 2*a₄
  · field_simp [ht]
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (3+4*t)*(G*t^2-u*(6*t+4))=0 by
      linear_combination -t^2*h₃-u*(6*t+4)*a₄)).resolve_left hK
  · field_simp [ht]
    linear_combination a₄

/-- The common spare's monic equation after scaling every entry by the same a. -/
theorem scaled_fourth {a x b c d : ℚ} (ha : a≠0)
    (H : (x-(b+c+d))^2 = 4*(1+(b*c+b*d+c*d)+b*c*d*x)) :
    let R₁ := a*(b+c+d)
    let R₂ := a^2*(b*c+b*d+c*d)
    let R₃ := a^3*(b*c*d)
    (a*x)^2+(-2*R₁-4*R₃/a^2)*(a*x)+R₁^2-4*(a^2+R₂)=0 := by
  dsimp only
  field_simp [ha]
  linear_combination a^2*H

/-- Eliminate a² in favour of B=a²-a(b+c) using the exterior quartic's constant term. -/
theorem area {A S t : ℚ} (hA : A≠0) (ht : t≠0) (hz : t+1≠0)
    (R : A*S*(6*t+4)/t^2 - A*(S^2-A*(12+4*t+6/t)-A*(2*S-A)) =
        -A*(3+4*t)/t^2) :
    A=(t^2*(A-S)^2+(6*t+4)*(A-S)-(3+4*t))/(4*(t+1)^3) := by
  field_simp [ht] at R
  field_simp [hz]
  linear_combination R

theorem unit_of_sum {u v : ℚ} (h : u+v=1+u*v) : u=1 ∨ v=1 := by
  have H : (u-1)*(v-1)=0 := by linear_combination -h
  exact (mul_eq_zero.mp H).imp sub_eq_zero.mp sub_eq_zero.mp

theorem spare_resultant {Y p q s t : ℚ} (h : Y^2+p*Y+q=0) (j : Y^2+s*Y+t=0) :
    (q-t)^2-p*(q-t)*(p-s)+q*(p-s)^2=0 := by
  linear_combination (p-s)^2*h + ((q-t)-(p-s)*(Y+p))*(h-j)

def quartic {K : Type*} [CommRing K] (X Y Z : K) : K :=
  -X^4 - 2*X^3*Y + 3*X^3*Z - X^2*Y^2 + 4*X^2*Y*Z - X^2*Z^2 - 2*X*Y^2*Z + 14*X*Y*Z^2 + 12*X*Z^3 + 3*Y^3*Z + 8*Y^2*Z^2 - 10*Y*Z^3 - 7*Z^4

theorem base_bitangent {K : Type*} [CommRing K] (X Y : K) :
    quartic X Y 0 = -(X*(X+Y))^2 := by unfold quartic; ring

theorem tangent_11_0 {K : Type*} [CommRing K] (hp : (11:K)=0) (X Z : K) :
    quartic X (X + 9*Z) Z = -4*(X^2 - 2*X*Z + 5*Z^2)^2 := by
  unfold quartic
  linear_combination (-4*X^3*Z + 7*X^2*Z^2 + 69*X*Z^3 + 258*Z^4) * hp

theorem tangent_11_1 {K : Type*} [CommRing K] (hp : (11:K)=0) (X Z : K) :
    quartic X (4*X + 7*Z) Z = -3*(X^2 + 2*X*Z + 5*Z^2)^2 := by
  unfold quartic
  linear_combination (-2*X^4 + 11*X^3*Z + 100*X^2*Z^2 + 204*X*Z^3 + 129*Z^4) * hp

theorem tangent_19_2 {K : Type*} [CommRing K] (hp : (19:K)=0) (X Z : K) :
    quartic X (11*Z) Z = -(X^2 + Z^2)^2 := by
  unfold quartic
  linear_combination (-X^3*Z - 4*X^2*Z^2 - 4*X*Z^3 + 255*Z^4) * hp

theorem tangent_43_3 {K : Type*} [CommRing K] (hp : (43:K)=0) (X Z : K) :
    quartic X (23*X + 16*Z) Z = 26*(X^2 + 22*X*Z + 29*Z^2)^2 := by
  unfold quartic
  linear_combination (-14*X^4 + 782*X^3*Z + 1511*X^2*Z^2 + 586*X*Z^3 - 179*Z^4) * hp

/-- Scale the spare coordinate in the regular-quintuple equation. -/
theorem scaled_fifth {a x e f g k : ℚ}
    (H : (x*(1-k)+e)^2=4*(1+f+k+x*(e+g))) :
    ((a*x)*(1-k)+a*e)^2 = 4*(a^2*(1+f+k)+(a*x)*(a*e+a*g)) := by
  linear_combination a^2*H

theorem elliptic_coordinates {x y : ℚ} (h : x-2≠0)
    (H : y^2=(x-2)*(x^3-3*x-29)) :
    let t := -3/(x-2)
    (y/(x-2)^2)^2=t^3+t^2-2*t+1 := by
  dsimp only
  field_simp [h]
  linear_combination H

end FourOmissions
