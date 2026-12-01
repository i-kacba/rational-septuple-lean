import Disproof.DescentHeight
import Disproof.DescentSmall

/-! Explicit preimages under the two degree-two isogenies, followed by height descent. -/
namespace DescentIsogeny

open DescentHeight (dbl)
open DescentSmall (Good)
open Elliptic66Height (H)

def Curve (A B x y : ℚ) := y^2=x*(x^2+A*x+B)
def Class (d x : ℚ) := ∃ r : ℚ, x=d*r^2

theorem image {A B x y : ℚ} (h : Curve A B x y) (hx : x≠0) :
    Curve (-2*A) (A^2-4*B) ((x^2+A*x+B)/x) (y*(x^2-B)/x^2) := by
  unfold Curve at *
  field_simp
  linear_combination (x^2-B)^2*h

private theorem invert {A B x y : ℚ} (h : Curve A B x y) (hx : x≠0) :
    Curve A B (B/x) (B*y/x^2) := by
  unfold Curve at *; field_simp; linear_combination B^2*h

private theorem lift {A B t e : ℚ} (hB : B≠0) (ht : t≠0)
    (h : (t^2)^2-2*A*t^2+(A^2-4*B)=4*e^2*t^2) :
    ∃ w z : ℚ, w≠0 ∧ Curve A B w z ∧ 4*w*(w^2+A*w+B)≠0 ∧ dbl A B w=e^2 := by
  let w := (-A+t^2+2*e*t)/2
  have L : w^2+A*w+B=t^2*w := by dsimp [w]; linear_combination -h/4
  have hw : w≠0 := by intro H; apply hB; simpa [H] using L
  have M : w^2-B=2*e*t*w := by dsimp [w]; linear_combination h/4
  refine ⟨w,t*w,hw,?_,?_,?_⟩
  · unfold Curve; rw [L]; ring
  · rw [L]; positivity
  · unfold dbl; rw [L,M]; field_simp; ring

def Predecessor (A B x : ℚ) := ∃ w z : ℚ, w≠0 ∧ Curve A B w z ∧
  4*w*(w^2+A*w+B)≠0 ∧ (dbl A B w=x ∨ dbl A B w=B/x)

private theorem dual {A B e k : ℚ} (disc : A^2-4*B≠0) (he : e≠0) (h : Curve A B (e^2) k) :
    ∃ v, v≠0 ∧ v^2-2*A*v+(A^2-4*B)=4*e^2*v ∧ Curve (-2*A) (A^2-4*B) v (2*e*v) := by
  let v := 2*e^2+A+2*k/e
  have E : v^2-2*A*v+(A^2-4*B)=4*e^2*v := by
    dsimp [v]; unfold Curve at h; field_simp; linear_combination 4*h
  refine ⟨v,fun z => disc (by simpa [z] using E), E,?_⟩
  unfold Curve; linear_combination -v*E

theorem two_classes {A B x y : ℚ} (hB : B≠0) (disc : A^2-4*B≠0) (hx : x≠0)
    (h : Curve A B x y) (one : IsSquare x ∨ IsSquare (B/x))
    (two : ∀ v k, v≠0 → Curve (-2*A) (A^2-4*B) v k →
        IsSquare v ∨ IsSquare ((A^2-4*B)/v)) : Predecessor A B x := by
  obtain ⟨u,j,hu,uj,eq⟩ : ∃ u j, u≠0 ∧ Curve A B u j ∧ IsSquare u ∧ (u=x ∨ u=B/x) := by
    rcases one with a|a
    · exact ⟨x,y,hx,h,a,.inl rfl⟩
    · exact ⟨B/x,B*y/x^2,div_ne_zero hB hx,invert h hx,a,.inr rfl⟩
  obtain ⟨⟨e,he⟩,or⟩ := eq
  rw [← pow_two] at he; subst u
  have en : e≠0 := by intro z; simp_all
  obtain ⟨v,hv,E,V⟩ := dual disc en uj
  obtain ⟨t,ht,T⟩ : ∃ t : ℚ, t≠0 ∧ (t^2)^2-2*A*t^2+(A^2-4*B)=4*e^2*t^2 := by
    rcases two v _ hv V with ⟨t,eq⟩|⟨t,eq⟩ <;> rw [← pow_two] at eq
    · exact ⟨t,fun z => hv (by simp [eq,z]),eq ▸ E⟩
    · refine ⟨t,fun z => (div_ne_zero disc hv) (by simp [eq,z]),?_⟩
      rw [← eq]; field_simp; linear_combination E
  obtain ⟨w,z,hw,wz,wn,d⟩ := lift hB ht T
  exact ⟨w,z,hw,wz,wn,d.symm ▸ or⟩

private theorem translate_dual {A b e v r s : ℚ} (he : e≠0) (hv : v≠0) (hb : b≠0)
    (rdef : r+s=2*A) (rs : (r-s)^2=16*b^2) (hr : r≠0)
    (h : (v-r)*(v-s)=4*e^2*v) (cls : Class r v) :
    ∃ t : ℚ, t≠0 ∧ (t^2-r)*(t^2-s)=4*(b/e)^2*t^2 := by
  obtain ⟨j,hj⟩ := cls
  have jr : j≠0 := by intro z; simp_all
  have n : v-r≠0 := by intro z; rw [z,zero_mul] at h; exact (by positivity : 4*e^2*v≠0) h.symm
  let V := r*(v-s)/(v-r)
  have vs : V=(2*e*r*j/(v-r))^2 := by
    dsimp [V]; field_simp; linear_combination h+4*e^2*hj
  refine ⟨2*e*r*j/(v-r),by dsimp; positivity,?_⟩
  rw [← vs]; dsimp [V]; field_simp
  linear_combination v*e^2*rs-4*b^2*h

/-- For B=b² the dual has two additional rational roots. Translation by either
of their two-torsion points switches the final doubling abscissa to B/x. -/
theorem split_dual {A b x y : ℚ} (hb : b≠0) (disc : A^2-4*b^2≠0) (hx : x≠0)
    (h : Curve A (b^2) x y) (one : IsSquare x)
    (two : ∀ v k, v≠0 → Curve (-2*A) (A^2-4*b^2) v k →
        (IsSquare v ∨ IsSquare ((A^2-4*b^2)/v)) ∨ Class (A+2*b) v ∨ Class (A-2*b) v) :
    Predecessor A (b^2) x := by
  obtain ⟨e,he⟩ := one; rw [← pow_two] at he; subst x
  have en : e≠0 := by intro z; simp_all
  obtain ⟨v,hv,E,V⟩ := dual disc en h
  have prod : (v-(A+2*b))*(v-(A-2*b))=4*e^2*v := by linear_combination E
  obtain ⟨t,j,ht,T,eq⟩ : ∃ t j : ℚ, t≠0 ∧
      (t^2)^2-2*A*t^2+(A^2-4*b^2)=4*j^2*t^2 ∧ (j^2=e^2 ∨ j^2=b^2/e^2) := by
    rcases two v _ hv V with (⟨t,eq⟩|⟨t,eq⟩)|c|c
    · rw [← pow_two] at eq; exact ⟨t,e,fun z => hv (by simp [eq,z]),eq ▸ E,.inl rfl⟩
    · rw [← pow_two] at eq
      refine ⟨t,e,fun z => (div_ne_zero disc hv) (by simp [eq,z]),?_,.inl rfl⟩
      rw [← eq]; field_simp; linear_combination E
    · have nr : A+2*b≠0 := by intro z; apply disc; linear_combination (A-2*b)*z
      obtain ⟨t,tn,te⟩ := translate_dual (A:=A) en hv hb (by ring) (by ring) nr prod c
      exact ⟨t,b/e,tn,by linear_combination te,.inr (div_pow ..)⟩
    · have nr : A-2*b≠0 := by intro z; apply disc; linear_combination (A+2*b)*z
      rw [mul_comm (v-(A+2*b))] at prod
      obtain ⟨t,tn,te⟩ := translate_dual (A:=A) en hv hb (by ring) (by ring) nr prod c
      exact ⟨t,b/e,tn,by linear_combination te,.inr (div_pow ..)⟩
  obtain ⟨w,z,hw,wz,wn,d⟩ := lift (pow_ne_zero _ hb) ht T
  exact ⟨w,z,hw,wz,wn,d.symm ▸ eq⟩

/-- A finite abscissa set stable under reverse doubling and torsion translation
exhausts the curve once the two height inequalities and finite table hold. -/
theorem exhaust (A B : ℤ) (xs : List ℤ) (K R : ℕ) (hB : B≠0)
    (size : K*max 1 B.natAbs < ((R+1)^2)^3)
    (table : DescentSmall.table A B xs R = true)
    (height : ∀ w : ℚ, 4*w*(w^2+A*w+B)≠0 → (H w)^4≤K*H (dbl A B w))
    (pre : ∀ x y, x≠0 → Curve A B x y → Predecessor A B x)
    (stable : ∀ w∈xs, ∀ x : ℚ, x≠0 → (dbl A B w=x ∨ dbl A B w=B/x) → Good xs x) :
    ∀ x y : ℚ, x≠0 → Curve A B x y → Good xs x := by
  intro x y hx hy
  induction n : H x using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    obtain ⟨w,z,hw,wz,wn,eq⟩ := pre x y hx hy
    have wh := height w wn
    have D : H (dbl A B w) ≤ max 1 B.natAbs*H x := by
      rcases eq with e|e
      · rw [e]; exact le_mul_of_one_le_left (Nat.zero_le _) (le_max_left ..)
      · rw [e]
        simpa using DescentHeight.mobius 0 B 1 0 x (C:=max 1 B.natAbs)
          (by simp) (by simp) (by simpa)
    have W : Good xs w := by
      by_cases small : H w < (R+1)^2
      · exact DescentSmall.bounded hB table hw wz small
      · have shr : H w < H x := by
          by_contra! h
          have L := size.trans_le (Nat.pow_le_pow_left (le_of_not_gt small) 3)
          have M := Nat.mul_lt_mul_of_pos_right L (by have := w.den_pos; have := le_max_right w.num.natAbs w.den; unfold H; omega : 0 < H w)
          have U := Nat.mul_le_mul_left K D
          have U' := Nat.mul_le_mul_left (K*max 1 B.natAbs) h
          nlinarith only [M,U,U',wh]
        exact ih (H w) (n ▸ shr) w z hw wz rfl
    obtain ⟨j,hj,e⟩ := W; subst w
    exact stable j hj x hx eq

end DescentIsogeny
