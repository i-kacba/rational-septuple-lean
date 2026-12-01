import Disproof.MirrorConics

namespace MirrorCompact

def first (L v : ℚ) := L^2+4*L*v^2+4*L*v+4*v^4-8*v^3+4*v^2
def second (L v : ℚ) := L^2+4*L*v^2-2*L*v+4*v^4-8*v^3+v^2
def third (L v : ℚ) := L^4-6*L^3*v+13*L^2*v^2+4*L*v^4-12*L*v^3+4*v^6-8*v^5+4*v^4

theorem real_guard {L v : ℚ} (hl : 0 < L) (hv : 0 < v) : first L v ≠ 0 := by
  unfold first
  nlinarith [sq_nonneg (L+2*v*(v-1)),mul_pos hl hv]

theorem signed_second (L b : ℚ) :
    second L (b^2) = (L-b^2*(1+2*b-2*b^2))*(L-b^2*(1-2*b-2*b^2)) := by
  unfold second; ring

/-- Two spoke squares on this conic give a point on the order-two rank-zero curve. -/
theorem signed_guard {s A B : ℚ} (hs : s ≠ 0) (ha : A^2=1+2*s-2*s^2)
    (hb : B^2=1+2*s+2*s^2)
    (rankZero : ∀ X Y : ℚ, Y^2=X^3+X^2+X → X=0) : False := by
  have hd : (B+A)*(B-A)=4*s^2 := by linear_combination hb-ha
  have h4 : 4*s^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hs)
  have hBA : B+A ≠ 0 := by intro h; rw [h,zero_mul] at hd; exact h4 hd.symm
  let k := (B+A)/(2*s)
  let m := (B-A)/(2*s)
  have hk : k ≠ 0 := div_ne_zero hBA (mul_ne_zero (by norm_num) hs)
  have hm : k*m=1 := by dsimp [k,m]; field_simp [hs]; linear_combination hd
  have eq : k^2+m^2+1=(1+1/s)^2 := by
    dsimp [k,m]; field_simp [hs]; linear_combination 2*ha+2*hb
  have he : (k^2*(1+1/s))^2 = (k^2)^3+(k^2)^2+k^2 := by
    rw [mul_pow,←eq]
    linear_combination k^2*(k*m+1)*hm
  exact (pow_ne_zero 2 hk) (rankZero _ _ he)

theorem second_guard {L v b c r : ℚ} (hv : 0 < v) (hb : v=b^2)
    (hL : L=r^2) (h1 : 1-L=c^2) (hl1 : L≠1)
    (rankZero : ∀ X Y : ℚ, Y^2=X^3+X^2+X → X=0) : second L v ≠ 0 := by
  intro h; rw [hb,signed_second,mul_eq_zero] at h
  have go (s : ℚ) (hs : v=s^2) (he : L=s^2*(1+2*s-2*s^2)) : False := by
    have sn : s ≠ 0 := by intro hz; rw [hz] at hs; linarith
    have s1 : s ≠ 1 := by intro hz; rw [hz] at he; apply hl1; linarith
    apply signed_guard sn (A := r/s) (B := c/(s-1)) _ _ rankZero
    · field_simp [sn]; linear_combination hL.symm+he
    · field_simp [sub_ne_zero.mpr s1]; linear_combination -h1-he
  rcases h with h | h
  · exact go b hb (by linarith)
  · apply go (-b) (by rw [hb]; ring); linear_combination h

theorem third_guard {L v b c : ℚ} (hv : 0 < v) (hb : 0 < b) (hL : L=b^2*v)
    (h1 : 1-L=c^2) (hl1 : L ≠ 1) : third L v ≠ 0 := by
  intro h
  let D := 2-b^2
  have hd : (2*v-D)^2=b^2*D^3 := by
    have hz : v^4*((2*v-D)^2-b^2*D^3)=0 := by
      unfold third at h; rw [hL] at h; dsimp [D]; linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 4 (ne_of_gt hv)))
  have d0 : D ≠ 0 := by intro hz; rw [hz] at hd; nlinarith [sq_pos_of_pos hv]
  let e := (2*v-D)/(b*D)
  have he : e^2=D := by dsimp [e]; field_simp [ne_of_gt hb,d0]; linear_combination hd
  have hve : v=D*((1+b*e)/2) := by dsimp [e]; field_simp [ne_of_gt hb,d0]; ring
  let s := (b+e)/2
  let t := (b-e)/2
  have hst : s^2+t^2=1 := by dsimp [s,t,D] at *; linear_combination he/2
  have hs : s^2=(1+b*e)/2 := by dsimp [s,D] at *; linear_combination he/4
  have H : L=(2*s^2-1)^2*s^2 := by
    rw [hL,hve,←he,←hs]; have e' : b*e=2*s^2-1 := by linarith
    linear_combination s^2*(b*e+(2*s^2-1))*e'
  have sn : s ≠ 0 := by intro hz; rw [←hs,hz] at hve; linarith
  have tn : t ≠ 0 := by
    intro hz; have hs1 : s^2=1 := by rw [hz] at hst; linear_combination hst
    apply hl1; rw [H,hs1]; norm_num
  have J : c^2=t^2*(1+4*s^4) := by
    rw [←h1,H]; linear_combination -(1+4*s^4)*hst
  apply MirrorConics.fourth_plus_four (k := 1/s) (Y := (c/t)/s^2) (one_div_ne_zero sn)
  field_simp [sn,tn]; linear_combination J

theorem parametrizations (s : ℚ) :
    first (-2*s^2*(s+1)^2) (s^2)=0 ∧
    second (s^2*(1+2*s-2*s^2)) (s^2)=0 ∧
    third (2*s^2*(s+1)^2/(1+s^2)^3) (s^2*(s+1)^2/(1+s^2)^2)=0 := by
  have h : 1+s^2 ≠ 0 := by positivity
  unfold first second third
  refine ⟨by ring,by ring,?_⟩
  field_simp [h]; ring

end MirrorCompact
