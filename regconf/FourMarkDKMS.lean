import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FourMarkDKMS

def adjacent (s q m d e : ℚ) : ℚ :=
  (s+d+e-m*d*e)^2 - 4*(1+q+(s+m)*(d+e)+(1+q)*d*e)

def flex (s q m : ℚ) : ℚ :=
  4*m^2*q-m^2*s^2+12*m^2+6*m*s+4*q+3

def A (m d : ℚ) : ℚ := (1-m*d)^2
def B (s q m d : ℚ) : ℚ := 2*(1-m*d)*(s+d)-4*(s+m+(1+q)*d)
def C (s q m d : ℚ) : ℚ := (s+d)^2-4*(1+q+(s+m)*d)

theorem adjacent_quadratic (s q m d e : ℚ) :
    adjacent s q m d e = A m d*e^2+B s q m d*e+C s q m d := by
  unfold adjacent A B C
  ring

theorem positive_match (x y : ℚ) (hx : 0 < 1+x) (hy : 0 < 1+y)
    (hp : x*y=1) : 0 < x := by
  have hxy : 0 < x*y := by rw [hp]; norm_num
  rcases (mul_pos_iff.mp hxy) with h | h
  · exact h.1
  have hyneg : 0 < -y := by linarith [h.2]
  have H := mul_pos hx hyneg
  nlinarith

theorem ordinary_leading (a b c d e f : ℚ) (hne : e ≠ f)
    (hab : 0 < 1+a*b) (hac : 0 < 1+a*c) (had : 0 < 1+a*d)
    (hbc : 0 < 1+b*c) (hbd : 0 < 1+b*d) (hcd : 0 < 1+c*d)
    (he : adjacent (a+b+c) (a*b+a*c+b*c) (a*b*c) d e=0)
    (hf : adjacent (a+b+c) (a*b+a*c+b*c) (a*b*c) d f=0) :
    A (a*b*c) d ≠ 0 := by
  intro hn
  have ha : 1-a*b*c*d=0 := by
    change (1-a*b*c*d)^2=0 at hn
    rw [pow_two] at hn
    exact (mul_eq_zero.mp hn).elim id id
  have prod : a*b*c*d=1 := by linarith
  have abcd : (a*b)*(c*d)=1 := by linear_combination prod
  have acbd : (a*c)*(b*d)=1 := by linear_combination prod
  have adbc : (a*d)*(b*c)=1 := by linear_combination prod
  have p := positive_match (a*b) (c*d) hab hcd abcd
  have q := positive_match (a*c) (b*d) hac hbd acbd
  have r := positive_match (b*c) (a*d) hbc had (by rw [mul_comm]; exact adbc)
  have pa := positive_match (a*d) (b*c) had hbc adbc
  have pb := positive_match (b*d) (a*c) hbd hac (by rw [mul_comm]; exact acbd)
  have pc := positive_match (c*d) (a*b) hcd hab (by rw [mul_comm]; exact abcd)
  rw [adjacent_quadratic,hn,zero_mul,zero_add] at he hf
  have hm : B (a+b+c) (a*b+a*c+b*c) (a*b*c) d*(e-f)=0 := by
    linear_combination he-hf
  have hB := (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hne)
  unfold B at hB
  change 1-(a*b*c)*d=0 at ha
  rw [ha] at hB
  have hh : (a+b+c+a*b*c+(1+(a*b+a*c+b*c))*d)*d=0 := by
    linear_combination (-d/4)*hB
  have hq : 0 ≤ 1+(a*b+a*c+b*c) := by linarith
  nlinarith [mul_nonneg hq (sq_nonneg d)]

theorem star_flex (s q m d e f : ℚ) (hd : A m d ≠ 0)
    (hde : adjacent s q m d e = 0) (hdf : adjacent s q m d f = 0)
    (hef : adjacent s q m e f = 0) (hefne : e ≠ f)
    (hdene : d ≠ e) (hdfne : d ≠ f) : flex s q m = 0 := by
  let a := A m d
  let b := B s q m d
  let c := C s q m d
  have e0 : a*e^2+b*e+c=0 := by
    rw [adjacent_quadratic] at hde
    exact hde
  have f0 : a*f^2+b*f+c=0 := by
    rw [adjacent_quadratic] at hdf
    exact hdf
  have hsum : a*(e+f) = -b := by
    have h : (e-f)*(a*(e+f)+b)=0 := by linear_combination e0-f0
    have z := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hefne)
    linear_combination z
  have hprod : a*(e*f) = c := by linear_combination e*hsum-e0
  have hnon : adjacent s q m d d ≠ 0 := by
    intro H
    have E : adjacent s q m d d = a*(d-e)*(d-f) := by
      rw [adjacent_quadratic]
      change a*d^2+b*d+c = a*(d-e)*(d-f)
      linear_combination d*hsum-hprod
    rw [E] at H
    exact mul_ne_zero (mul_ne_zero hd (sub_ne_zero.mpr hdene)) (sub_ne_zero.mpr hdfne) H
  have F : a^2*adjacent s q m e f =
      (a*s-b-m*c)^2-4*a*(a*(1+q)-(s+m)*b+(1+q)*c) := by
    unfold adjacent
    calc
      _ = (a*s+a*(e+f)-m*(a*(e*f)))^2-
          4*a*(a*(1+q)+(s+m)*(a*(e+f))+(1+q)*(a*(e*f))) := by ring
      _ = _ := by rw [hsum,hprod]; ring
  have G : (a*s-b-m*c)^2-4*a*(a*(1+q)-(s+m)*b+(1+q)*c)
      = -flex s q m*adjacent s q m d d := by
    dsimp [a,b,c,A,B,C,flex,adjacent]
    ring
  rw [hef,mul_zero,G] at F
  exact neg_eq_zero.mp ((mul_eq_zero.mp F.symm).resolve_right hnon)

theorem reciprocal_flex (a b c : ℚ) :
    let X := 1+a*b
    let Y := 1+a*c
    let Z := 1+b*c
    (X*Y+X*Z+Y*Z)^2-4*X*Y*Z*(X+Y+Z) =
      -flex (a+b+c) (a*b+a*c+b*c) (a*b*c) := by
  dsimp [flex]
  ring

theorem reciprocal_line (u v w : ℚ) :
    (u^2+v^2+w^2)^2-4*(u^2*v^2+u^2*w^2+v^2*w^2) =
      (u+v+w)*(u+v-w)*(u-v+w)*(u-v-w) := by
  ring

def scaled_adjacent (S D T d e : ℚ) : ℚ :=
  (S+d+e-d*e)^2 - 4*(D*T+(S+D)*(d+e)+T*d*e)

theorem exterior_vieta_sum (S D T d e f : ℚ) (hne : e ≠ f)
    (he : scaled_adjacent S D T d e=0)
    (hf : scaled_adjacent S D T d f=0) :
    (1-d)^2*(e+f) + 2*(1-d)*(S+d)-4*(S+D+T*d)=0 := by
  have h : (e-f)*((1-d)^2*(e+f)+2*(1-d)*(S+d)-4*(S+D+T*d))=0 := by
    unfold scaled_adjacent at he hf
    linear_combination he-hf
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

theorem exterior_symmetric (S D T d e f : ℚ)
    (hde : scaled_adjacent S D T d e=0)
    (hdf : scaled_adjacent S D T d f=0)
    (hef : scaled_adjacent S D T e f=0)
    (h₁ : d ≠ e) (h₂ : d ≠ f) (h₃ : e ≠ f) :
    (1-d)*(1-e)*(1-f) = 4*(S+T+D) ∧
      (1-d)*(1-e)+(1-d)*(1-f)+(1-e)*(1-f) = 2*(1+S+2*T) := by
  have hed : scaled_adjacent S D T e d=0 := by
    unfold scaled_adjacent at hde ⊢
    linear_combination hde
  have a := exterior_vieta_sum S D T d e f h₃ hde hdf
  have b := exterior_vieta_sum S D T e d f h₂ hed hef
  let Z := 2*(d+e+f)-1+2*S+4*T-(d*e+d*f+e*f)
  let W := -(d+e+f)+2*S+4*D+d*e*f
  have H : Z*d+W=0 := by
    dsimp [Z,W]
    linear_combination -a
  have I : Z*e+W=0 := by
    dsimp [Z,W]
    linear_combination -b
  have hzero : (d-e)*Z=0 := by linear_combination H-I
  have hZ := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr h₁)
  have hW : W=0 := by simpa [hZ] using H
  dsimp [Z,W] at hZ hW
  constructor
  · linear_combination -hZ-hW
  · linear_combination -hZ

end FourMarkDKMS
