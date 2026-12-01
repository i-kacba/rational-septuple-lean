import Mathlib

/-! The direct genus-two base of the shared 596 (16,8) model, in regconf's coordinate s.
The finite list below records points already found, without an exhaustiveness assumption. -/
namespace Base596Fibres

def H (s : ℚ) := s^6+32*s^5+456*s^4+3648*s^3+16976*s^2+42496*s+44032
def A (s : ℚ) := (s+2)^4
def B (s : ℚ) := -4*(s^4+20*s^3+166*s^2+616*s+840)
def C (s : ℚ) := 16*((s+4)^2+1)
def rel (s R : ℚ) := A s*R^2+B s*R+C s
def ordinate (s R : ℚ) := (2*A s*R+B s)/(4*(s+4))
def liftR (s Y : ℚ) := (-B s+4*(s+4)*Y)/(2*A s)

theorem shifted_model (s : ℚ) : H s = (s+4)^6+8*(s+4)^5+56*(s+4)^4+192*(s+4)^3+336*(s+4)^2-128*(s+4)+256 := by
  unfold H; ring

theorem physical_rel (r t : ℚ) : rel (t-4) (r^2) =
    (t-2)^4*r^4-4*(t^4+4*t^3+22*t^2-8*t+8)*r^2+16*(t^2+1) := by
  unfold rel A B C; ring

theorem discriminant (s R : ℚ) :
    (2*A s*R+B s)^2-(4*(s+4))^2*H s = 4*A s*rel s R := by
  unfold rel A B C H; ring

theorem to_base {s R : ℚ} (h : rel s R=0) (hs : s+4≠0) : (ordinate s R)^2=H s := by
  have e := discriminant s R
  rw [h,mul_zero] at e
  unfold ordinate; field_simp; linear_combination e

theorem from_base {s Y : ℚ} (h : Y^2=H s) (hs : A s≠0) : rel s (liftR s Y)=0 := by
  have e := discriminant s (liftR s Y)
  have v : 2*A s*liftR s Y+B s=4*(s+4)*Y := by unfold liftR; field_simp; ring
  rw [v,mul_pow,h,sub_self] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (by norm_num) hs)

theorem inverse {s R : ℚ} (ha : A s≠0) (hs : s+4≠0) : liftR s (ordinate s R)=R := by
  unfold liftR ordinate; field_simp; ring

/-- A projective pair for R with a nonzero numerator on the entire finite rational base. -/
def projDen (s Y : ℚ) := -B s-4*(s+4)*Y

theorem projective_lift {s Y : ℚ} (h : Y^2=H s) :
    2*C s≠0 ∧ A s*(2*C s)^2+B s*(2*C s)*projDen s Y+C s*(projDen s Y)^2=0 ∧
    2*A s*(2*C s)=(-B s+4*(s+4)*Y)*projDen s Y := by
  have hc : 0<C s := by unfold C; positivity
  have e := discriminant s 0
  simp only [mul_zero,zero_add,rel,zero_pow,add_zero] at e
  rw [← h] at e
  unfold projDen
  refine ⟨by positivity,?_,?_⟩
  · linear_combination -(C s)*e
  · linear_combination -e

theorem projective_pole_values :
    2*C (-2)=160 ∧ projDen (-2) (-64)=1024 ∧ projDen (-2) 64=0 := by
  norm_num [B,C,projDen]

/-- Rows are (s, positive ordinate, R at minus, R at plus). -/
def samples : Fin 5 → ℚ × ℚ × ℚ × ℚ :=
  ![(-38/3,13504/27,45/32,137/2048), (-8,64,1,17/81), (-6,32,5/4,1/4),
    (-4,16,1,1), (-14/5,4064/125,1/4,1525/4)]

theorem sample_fibres : ∀ i : Fin 5, let (s,Y,lo,hi) := samples i
    A s≠0 ∧ Y^2=H s ∧ liftR s (-Y)=lo ∧ liftR s Y=hi ∧ rel s lo=0 ∧ rel s hi=0 ∧
    (IsSquare lo ↔ lo=1 ∨ lo=1/4) ∧ (IsSquare hi ↔ hi=1 ∨ hi=1/4) := by
  intro i; fin_cases i <;> norm_num [samples,liftR,rel,A,B,C,H]

theorem pole_fibre (n d : ℚ) : A (-2)*n^2+B (-2)*n*d+C (-2)*d^2=0 ↔
    d=0 ∨ 32*n=5*d := by
  have h : A (-2)*n^2+B (-2)*n*d+C (-2)*d^2 = (-16*d)*(32*n-5*d) := by
    unfold A B C; ring
  rw [h,mul_eq_zero]; constructor
  · rintro (a|a)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl|a)
    · norm_num
    · exact Or.inr (sub_eq_zero.mpr a)

theorem pole_ordinates : H (-2)=64^2 ∧ ordinate (-2) (5/32)= -64 ∧ ¬ IsSquare (5/32 : ℚ) ∧
    (∀ R : ℚ, 2*A (-2)*R+B (-2) ≠ 4*((-2)+4)*64) := by
  refine ⟨by norm_num [H],by norm_num [ordinate,A,B],by norm_num,?_⟩
  intro R; norm_num [A,B]

/-- Move to u=1/s, scaling the ordinate by u³. The displayed equation is the extension
of the affine inverse relation at u=0. -/
theorem infinity_chart (s R Y : ℚ) (hs : s≠0) (h : 2*A s*R+B s=4*(s+4)*Y) :
    let u := 1/s
    2*(1+2*u)^4*R-4*(1+20*u+166*u^2+616*u^3+840*u^4)=4*(1+4*u)*(Y*u^3) := by
  dsimp; field_simp; unfold A B at h; linear_combination h

theorem infinity_base (s Y : ℚ) (hs : s≠0) (h : Y^2=H s) :
    let u := 1/s
    (Y*u^3)^2 = 1+32*u+456*u^2+3648*u^3+16976*u^4+42496*u^5+44032*u^6 := by
  dsimp; field_simp; unfold H at h; linear_combination h

theorem infinity_limits {R V : ℚ} (h : 2*R-4=4*V) (hv : V^2=1) :
    (V= -1 ∧ R=0) ∨ (V=1 ∧ R=4) := by
  have e : (V+1)*(V-1)=0 := by linear_combination hv
  rcases mul_eq_zero.mp e with a|a
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- The guarded square fibres force entry zeros or collisions in the shared-pair chart.
The product identities use the original vertex labels x₂,…,x₆ with a=x₄. -/
theorem decoded_guards {r u a x₂ x₃ x₅ x₆ : ℚ} (ha : a≠0)
    (h₂ : x₂*a=(-2*r-1)/(r+1)^2) (h₃ : x₃*a=(2*r-1)/(r-1)^2)
    (h₅₆ : x₅*x₆=r^2-1) (h₆ : x₆*u=a*(r^2-1)) :
    (r=0 → x₂=x₃) ∧ (r^2=1 → x₅=0 ∨ x₆=0) ∧
    (r^2=1/4 → x₂=0 ∨ x₃=0) ∧ (r^2=4 → u=3 → x₆=a) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl; norm_num at h₂ h₃; exact mul_right_cancel₀ ha (h₂.trans h₃.symm)
  · intro h; exact mul_eq_zero.mp (by rw [h₅₆,h]; norm_num)
  · intro h
    have hh : (2*r-1)*(2*r+1)=0 := by linear_combination 4*h
    rcases mul_eq_zero.mp hh with hp|hm
    · right; apply (mul_eq_zero.mp _).resolve_right ha
      rw [h₃,hp,zero_div]
    · left; apply (mul_eq_zero.mp _).resolve_right ha
      have e : -2*r-1=0 := by linarith
      rw [h₂,e,zero_div]
  · intro h hu; rw [h,hu] at h₆; linarith

end Base596Fibres
