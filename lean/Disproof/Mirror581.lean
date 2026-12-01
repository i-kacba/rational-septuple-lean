import Mathlib

namespace Mirror581

def sextic (k : ℚ) := -(k^2-2*k-1)*(2*k^4-k^2+2*k-1)
def A (n d : ℚ) := 2*n^2*(n^2+d^2)
def B (n d : ℚ) := 2*n^2*(n^2+2*n*d-d^2)
def C (n d : ℚ) := (n^2-d^2)*(3*n^2-d^2)
def form (n d r : ℚ) := (A n d)^2*r^2-(B n d)^2*r+(C n d)^2

theorem discriminants (k : ℚ) :
    (B k 1)^2-2*A k 1*C k 1 = 4*k^2*sextic k ∧
    (B k 1)^2+2*A k 1*C k 1 = 4*k^2*(2*k^3+k^2-1)^2 := by
  unfold A B C sextic; constructor <;> ring

theorem descent (n d b : ℚ) (hn : n ≠ 0 ∨ d ≠ 0) (hb : b ≠ 0)
    (h : form n d (b^2) = 0)
    (chabauty : ∀ k Y : ℚ, Y^2=sextic k → k=1 ∨ k= -1) :
    b^2=1 := by
  have hd : d ≠ 0 := by
    intro hz; subst d
    have hn' := hn.resolve_right (by simp)
    have hh : n^8*(4*(b^2-1/2)^2+8)=0 := by
      unfold form A B C at h; linear_combination h
    exact (ne_of_gt (by positivity)) ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hn'))
  let k := n/d
  have hk : form k 1 (b^2)=0 := by
    dsimp [k]; unfold form A B C at *; field_simp [hd]; linear_combination h
  have hk0 : k ≠ 0 := by intro hz; rw [hz] at hk; norm_num [form,A,B,C] at hk
  let Y := (A k 1*b^2-C k 1)/(2*k*b)
  have hy : Y^2=sextic k := by
    dsimp [Y]; field_simp [hb,hk0]
    unfold form at hk
    linear_combination hk + b^2*(discriminants k).1
  have h1 : b^2*(b^2-1)=0 := by
    rcases chabauty k Y hy with h | h <;> rw [h] at hk <;>
      unfold form A B C at hk <;> linear_combination hk/16
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hb))

theorem irrational_weierstrass (k : ℚ) : k^2-2*k-1≠0 := by
  intro h
  have hq : (k-1)^2=2 := by linear_combination h
  have hr : ((k-1 : ℚ) : ℝ)^2=2 := by exact_mod_cast hq
  have hs : Real.sqrt 2 = |((k-1 : ℚ) : ℝ)| := by rw [← hr,Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two.ne_rat |k-1| (by simpa using hs)

theorem residue_disks : ∀ k Y : ZMod 7, Y^2= -(k^2-2*k-1)*(2*k^4-k^2+2*k-1) →
    (k=1 ∧ (Y=2 ∨ Y=5)) ∨ (k=6 ∧ (Y=2 ∨ Y=5)) ∨
    (k=4 ∧ Y=0) ∨ (k=5 ∧ Y=0) := by decide

end Mirror581
