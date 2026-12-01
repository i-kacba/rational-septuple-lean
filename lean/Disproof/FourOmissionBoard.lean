import FourLocalGeometry
import Disproof.FourOmissions

namespace FourOmissionBoard

open FourOmissions (cut e₁ e₂ e₃)
open FourLocalGeometry (quad)

/-- Four regular quintuple omissions cannot have their four omitted entries regular.
The root hypotheses are precisely those supplied by FourOmissions.omit_entry. -/
theorem no_regular_four_leaves {a b c d t u : ℚ} (ht : t≠0) (hn : a*b*c*d≠0)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (H : ∀ x ∈ [a,b,c,d], cut (e₁ a b c d+u) (e₂ a b c d+u*e₁ a b c d+t)
      (t*e₃ a b c d+u*(a*b*c*d)) (t*(a*b*c*d)) x=0) (hq : quad a b c d=0) : False := by
  obtain ⟨s₁,s₂,s₃,s₄⟩ := FourOmissions.four_roots ht hn hab hac had hbc hbd hcd H
  have E : e₁ a b c d^2-4*(1+e₂ a b c d+a*b*c*d)=0 := by
    unfold e₁ e₂ FourLocalGeometry.quad at *; linear_combination hq
  rw [s₁,s₂,s₄] at E
  field_simp [ht] at E
  have alt : (t+1)^2*(3+4*t)=0 := by linear_combination E/4
  have N : 3+4*t≠0 := by intro he; rw [he] at s₄; exact hn (by simpa using s₄)
  have tz : t= -1 := by have := sq_eq_zero_iff.mp ((mul_eq_zero.mp alt).resolve_right N); linarith
  subst t
  norm_num at s₂ s₃ s₄
  have root (x : ℚ) (hx : x∈[a,b,c,d]) : x^2-u*x-1=0 := by
    have I : (x-a)*(x-b)*(x-c)*(x-d) =
        x^4-e₁ a b c d*x^3+e₂ a b c d*x^2-e₃ a b c d*x+a*b*c*d := by unfold e₁ e₂ e₃; ring
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    have Z : (x-a)*(x-b)*(x-c)*(x-d)=0 := by rcases hx with rfl|rfl|rfl|rfl <;> simp
    rw [I,s₁,s₂,s₃,s₄] at Z
    exact sq_eq_zero_iff.mp (by linear_combination Z : (x^2-u*x-1)^2=0)
  have div (v : ℚ) (hv : v∈[a,b,c,d]) (hne : a≠v) : a+v-u=0 :=
    (mul_eq_zero.mp (show (a-v)*(a+v-u)=0 by linear_combination root a (by simp)-root v hv)).resolve_left
      (sub_ne_zero.mpr hne)
  exact hbc (by linarith only [div b (by simp) hab,div c (by simp) hac])

end FourOmissionBoard
