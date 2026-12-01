import Disproof.FourOmissionBoard

/-! A zero pair cannot consist of the deletion center and a common entry
of four regular quintuple omissions. The obstruction uses the real place. -/
namespace FourOmissionZero

open FourOmissions (cut e₁ e₂ e₃)

private theorem at_anchor {p q a b c d : ℚ} (ht : p*q≠0)
    (A : e₁ a b c d=2*(p+q)) (B : e₂ a b c d=(p+q)^2-12-4*(p*q)-6/(p*q))
    (C : e₃ a b c d=(p+q)*(6*(p*q)+4)/(p*q)^2)
    (D : a*b*c*d= -(3+4*(p*q))/(p*q)^2) :
    (p*q)^2*((p-a)*(p-b)*(p-c)*(p-d)) =
      -(1+p*q)^3*(4*p^2-p*q+3) := by
  have E : (p-a)*(p-b)*(p-c)*(p-d) =
      p^4-e₁ a b c d*p^3+e₂ a b c d*p^2-e₃ a b c d*p+a*b*c*d := by
    unfold e₁ e₂ e₃; ring
  rw [E,A,B,C,D]
  have hp : p≠0 := by intro h; simp [h] at ht
  have hq : q≠0 := by intro h; simp [h] at ht
  field_simp [hp,hq]
  <;> ring

/-- If h*p=-1, four regular quintuples on the other six cannot all contain p and q.
The four omitted values are a,b,c,d, with roots supplied by FourOmissions.omit_entry. -/
theorem no_zero_common_anchor {h p q a b c d : ℚ} (z : h*p = -1) (hq : h≠q)
    (ht : p*q≠0) (hn : a*b*c*d≠0) (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) (bond : 0≤1+p*q)
    (outside : ∀ x∈[q,a,b,c,d], 0≤1+h*x)
    (H : ∀ x ∈ [a,b,c,d], cut (e₁ a b c d+(p+q)) (e₂ a b c d+(p+q)*e₁ a b c d+p*q)
      ((p*q)*e₃ a b c d+(p+q)*(a*b*c*d)) ((p*q)*(a*b*c*d)) x=0) : False := by
  obtain ⟨A,B,C,D⟩ := FourOmissions.four_roots ht hn hab hac had hbc hbd hcd H
  have ev := at_anchor ht A B C D
  have hp : p≠0 := by intro hp; simp [hp] at ht
  have nz : 1+p*q≠0 := by
    intro N
    exact (mul_ne_zero hp (sub_ne_zero.mpr hq)) (by linear_combination z-N : p*(h-q)=0)
  have interval (x : ℚ) (hx : x∈[q,a,b,c,d]) : 0≤p*(p-x) := by
    have I : p*(p-x)=p^2*(1+h*x) := by linear_combination -p*x*z
    rw [I]; exact mul_nonneg (sq_nonneg _) (outside x hx)
  have prod := mul_nonneg (mul_nonneg (mul_nonneg (interval a (by simp))
    (interval b (by simp))) (interval c (by simp))) (interval d (by simp))
  have fact : p*(p-a)*(p*(p-b))*(p*(p-c))*(p*(p-d)) =
    p^4*((p-a)*(p-b)*(p-c)*(p-d)) := by ring
  rw [fact] at prod
  have sign := nonneg_of_mul_nonneg_right prod (show 0<p^4 by positivity)
  have neg : 0 < (1+p*q)^3*(4*p^2-p*q+3) := mul_pos
    (pow_pos (lt_of_le_of_ne bond nz.symm) 3)
    (by nlinarith only [interval q (by simp), sq_nonneg p])
  nlinarith only [ev,neg,mul_nonneg (sq_nonneg (p*q)) sign]

end FourOmissionZero
