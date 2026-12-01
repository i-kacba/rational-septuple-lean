import FourLocalGeometry

/-! Regular quadruples and regular quintuples containing the same zero pair. -/
namespace ZeroPairIncidence

open FourLocalGeometry (quad fifth)

theorem quad_iff {p q a b : ℚ} (h : p*q = -1) :
    quad p q a b=0 ↔ a+b=p+q := by
  simp [FourLocalGeometry.quad,h,sub_eq_zero,eq_comm]

theorem fifth_iff {p q a b c : ℚ} (h : p*q = -1) :
    fifth p q a b c=0 ↔ a+b+c+a*b*c=p+q := by
  have E : fifth p q a b c=(a+b+c+a*b*c-(p+q))^2 := by
    unfold FourLocalGeometry.fifth FourLocalGeometry.lead FourLocalGeometry.mid FourLocalGeometry.quad
    rw [h]; linear_combination -4*c*(a+b)*h
  rw [E,sq_eq_zero_iff,sub_eq_zero]

/-- In a septuple, two regular fours through the zero pair are disjoint pairs of
outsiders (quad_iff). The complements of two regular fives through it are also
disjoint (zero_pair_unique). Each of the latter must hit both former pairs
(zero_regular_block). Up to relabeling this is the only remaining configuration. -/
theorem no_two_fours_two_fives {p q a b c d w : ℚ} (h : p*q = -1) (hbc : b≠c)
    (pw : 0 ≤ 1+p*w) (qw : 0 ≤ 1+q*w)
    (ab : quad p q a b=0) (cd : quad p q c d=0)
    (ac : fifth p q a c w=0) (bd : fifth p q b d w=0) : False := by
  have A := (quad_iff h).mp ab
  have C := (quad_iff h).mp cd
  have X := (fifth_iff h).mp ac
  have Y := (fifth_iff h).mp bd
  have B : b=p+q-a := by linarith only [A]
  have D : d=p+q-c := by linarith only [C]
  rw [B,D] at Y
  have hn : a+c-(p+q)≠0 := by intro H; apply hbc; linarith only [H,A]
  have E := (mul_eq_zero.mp (show (a+c-(p+q))*(2+(p+q)*w)=0 by linear_combination X-Y)).resolve_left hn
  have H : (1+p*w)*(1+q*w) = -1-w^2 := by linear_combination E+w^2*h
  nlinarith only [H,mul_nonneg pw qw,sq_nonneg w]

end ZeroPairIncidence
