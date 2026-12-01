import Mathlib

namespace FourLocalGeometry

variable {K : Type*} [Field K] [CharZero K]

def quad (a b c d : K) := ((a+b)-(c+d))^2-4*(1+a*b)*(1+c*d)
def lead (a b c d : K) := (1-(a*b)*(c*d))^2
def mid (a b c d : K) := (1+(a*b)*(c*d)+2*c*d)*(a+b)+(1+(a*b)*(c*d)+2*a*b)*(c+d)
def fifth (a b c d z : K) := lead a b c d*z^2-2*mid a b c d*z+quad a b c d

theorem agrees (a b c d z : K) :
    fifth a b c d z = (a+b+c+d+z-a*b*c*d*z)^2 -
    4*(1+a*b+a*c+a*d+b*c+b*d+c*d+(a+b+c+d)*z+a*b*c*d+(a*b*c+a*b*d+a*c*d+b*c*d)*z) := by
  unfold fifth mid lead quad; ring

theorem vieta (a b c d u v : K) (hu : fifth a b c d u=0)
    (hv : fifth a b c d v=0) (hd : u≠v) :
    lead a b c d*(u+v)=2*mid a b c d ∧ lead a b c d*(u*v)=quad a b c d := by
  unfold fifth at hu hv
  have E : (u-v)*(lead a b c d*(u+v)-2*mid a b c d)=0 := by linear_combination hu-hv
  have h := sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr hd))
  exact ⟨h,by linear_combination u*h-hu⟩

theorem discriminant (a b c d : K) :
    mid a b c d^2-lead a b c d*quad a b c d =
      4*((1+a*b)*(1+a*c)*(1+a*d)*(1+b*c)*(1+b*d)*(1+c*d)) := by
  unfold mid lead quad; ring

theorem no_three_fifths (a b c d u v : K)
    (H : (1+a*b)*(1+a*c)*(1+a*d)*(1+b*c)*(1+b*d)*(1+c*d)≠0)
    (hB : quad a b c d=0) (hu : fifth a b c d u=0) (hv : fifth a b c d v=0)
    (hu0 : u≠0) (hv0 : v≠0) (hd : u≠v) : False := by
  obtain ⟨hs,hp⟩ := vieta _ _ _ _ _ _ hu hv hd
  rw [hB] at hp
  have hL := (mul_eq_zero.mp hp).resolve_right (mul_ne_zero hu0 hv0)
  rw [hL,zero_mul,eq_comm] at hs
  have hN := (mul_eq_zero.mp hs).resolve_left (by norm_num)
  have he := discriminant a b c d
  rw [hL,hN] at he
  apply H
  linear_combination -(1/4:K)*he

/-- Both distinct Piezas fifths with either matched pair form a regular four-block. -/
theorem induced_four (a b c d u v : K) (hu : fifth a b c d u=0)
    (hv : fifth a b c d v=0) (hd : u≠v) (hg : 1-(a*b)*(c*d)≠0)
    (hm : lead a b c d=4*(1+a*b)*(1+c*d)) : quad a b u v=0 := by
  obtain ⟨hs,hp⟩ := vieta _ _ _ _ _ _ hu hv hd
  let L := lead a b c d
  let N := mid a b c d
  have E : L^2*quad a b u v = (L*(a+b)-L*(u+v))^2-4*(1+a*b)*L*(L+L*(u*v)) := by
    unfold quad; ring
  change L*(u+v)=2*N at hs
  change L*(u*v)=quad a b c d at hp
  rw [hs,hp] at E
  have F : (L*(a+b)-2*N)^2-4*(1+a*b)*L*(L+quad a b c d) =
      (L-4*(1+a*b)*(1+c*d))*((L-4*c*d)*(a+b)^2-4*((a*b)*(c*d)+1)*(a+b)*(c+d)-
      4*a*b*(c+d)^2-4*(1+a*b)*L) := by dsimp [L,N,lead,mid,quad]; ring
  change L=4*(1+a*b)*(1+c*d) at hm
  rw [F,sub_eq_zero.mpr hm,zero_mul] at E
  exact (mul_eq_zero.mp E).resolve_left (pow_ne_zero _ (pow_ne_zero _ hg))

end FourLocalGeometry
