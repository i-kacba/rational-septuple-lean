import Disproof.Elliptic66Classes

namespace Elliptic66Halving

open Elliptic66Classes

def doubleX (w : ℚ) : ℚ := (w^2-297)^2/(4*w*(w^2-26*w+297))

private theorem first_square {x y : ℚ} (hx : x≠0) (hy : Curve x y) :
    ∃ e k : ℚ, e≠0 ∧ Curve (e^2) k ∧ (e^2=x ∨ e^2=297/x) := by
  obtain ⟨r,h|h⟩ := curve_square hx hy
  · exact ⟨r,y,fun hr => hx (by simp [h,hr]),h ▸ hy,.inl h.symm⟩
  · have hr : r≠0 := by intro H; simp_all
    have H : (3/r)^2=297/x := by rw [h]; field_simp; ring
    refine ⟨3/r,297*y/x^2,div_ne_zero (by decide) hr,?_,.inr H⟩
    rw [H]; unfold Curve at *
    field_simp
    linear_combination hy

private theorem dual_root {e k : ℚ} (he : e≠0) (hk : Curve (e^2) k) :
    ∃ v : ℚ, v≠0 ∧ v^2+52*v-512=4*e^2*v ∧ Dual v (2*e*v) := by
  let v := 2*e^2-26+2*k/e
  have E : v^2+52*v-512=4*e^2*v := by
    dsimp [v]; unfold Curve at hk; field_simp; linear_combination 4*hk
  refine ⟨v,fun h => by rw [h] at E; norm_num at E,E,?_⟩
  unfold Dual; rw [E]; ring

private theorem second_square {v e : ℚ} (hv : v≠0)
    (E : v^2+52*v-512=4*e^2*v) (hk : Dual v (2*e*v)) :
    ∃ t : ℚ, t≠0 ∧ (t^2)^2+52*t^2-512=4*e^2*t^2 := by
  obtain ⟨r,h|h⟩ := dual_square hv hk
  · exact ⟨r,fun hr => hv (by simp [h,hr]),h ▸ E⟩
  · have hr : r≠0 := by intro H; simp_all
    have H : (16/r)^2= -512/v := by rw [h]; field_simp; ring
    refine ⟨16/r, div_ne_zero (by decide) hr,?_⟩
    rw [H]; field_simp
    linear_combination -E

private theorem lift_square {t e : ℚ} (ht : t≠0)
    (h : (t^2)^2+52*t^2-512=4*e^2*t^2) :
    ∃ w z : ℚ, w≠0 ∧ Curve w z ∧ doubleX w=e^2 := by
  let w := (26+t^2+2*e*t)/2
  have L : w^2-26*w+297=t^2*w := by
    dsimp [w]; linear_combination -h/4
  have hw : w≠0 := by intro H; rw [H] at L; norm_num at L
  have M : w^2-297=2*e*t*w := by dsimp [w] at L ⊢; linear_combination h/4
  refine ⟨w,t*w,hw,?_,?_⟩
  · unfold Curve; rw [L]; ring
  · unfold doubleX; rw [L,M]; field_simp; ring

/-- Every nonzero abscissa is a double, up to translation by (0,0). -/
theorem predecessor {x y : ℚ} (hx : x≠0) (hy : Curve x y) :
    ∃ w z : ℚ, w≠0 ∧ Curve w z ∧ (doubleX w=x ∨ doubleX w=297/x) := by
  obtain ⟨e,k,he,hk,eq⟩ := first_square hx hy
  obtain ⟨v,hv,hv',vk⟩ := dual_root he hk
  obtain ⟨t,ht,eq'⟩ := second_square hv hv' vk
  obtain ⟨w,z,hw,wz,eq''⟩ := lift_square ht eq'
  exact ⟨w,z,hw,wz,eq''.symm ▸ eq⟩

end Elliptic66Halving
