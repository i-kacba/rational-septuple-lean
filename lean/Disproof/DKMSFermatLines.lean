import Disproof.GlobalProducts

/-! Four DKMS line factors excluded by Fermat's right-triangle theorem. -/
namespace DKMSFermatLines

/-- The degree-two isogeny to the congruent-number curve for 1 determines
every affine abscissa on y² = x³ + 4x. -/
theorem abscissae {x y : ℚ} (h : y^2=x^3+4*x) : x=0 ∨ x=2 := by
  by_cases hx : x=0
  · exact .inl hx
  have E : (y*(x^2-4)/(8*x^2))^2 = ((x^2+4)/(4*x))^3-(x^2+4)/(4*x) := by
    field_simp; linear_combination 64*(x^2-4)^2*h
  have H := DioDisproof.fermat_curve_one E
  have nz : y≠0 := by
    intro hy
    have e : x*(x^2+4)=0 := by rw [hy] at h; linear_combination -h
    exact (mul_ne_zero hx (by positivity)) e
  have e := (mul_eq_zero.mp ((div_eq_zero_iff.mp H).resolve_right (by positivity))).resolve_left nz
  have x0 : 0 ≤ x := nonneg_of_mul_nonneg_left (show 0≤x*(x^2+4) by nlinarith only [h,sq_nonneg y]) (by positivity)
  exact .inr (by nlinarith)

def scale (U r : ℚ) := (r^2*U-1)*(U-1)*(r^2*U-(r+1)^2)*(r+1)^2

private theorem term {U D t s : ℚ} (hU : IsSquare U) (hD : IsSquare D) (hs : s≠0)
    (h : U*D=2*t*(t^2+1)*s^2) : t=0 ∨ t=1 := by
  obtain ⟨a,ha⟩ := hU
  obtain ⟨b,hb⟩ := hD
  have H : (2*a*b/s)^2=(2*t)^3+4*(2*t) := by
    rw [ha,hb] at h; field_simp; linear_combination 2*h
  rcases abscissae H with e|e <;> [left;right] <;> linarith

/-- The three signed ratio-chart equations and the native v*u-v-u equation
are impossible on the ordinary square locus. -/
theorem no_lines {U r : ℚ} (hr : r≠0) (hm : r+1≠0)
    (hu : IsSquare U) (hd : IsSquare (scale U r)) :
    U*r^2-r^2-2*r-2≠0 ∧ U*r^2-r^2-1≠0 ∧ U*r^2-2*r^2-2*r-1≠0 ∧
    U*(r^2*U)-U-r^2*U≠0 := by
  have first : U*r^2-r^2-2*r-2≠0 := by
    intro h
    have eq : U=(r^2+2*r+2)/r^2 := by field_simp; linear_combination h
    have H := term (t:=r+1) (s:=(r+1)^2/r^2) hu hd (by positivity) (by
      rw [eq]; unfold scale; field_simp; ring)
    rcases H with e|e <;> simp_all
  have second : U*r^2-r^2-1≠0 := by
    intro h
    have eq : U=(r^2+1)/r^2 := by field_simp; linear_combination h
    have H := term (t:= -r) (s:=(r+1)/r) hu hd (div_ne_zero hm hr) (by
      rw [eq]; unfold scale; field_simp; ring)
    rcases H with e|e <;> [exact hr (by linarith);exact hm (by linarith)]
  have third : U*r^2-2*r^2-2*r-1≠0 := by
    intro h
    have eq : U=(2*r^2+2*r+1)/r^2 := by field_simp; linear_combination h
    have H := term (t:=(r+1)/r) (s:=r*(r+1)^2) hu hd (mul_ne_zero hr (pow_ne_zero _ hm)) (by
      rw [eq]; unfold scale; field_simp; ring)
    rcases H with e|e
    · exact (div_ne_zero hm hr) e
    · field_simp at e; linarith
  refine ⟨first,second,third,?_⟩
  intro h
  have H : U*(U*r^2-r^2-1)=0 := by linear_combination h
  rcases mul_eq_zero.mp H with H|H
  · subst U; unfold scale at hd; obtain ⟨b,h⟩ := hd
    exact absurd (show (r+1)^4=0 by nlinarith only [h,sq_nonneg b,sq_nonneg ((r+1)^2)]) (pow_ne_zero _ hm)
  · exact second H

end DKMSFermatLines
