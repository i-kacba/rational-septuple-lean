import Disproof.GlobalProducts

namespace MirrorConics

theorem fourth_plus_four {k Y : ℚ} (hk : k ≠ 0) : Y^2 ≠ k^4+4 := by
  intro h
  let X := (Y+2)/k^2
  have hx : X ≠ 0 := by
    intro hz; have e : Y+2=0 := by simpa [X,hk] using hz
    have : Y = -2 := by linarith
    rw [this] at h; have h0 : k^4=0 := by linarith
    exact (pow_ne_zero 4 hk) h0
  have e : (2*X/k)^2=X^3-X := by
    dsimp [X]; field_simp [hk]; linear_combination -(Y+2)*h
  exact (div_ne_zero (mul_ne_zero (by norm_num) hx) hk) (DioDisproof.fermat_curve_one e)

/-- The nontrivial conic permits no lift with both mirror and strong square roots. -/
theorem conic {u v y B c : ℚ} (hy : y ≠ 0) (hy1 : y ≠ 1) (hu : 0 < u)
    (hv : 0 < v) (hs : u+v=1+2*y-y^2) (hb : B^2=v) (hc : c^2=1-u*v) :
    (u+y^2-y)^2 ≠ u := by
  intro h; let a := u+y^2-y
  have ha : a^2=u := h
  have eq : a^2+y^2=a+y := by dsimp [a] at *; linarith
  have hsum : a+y ≠ 0 := by rw [← eq,ha]; positivity
  let m := (y-a)/(a+y)
  let D := 1+m^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : a*D=1-m := by dsimp [D,m]; field_simp [hsum]; linear_combination 2*a*eq
  have hY : y*D=1+m := by dsimp [D,m]; field_simp [hsum]; linear_combination 2*y*eq
  have hm : m ≠ 0 := by
    intro hm; have e : y-a=0 := by simpa [m,hsum] using hm
    have ha' : a=y := by linarith
    rw [ha'] at eq; have e' : y*(y-1)=0 := by linear_combination eq/2
    exact (mul_ne_zero hy (sub_ne_zero.mpr hy1)) e'
  have hv' : v=1+y-a := by dsimp [a]; linarith
  have B0 : B ≠ 0 := by intro hz; rw [hz] at hb; nlinarith
  have hvD : B^2*D=(1+m)^2 := by rw [hb,hv']; dsimp [D] at *; linear_combination hY-hA
  let k := (1+m)/B
  have hk : k^2=D := by dsimp [k]; field_simp [B0]; linear_combination -hvD
  have k0 : k ≠ 0 := by intro he; rw [he] at hk; nlinarith
  have hL : u*v*D^3=(1-m^2)^2 := by
    calc u*v*D^3 = (a*D)^2*(B^2*D) := by rw [← ha,← hb]; ring
         _ = _ := by rw [hA,hvD]; ring
  apply fourth_plus_four (Y := c*k^3/m) k0
  rw [div_pow]; apply (div_eq_iff (pow_ne_zero _ hm)).2
  rw [mul_pow,← pow_mul,show 3*2=2*3 by decide,pow_mul,hk,show k^4=(k^2)^2 by ring,hk,hc]
  dsimp [D] at *; linear_combination -hL

theorem swapped_conic (u y : ℚ) :
    ((1+2*y-y^2-u)+y^2-y)^2-(1+2*y-y^2-u) = u^2-2*u*y-u+2*y^2 := by ring

theorem line {u v y : ℚ} (hs : u+v=1+2*y-y^2) (hv : 0 < v) : u ≠ (1+y)^2 := by
  intro h; rw [h] at hs; nlinarith [sq_nonneg y]

end MirrorConics
