import Mathlib.Tactic
namespace FourMarkSignedConic

def num (r : ℚ) := r^3+2*r+1
def den (r : ℚ) := r^2*(3*r+1)
def scaleFactor (r : ℚ) := (r-1)*(r+1)^2*(2*r+1)/(3*r+1)^2

theorem scale_identity {r : ℚ} (h : den r≠0) :
    let U := num r / den r
    let B := (1+r)^2
    let p := r^2*U-1
    let q := U-1
    let z := r^2*U-B
    p*q*z*B = (scaleFactor r)^2*(r+3)*(3*r+1) := by
  dsimp only
  unfold scaleFactor num den at *
  have hr : r≠0 := by intro e; simp [e] at h
  have ht : 3*r+1≠0 := by intro e; simp [e] at h
  have ht2 : 1+r*3≠0 := by rwa [show 1+r*3=3*r+1 by ring]
  field_simp [hr,ht]
  ring_nf
  field_simp [ht2]
  ring_nf
  have hc : 1+r*9+r^2*27+r^3*27=(1+r*3)^3 := by ring
  rw [hc]
  field_simp [ht2]
  ring

theorem edge_identity {r : ℚ} (h : den r≠0) (hr : r≠0) :
    let U := num r / den r
    let B := (1+r)^2
    let p := r^2*U-1
    let q := U-1
    let z := r^2*U-B
    let D := p*q*z*B
    let d := (2*r^2-r-1)/r
    r^2*(D+d*q*z) = (r^2+3*r+1)*(D+d*p*z) := by
  dsimp only
  unfold num den at *
  have ht : 3*r+1≠0 := by intro e; simp [e] at h
  have ht2 : 1+r*3≠0 := by rwa [show 1+r*3=3*r+1 by ring]
  field_simp [hr,ht]
  ring_nf
  field_simp [ht2]
  ring

/-- Taking the ratio of two nonzero bonds and removing the square from the chart scale. -/
theorem quartic_of_edges {r h s v w : ℚ} (hh : h≠0) (hv : v≠0)
    (hs : s^2=h^2*(r+3)*(3*r+1)) (hw : r^2*w^2=(r^2+3*r+1)*v^2) :
    (s*r*w/(h*v))^2=(r+3)*(3*r+1)*(r^2+3*r+1) := by
  field_simp [hh,hv]
  linear_combination r^2*w^2*hs + h^2*(r+3)*(3*r+1)*hw

theorem no_ordinary {r y : ℚ} (h : r+3≠0) (h1 : r≠ -1) (h2 : 3*r+1≠0)
    (quartic : y^2=(r+3)*(3*r+1)*(r^2+3*r+1))
    (torsion_abscissae : ∀ X Y : ℚ, Y^2=X^3+27*X^2+136*X+192 → X= -4 ∨ X= -3) : False := by
  let X := -8/(r+3)
  let Y := -8*y/(r+3)^2
  have H : Y^2=X^3+27*X^2+136*X+192 := by
    dsimp [X,Y]; field_simp [h]; linear_combination 64*quartic
  rcases torsion_abscissae X Y H with H|H <;> dsimp [X] at H <;> field_simp [h] at H
  · apply h1; linarith
  · apply h2; linarith

end FourMarkSignedConic
