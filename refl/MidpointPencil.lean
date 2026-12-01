import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Square-mean pencils with moving reflection parameter, the reciprocal quotients and
the equal-opposite-sum specialization. -/

namespace MidpointPencil

def MeanSq (a b : ℚ) := IsSquare ((a^2+b^2)/2)
def Good (u : ℚ) := IsSquare ((1+u^2)/2)

theorem ratio_good (a b : ℚ) (hb : b ≠ 0) : Good (a/b) ↔ MeanSq a b := by
  unfold Good MeanSq
  have h : (1+(a/b)^2)/2 = ((a^2+b^2)/2)/(b*b) := by field_simp; ring
  rw [h]
  constructor
  · intro hh
    have hbb : IsSquare (b*b) := ⟨b,rfl⟩
    simpa [hb] using hh.mul hbb
  · exact fun hh => hh.div ⟨b,rfl⟩

theorem triangle_tests (a b c d : ℚ) (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    let z := a/d
    let u := b/a
    let v := c/a
    (Good z ↔ MeanSq a d) ∧ (Good u ↔ MeanSq b a) ∧ (Good v ↔ MeanSq c a) ∧
    (Good (z*u) ↔ MeanSq b d) ∧ (Good (z*v) ↔ MeanSq c d) ∧
    (Good (u/v) ↔ MeanSq b c) ∧ (Good (z*u*v) ↔ MeanSq (b*c/a) d) := by
  dsimp only
  have h₁ : a/d*(b/a) = b/d := by field_simp
  have h₂ : a/d*(c/a) = c/d := by field_simp
  have h₃ : b/a/(c/a) = b/c := by field_simp
  have h₄ : b/d*(c/a) = (b*c/a)/d := by field_simp
  rw [h₁, h₂, h₃, h₄]
  exact ⟨ratio_good a d hd, ratio_good b a ha, ratio_good c a ha, ratio_good b d hd,
    ratio_good c d hd, ratio_good b c hc, ratio_good (b*c/a) d hd⟩

theorem moving_axis (a b c d : ℚ) (ha : a ≠ 0) :
    let s := (a^2-d^2)/(a^2+d^2)
    let u := (b^2-a^2)/(a^2+b^2)
    let v := (c^2-a^2)/(a^2+c^2)
    (1+s*u)*(a^2+d^2)*(a^2+b^2) = 2*a^2*(d^2+b^2) ∧
    (1-u*v)*(a^2+b^2)*(a^2+c^2) = 2*a^2*(b^2+c^2) ∧
    (1+s*(u+v)+u*v)*(a^2+d^2)*(a^2+b^2)*(a^2+c^2) =
      4*a^2*(a^2*d^2+b^2*c^2) := by
  have hap : 0 < a^2 := sq_pos_of_ne_zero ha
  have hb : a^2+b^2 ≠ 0 := by positivity
  have hc : a^2+c^2 ≠ 0 := by positivity
  have hd : a^2+d^2 ≠ 0 := by positivity
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem swap_tests (z u v : ℚ) (hz : z ≠ 0) (hv : v ≠ 0) :
    u/(1/(z*v)) = z*u*v ∧ z*u*(1/(z*v)) = u/v := by
  constructor <;> field_simp

theorem reciprocal_product (d a h : ℚ) (hd : d ≠ 0) :
    (d^2+a^2)*(d^2+h^2)/d^2 = (d-a*h/d)^2+(a+h)^2 ∧
    (d^2+a^2)*(d^2+h^2)/d^2 = (d+a*h/d)^2+(a-h)^2 ∧
    (d+a*h/d)^2 = (d-a*h/d)^2+4*a*h := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem quotient_map (d a h p q : ℚ) (hd : d ≠ 0) (hp : p^2 = (d^2+a^2)/2)
    (hq : q^2 = (d^2+h^2)/2) :
    (2*p*q/d)^2 = (d-a*h/d)^2+(a+h)^2 := by
  rw [← (reciprocal_product d a h hd).1, div_pow]
  congr 1
  calc (2*p*q)^2 = 4*p^2*q^2 := by ring
    _ = (d^2+a^2)*(d^2+h^2) := by rw [hp,hq]; ring

theorem quotient_mark (a b c : ℚ) :
    (a*(b-c))^2+4*a^2*b*c = (a*(b+c))^2 ∧
    (a*(b-c))^2+(a^2+b*c)^2 = (a^2+b^2)*(a^2+c^2) ∧
    (a*(b-c))^2+(a*(b+c))^2 = 2*a^2*(b^2+c^2) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The tangent formula on y²=x(x+i²)(x+j²), before imposing group-law terminology. -/
theorem duplication (x y i j : ℚ) (hy : y ≠ 0) (he : y^2=x*(x+i^2)*(x+j^2)) :
    ((3*x^2+2*(i^2+j^2)*x+i^2*j^2)/(2*y))^2 - (i^2+j^2) - 2*x
      = ((x^2-i^2*j^2)/(2*y))^2 := by
  field_simp
  linear_combination -(4*i^2+4*j^2+8*x)*he

theorem triple_descent_coords (d i j k r : ℚ) (hd : d ≠ 0)
    (hr : r^2 = (d^2+i^2)/2) :
    2*d^2+2*i^2 = (2*r)^2 ∧
    2*i^2*j^2*k^2/d^2+2*j^2*k^2 = (2*j*k*r/d)^2 := by
  constructor
  · linear_combination -4*hr
  · field_simp
    ring_nf
    rw [hr]
    ring

/-- The four edge entries of the magic array have opposite sums 2m. -/
theorem magic_means (m p q : ℚ) :
    let a := m+p+q
    let b := m-p-q
    let c := m+p-q
    let d := m-p+q
    (a+b)/2 = m ∧ (c+d)/2 = m ∧ (a+c)/2 = m+p ∧ (a+d)/2 = m+q ∧
    (b+c)/2 = m-q ∧ (b+d)/2 = m-p ∧
    (a*b+c*d)/2 = m^2-p^2-q^2 ∧ (a*c+b*d)/2 = m^2+p^2-q^2 ∧
    (a*d+b*c)/2 = m^2-p^2+q^2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem magic_lines (m p q : ℚ) :
    let a := m+p
    let b := m-p-q
    let c := m+q
    let d := m-p+q
    let f := m+p-q
    let g := m-q
    let h := m+p+q
    let i := m-p
    a+b+c = 3*m ∧ d+m+f = 3*m ∧ g+h+i = 3*m ∧ a+d+g = 3*m ∧
    b+m+h = 3*m ∧ c+f+i = 3*m ∧ a+m+i = 3*m ∧ c+m+g = 3*m := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end MidpointPencil
