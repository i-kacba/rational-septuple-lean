import Mathlib.Data.Rat.Sqrt
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Guards used when intersecting the two Piezas projections. -/
namespace FourMarkIntersections

/-- Two distinct fifths in a common regular quintuple equation force its Vieta relation. -/
theorem distinct_roots {a b c u v : ℚ} (hu : a*u^2+b*u+c=0)
    (hv : a*v^2+b*v+c=0) (hne : u ≠ v) : a*(u+v)+b=0 := by
  have h : (u-v)*(a*(u+v)+b)=0 := by linear_combination hu-hv
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-- When the common four entries have product one, two distinct regular fifths
would make the base quartic a square, leaving at most two distinct entries. -/
theorem sibling_leading {s₁ s₂ s₃ s₄ u v a b c : ℚ} (huv : u ≠ v)
    (h₁ : ∀ t ∈ [u,v], ((1-s₄)*t+s₁)^2=4*(1+s₂+s₄+(s₁+s₃)*t))
    (h₂ : ∀ t ∈ [a,b,c], t^4-s₁*t^3+s₂*t^2-s₃*t+s₄=0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 1-s₄ ≠ 0 := by
  intro h; have h₄ : s₄=1 := (sub_eq_zero.mp h).symm
  subst s₄
  have U := h₁ u (by simp); have V := h₁ v (by simp)
  have H : (u-v)*(s₁+s₃)=0 := by linear_combination (V-U)/4
  have hs := (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr huv)
  have hq : s₁^2=4*(s₂+2) := by linear_combination U + 4*u*hs
  have roots (t : ℚ) (ht : t ∈ [a,b,c]) : 2*t^2-s₁*t-2=0 := by
    have sq : (2*t^2-s₁*t-2)^2=0 := by
      linear_combination 4*(h₂ t ht) + t^2*hq + 4*t*hs
    exact sq_eq_zero_iff.mp sq
  have A := roots a (by simp); have B := roots b (by simp); have C := roots c (by simp)
  have ab : (a-b)*(2*(a+b)-s₁)=0 := by linear_combination A-B
  have ac : (a-c)*(2*(a+c)-s₁)=0 := by linear_combination A-C
  have ab₀ := (mul_eq_zero.mp ab).resolve_left (sub_ne_zero.mpr hab)
  have ac₀ := (mul_eq_zero.mp ac).resolve_left (sub_ne_zero.mpr hac)
  exact hbc (by linarith only [ab₀,ac₀])

theorem linear_denominator (x y : ℚ) (hs : IsSquare (1+x*y)) : 1+2*x*y≠0 := by
  intro hz
  have h : 1+x*y=1/2 := by linarith
  exact (by decide +kernel : ¬ IsSquare (1/2 : ℚ)) (h ▸ hs)

/-- Dividing the common product by the nonzero third entry identifies the fourth and sixth. -/
theorem product_collision {u₃ u₄ u₅ u₆ k p q : ℚ} (h₃ : u₃ ≠ 0)
    (ha : u₃*u₄=p) (hb : u₅=k*u₃) (hc : u₅*u₆=q) (hk : k≠0) (he : p*k=q) : u₄=u₆ := by
  have H : (k*u₃)*(u₄-u₆)=0 := by rw [← hc, hb, ← ha] at he; linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (mul_ne_zero hk h₃))

private def pairs : List (ℚ × ℚ) :=
  [(-1/4,128/125),(3,1),(-1/2,1),(-1/2,32/27),(7/3,1),(3/4,32/5),
   (-1/2,8/9),(3,-5/4),(13/4,1),(3/8,16/25),(13/9,1),(1/3,0),(1/3,1),(13/4,1408/12393),(13/9,12393/1408),(-1/2,0)]

theorem exceptional_guards : pairs.all (fun ⟨r,k⟩ => decide (k=0 ∨ k=1 ∨
    (r^2-1)*k=(2*r-1)/(r-1)^2 ∨ ¬IsSquare (1+(r^2-1)*k))) = true := by decide +kernel

/-- The three additional fibres of factor 2 in 0,565,568,605. -/
theorem conic_exceptional_guards : ([(-7,15/64),(-13/5,1),(3,-1/8)] : List (ℚ × ℚ)).all
    (fun ⟨r,k⟩ => decide (k=1 ∨ 1+(2*r-1)/((r-1)^2*k)=0 ∨
      ¬IsSquare (1+(2*r-1)/((r-1)^2*k)))) = true := by decide +kernel

/-- A common root rules out a Bezout identity. -/
theorem no_unit_resultant {f g : Polynomial ℚ} (hf : f ≠ 0) {t : ℚ}
    (ht : f.eval t = 0) (hu : g.eval t = 0) : f.resultant g=0 := by
  apply Polynomial.resultant_eq_zero_iff.mpr
  refine ⟨Or.inl hf, ?_⟩
  rintro ⟨s,u,h⟩
  have H := congrArg (Polynomial.eval t) h
  simp [ht,hu] at H

end FourMarkIntersections
