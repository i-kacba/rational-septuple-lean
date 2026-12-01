import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic

namespace FourMarkPoolPermutations

/-- The two ordered pair products determine the signed Piezas parameter. -/
theorem parameter_unique {p q r t : ℚ} (hq : q+1 ≠ 0)
    (h₁ : r^2=p+1) (h₂ : q*(r-1)^2=2*r-1)
    (h₃ : t^2=p+1) (h₄ : q*(t-1)^2=2*t-1) : r=t := by
  have h : (q+1)*(r-t)=0 := by linear_combination (q*(h₁-h₃)-(h₂-h₄))/2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hq)

theorem exchange_parameter {r : ℚ} (h : r-1 ≠ 0) :
    (r/(r-1))^2 = (2*r-1)/(r-1)^2+1 ∧
    (r^2-1)*(r/(r-1)-1)^2 = 2*(r/(r-1))-1 := by
  constructor <;> field_simp [h] <;> ring

/-- Simultaneously swapping both pairs of entries and reversing each pair. -/
theorem exchange_reversed_ratio {a b c d : ℚ} (ha : a≠0) (hc : c≠0) (hd : d≠0) :
    b/d = (a*b)*(c/a)/(c*d) := by field_simp

theorem exchange_ratio {a c : ℚ} : a/c = 1/(c/a) := by simp

/-- Distinct spare and fourth entry allow cancellation in Q-W=(u-a)L. -/
theorem distinct_spare {q w u a l : ℚ} (hq : q=0) (hw : w=0)
    (hid : q-w=(u-a)*l) (hd : u≠a) : l=0 := by
  have hz : (u-a)*l=0 := by rw [← hid,hq,hw]; ring
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hd)

/-- The resultant and specialized gcd computation supplies the pair list. -/
theorem no_genus_three_lift {r k : ℚ} (fibres :
    r ∈ ([0,-1,1,1/2] : List ℚ) ∨ (r=4/3 ∧ k= -5/7) ∨ (r=3 ∧ k=0))
    (ordinary_r : r ∉ ([0,-1,1,1/2] : List ℚ)) (hk : k≠0)
    (edge : IsSquare (1+(2*r-1)/((r-1)^2*k))) : False := by
  rcases fibres with bad | ⟨rfl,rfl⟩ | ⟨_,rfl⟩
  · exact ordinary_r bad
  · exact (by decide +kernel : ¬ IsSquare (1+(2*(4/3:ℚ)-1)/(((4/3:ℚ)-1)^2*(-5/7)))) edge
  · exact hk rfl

theorem no_permuted_lift {r k : ℚ}
    (fibres : r ∈ ([0,-1,1,1/2] : List ℚ) ∨ (r=3 ∧ k=1))
    (ordinary_r : r ∉ ([0,-1,1,1/2] : List ℚ)) (hk : k≠1) : False :=
  fibres.elim ordinary_r (fun h => hk h.2)

/-- A scaled spare Y on the conic satisfies both linear identities.
The resultant input says that vanishing m only occurs at signed parameter guards. -/
theorem no_conic_lift {r m n Y z : ℚ} (linear : m*Y+n=0) (plane : n+m*z=0)
    (distinct : Y≠z) (fibres : m=0 → r ∈ ([0,-1,1,-2,-1/2] : List ℚ))
    (ordinary : r ∉ ([0,-1,1,-2,-1/2] : List ℚ)) : False := by
  have h : m*(Y-z)=0 := by linear_combination linear-plane
  exact ordinary (fibres ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr distinct)))

/-- The arithmetic input for five unsigned intersections is the list after rational root
and square tests. A zero or unit bond, or two equal bonds, is incompatible with the guard. -/
theorem no_unsigned_lift {u v : ℚ}
    (fibres : IsSquare u → IsSquare v → u=0 ∨ v=0 ∨ u=1 ∨ v=1 ∨ u=v)
    (hu : IsSquare u) (hv : IsSquare v) (hu₀ : u≠0) (hv₀ : v≠0)
    (hu₁ : u≠1) (hv₁ : v≠1) (hd : u≠v) : False := by
  rcases fibres hu hv with h|h|h|h|h
  · exact hu₀ h
  · exact hv₀ h
  · exact hu₁ h
  · exact hv₁ h
  · exact hd h

/-- Recover the ordered pair from its discriminant, and the signed parameter from the bonds. -/
theorem pair_discriminant (a b c : ℚ) : (a*(b+c))^2-4*(b*c)*a^2=(a*(b-c))^2 := by ring

theorem recover_signed {r U u t : ℚ} (hU : U≠0) (ht : 1+t≠0)
    (h₁ : r^2*U=u) (h₂ : (1+r)^2*(1+t)=u) :
    2*r=u/(1+t)-1-u/U := by
  field_simp [hU,ht]
  linear_combination U*h₂-(1+t)*h₁

end FourMarkPoolPermutations
