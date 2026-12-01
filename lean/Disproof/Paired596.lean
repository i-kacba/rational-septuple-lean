import Mathlib

/-! A rank-one genus-two descent for the shared-pair 596 component of bidegree (16,8).
Here t is the canonical quotient coordinate s+4. -/
namespace Paired596

def quartic {K : Type*} [CommRing K] (r t : K) : K :=
  (t-2)^4*r^4 - 4*(t^4+4*t^3+22*t^2-8*t+8)*r^2 + 16*(t^2+1)

def sextic {K : Type*} [CommRing K] (x : K) : K :=
  x^6+2*x^5+3*x^4-6*x^3-7*x^2+4*x+4

def pairPoly {K : Type*} [CommRing K] (t x : K) := t*x^2+2*x-t
def numerator {K : Type*} [CommRing K] (r t x : K) := ((t-2)^2*r^2+4)*x-4*t

theorem pair_identity {K : Type*} [CommRing K] (r t x : K) :
    (numerator r t x)^2 - (2*t^2*r)^2*sextic x = x^2 * quartic r t
      - 4*pairPoly t x * (r^2*t^3*x^4 + 2*r^2*t^3*x^3 + 4*r^2*t^3*x^2
          - 4*r^2*t^3*x - 4*r^2*t^3 - 2*r^2*t^2*x^3 - 4*r^2*t^2*x^2
          - 10*r^2*t^2*x + 4*r^2*t*x^2 + 8*r^2*t*x - 8*r^2*x + 4*t) := by
  unfold numerator quartic pairPoly sextic
  ring

theorem divisor_point {K : Type*} [Field K] [CharZero K] {r t x : K}
    (hr : r ≠ 0) (ht : t ≠ 0) (hq : quartic r t = 0) (hx : pairPoly t x = 0) :
    (numerator r t x / (2*t^2*r))^2 = sextic x := by
  have h := pair_identity r t x
  rw [hq,hx] at h
  field_simp
  linear_combination h

theorem conjugate_roots {K : Type*} [Field K] {t x : K} (ht : t ≠ 0)
    (hx : pairPoly t x = 0) : x*(-2/t-x) = -1 ∧ pairPoly t (-2/t-x) = 0 := by
  unfold pairPoly at *
  constructor
  · field_simp; linear_combination -hx
  · field_simp; linear_combination t*hx

/-- x=e+1/X in the odd-degree local model, whose Mumford quadratic is X²+bX+c. -/
theorem local_pair {K : Type*} [Field K] (e X Y : K) (hx : X ≠ 0) (hy : Y ≠ 0) :
    (e+1/X)*(e+1/Y) = -1 ↔ (e^2+1)*(X*Y)-e*(-(X+Y))+1=0 := by
  field_simp
  constructor <;> intro h <;> linear_combination h

theorem pair_sum {K : Type*} [Field K] (e X Y : K) (hx : X ≠ 0) (hy : Y ≠ 0) :
    (e+1/X)+(e+1/Y)=(2*e*(X*Y)-(-(X+Y)))/(X*Y) := by
  field_simp
  ring

theorem zero_parameter (r : ℚ) (h : quartic r 0=0) : r^2=1 := by
  have h' : 16*(r^2-1)^2=0 := by convert h using 1 <;> unfold quartic <;> ring
  rcases mul_eq_zero.mp h' with h' | h'
  · norm_num at h'
  · nlinarith [sq_eq_zero_iff.mp h']

theorem infinity_parameter (r : ℚ) (h : r^4-4*r^2=0) : r=0 ∨ r^2=4 := by
  have h' : r^2*(r^2-4)=0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h' | h'
  · exact Or.inl (sq_eq_zero_iff.mp h')
  · exact Or.inr (by linarith)

theorem between_squares {c n : ℤ} (hn : 0≤n) (lo : n^2<c) (hi : c<(n+1)^2)
    (a : ℚ) : a^2 ≠ c := by
  intro h
  obtain ⟨m,hm⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (c:ℚ) from ⟨a,by linarith [h]⟩)
  have hm' : c=m^2 := by nlinarith [hm]
  by_cases hh : |m|≤n
  · nlinarith [sq_abs m, mul_nonneg (sub_nonneg.mpr hh) (show 0≤n+|m| by positivity)]
  · have hk : n+1≤|m| := by omega
    nlinarith [sq_abs m, mul_nonneg (sub_nonneg.mpr hk) (show 0≤|m|+(n+1) by positivity)]

/-- The finite paired-divisor classification gives these three finite nonzero t. -/
theorem boundary_parameters {r t : ℚ} (h : quartic r t=0)
    (ht : t = -4 ∨ t = -2 ∨ t = 0 ∨ t = 6/5) : r^2=1 ∨ r^2=1/4 := by
  rcases ht with rfl | rfl | rfl | rfl
  · have hh : 16*(r^2-1)*(81*r^2-17)=0 := by convert h using 1 <;> unfold quartic <;> ring
    rcases mul_eq_zero.mp hh with ha | hb
    · exact Or.inl (by linarith)
    · exfalso; apply between_squares (c:=17) (n:=4) (by decide) (by decide) (by decide) (9*r); push_cast; linarith
  · have hh : 16*(4*r^2-1)*(4*r^2-5)=0 := by convert h using 1 <;> unfold quartic <;> ring
    rcases mul_eq_zero.mp hh with ha | hb
    · exact Or.inr (by linarith)
    · exfalso; apply between_squares (c:=5) (n:=2) (by decide) (by decide) (by decide) (2*r); push_cast; linarith
  · exact Or.inl (zero_parameter _ h)
  · have hh : (16/625)*(4*r^2-1)*(4*r^2-1525)=0 := by convert h using 1 <;> unfold quartic <;> ring
    rcases mul_eq_zero.mp hh with ha | hb
    · exact Or.inr (by linarith)
    · exfalso; apply between_squares (c:=1525) (n:=39) (by decide) (by decide) (by decide) (2*r); push_cast; linarith

/-- The arithmetic classification restricts t on the open paired-divisor chart. -/
theorem classify_quartic
    (classes : ∀ r t : ℚ, r≠0 → t≠0 → quartic r t=0 → t= -4 ∨ t= -2 ∨ t=6/5)
    {r t : ℚ} (h : quartic r t=0) : r^2=1 ∨ r^2=1/4 := by
  by_cases hr : r=0
  · subst r; unfold quartic at h; nlinarith [sq_nonneg t]
  by_cases ht : t=0
  · exact boundary_parameters h (Or.inr (Or.inr (Or.inl ht)))
  rcases classes r t hr ht h with a|b|c
  · exact boundary_parameters h (Or.inl a)
  · exact boundary_parameters h (Or.inr (Or.inl b))
  · exact boundary_parameters h (Or.inr (Or.inr (Or.inr c)))

/-- The nontransversal 8G residue splits into two simple residue classes. -/
theorem quadratic_residue : ∀ m : ZMod 7, 5*m+4*m^2=0 ↔ m=0 ∨ m=4 := by decide

theorem quadratic_simple : ∀ m : ZMod 7, 5*m+4*m^2=0 → 5+8*m≠0 := by decide

/-- Distinct finite abscissas when t≠0 prevent the divisor from being a canonical fibre. -/
theorem pair_separable {t : ℚ} : (2:ℚ)^2-4*t*(-t)≠0 := by nlinarith [sq_nonneg t]

/-- The different genus-two base, with x=(s+4)/2. -/
def base {K : Type*} [CommRing K] (x : K) := x^6+4*x^5+14*x^4+24*x^3+21*x^2-4*x+4

theorem base_points : base (0:ℚ)=2^2 ∧ base (1:ℚ)=8^2 ∧ base (-1:ℚ)=4^2 := by norm_num [base]

def evaluation {K : Type*} [CommRing K] (a b x : K) := (x-a)*(x-b)*a*b

theorem base_character31 : base (12:ZMod 31)=0 ∧ base (26:ZMod 31)=0 ∧
    ¬ (∃ z : ZMod 31, z^2=evaluation 12 26 1) ∧ (∃ z : ZMod 31, z^2=evaluation 12 26 (-1)) := by decide

theorem base_character43 : base (2:ZMod 43)=0 ∧ base (6:ZMod 43)=0 ∧
    (∃ z : ZMod 43, z^2=evaluation 2 6 1) ∧ ¬ (∃ z : ZMod 43, z^2=evaluation 2 6 (-1)) := by decide

end Paired596
