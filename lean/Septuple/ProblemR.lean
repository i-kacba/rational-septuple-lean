import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-!
# Fact 8: Problem R (degenerate sector with `1 + a²` twice a square)

With the label map `x(μ) = (a² - μ²)/(a(1 + μ²))` (`xR a μ`) and `h = (a² - 1)/(2a)` (`hR a`):
if each of

  `1 + a², 1 + b², 1 + c², a² + b², a² + c², b² + c², a² + b²c²`

is twice a rational square (stated as `IsSquare (2 * _)`), then

  `{a, -1/a, h, x(b), x(a/b), x(c), x(a/c)}`

has all 21 products plus one square, so it is a rational Diophantine septuple as soon as the
seven entries are distinct and nonzero (`problemR_septuple`). This is the formal version of
`loophole/verify_R.py`.
-/

namespace Septuple

open DiophantineTuple

/-- A list of distinct nonzero rationals whose pairwise products plus one are squares (checked
on the pairs in list order) is a rational Diophantine tuple with as many elements as the list. -/
private theorem tuple_of_pairwise (L : List ℚ) (hnd : L.Nodup) (h0 : ∀ x ∈ L, x ≠ 0)
    (hsq : L.Pairwise fun x y => IsSquare (x * y + 1)) :
    IsRationalDiophantineTuple L.toFinset ∧ L.toFinset.card = L.length := by
  have : Std.Symm fun x y : ℚ => IsSquare (x * y + 1) := ⟨fun a b h => by rwa [mul_comm]⟩
  refine ⟨⟨fun x hx => h0 x (List.mem_toFinset.mp hx), fun x hx y hy hxy => ?_⟩,
    List.toFinset_card_of_nodup hnd⟩
  exact hsq.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy

/-- Paper 75's label map `x(μ) = (a² - μ²)/(a(1 + μ²))`. -/
def xR (a μ : ℚ) : ℚ := (a ^ 2 - μ ^ 2) / (a * (1 + μ ^ 2))

/-- The free element `h = (a² - 1)/(2a)`. -/
def hR (a : ℚ) : ℚ := (a ^ 2 - 1) / (2 * a)

theorem xR_div {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    xR a (a / b) = a * (b ^ 2 - 1) / (a ^ 2 + b ^ 2) := by
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  unfold xR
  field_simp
  ring

theorem xR_zero {a : ℚ} (ha : a ≠ 0) : xR a 0 = a := by
  unfold xR
  field_simp
  ring

theorem sq_of_eq {r e : ℚ} (h : r = e) (he : IsSquare e) : IsSquare r := h ▸ he

section septuple

variable {a b c : ℚ}
  (A : IsSquare (2 * (1 + a ^ 2))) (B : IsSquare (2 * (1 + b ^ 2)))
  (C : IsSquare (2 * (1 + c ^ 2))) (AB : IsSquare (2 * (a ^ 2 + b ^ 2)))
  (AC : IsSquare (2 * (a ^ 2 + c ^ 2))) (BC : IsSquare (2 * (b ^ 2 + c ^ 2)))
  (M : IsSquare (2 * (a ^ 2 + b ^ 2 * c ^ 2)))
  (hnd : [a, -1 / a, hR a, xR a b, xR a (a / b), xR a c, xR a (a / c)].Nodup)
  (h0 : ∀ x ∈ [a, -1 / a, hR a, xR a b, xR a (a / b), xR a c, xR a (a / c)], x ≠ 0)
include A B C AB AC BC M hnd h0

/-- **Fact 8 (Problem R).** If `1 + a², 1 + b², 1 + c², a² + b², a² + c², b² + c², a² + b²c²` are
all twice rational squares, then `{a, -1/a, h, x(b), x(a/b), x(c), x(a/c)}` is a rational
Diophantine septuple whenever its seven entries are distinct and nonzero. -/
theorem problemR_septuple :
    IsRationalDiophantineTuple
        [a, -1 / a, hR a, xR a b, xR a (a / b), xR a c, xR a (a / c)].toFinset ∧
      [a, -1 / a, hR a, xR a b, xR a (a / b), xR a c, xR a (a / c)].toFinset.card = 7 := by
  have ha : a ≠ 0 := h0 a (by simp)
  have hb : b ≠ 0 := by
    rintro rfl
    simp [xR_zero ha] at hnd
  have hc : c ≠ 0 := by
    rintro rfl
    simp [xR_zero ha] at hnd
  have h1b : 1 + b ^ 2 ≠ 0 := by positivity
  have h1c : 1 + c ^ 2 ≠ 0 := by positivity
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hac : a ^ 2 + c ^ 2 ≠ 0 := by positivity
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  rw [xR_div ha hb, xR_div ha hc]
  simp only [xR, hR]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  -- a with -1/a, h, x(b), x(a/b), x(c), x(a/c)
  · exact ⟨0, by field_simp; ring⟩
  · exact sq_of_eq (by field_simp; ring) (A.div (IsSquare.sq 2))
  · exact sq_of_eq (by field_simp; ring) (A.div B)
  · exact sq_of_eq (by field_simp; ring) (((IsSquare.sq b).mul A).div AB)
  · exact sq_of_eq (by field_simp; ring) (A.div C)
  · exact sq_of_eq (by field_simp; ring) (((IsSquare.sq c).mul A).div AC)
  -- -1/a with h, x(b), x(a/b), x(c), x(a/c)
  · exact sq_of_eq (by field_simp; ring) (A.div (IsSquare.sq (2 * a)))
  · exact sq_of_eq (by field_simp; ring) (((IsSquare.sq (b / a)).mul A).div B)
  · exact sq_of_eq (by field_simp; ring) (A.div AB)
  · exact sq_of_eq (by field_simp; ring) (((IsSquare.sq (c / a)).mul A).div C)
  · exact sq_of_eq (by field_simp; ring) (A.div AC)
  -- h with x(b), x(a/b), x(c), x(a/c)
  · exact sq_of_eq (by field_simp; ring) ((A.mul AB).div ((IsSquare.sq (2 * a)).mul B))
  · exact sq_of_eq (by field_simp; ring) ((A.mul B).div ((IsSquare.sq 2).mul AB))
  · exact sq_of_eq (by field_simp; ring) ((A.mul AC).div ((IsSquare.sq (2 * a)).mul C))
  · exact sq_of_eq (by field_simp; ring) ((A.mul C).div ((IsSquare.sq 2).mul AC))
  -- x(b) with x(a/b), x(c), x(a/c)
  · exact sq_of_eq (by field_simp; ring) (((IsSquare.sq (2 * b)).mul A).div (AB.mul B))
  · exact sq_of_eq (by field_simp; ring) ((A.mul M).div (((IsSquare.sq a).mul B).mul C))
  · exact sq_of_eq (by field_simp; ring) ((A.mul BC).div (AC.mul B))
  -- x(a/b) with x(c), x(a/c)
  · exact sq_of_eq (by field_simp; ring) ((A.mul BC).div (AB.mul C))
  · exact sq_of_eq (by field_simp; ring) ((A.mul M).div (AB.mul AC))
  -- x(c) with x(a/c)
  · exact sq_of_eq (by field_simp; ring) (((IsSquare.sq (2 * c)).mul A).div (AC.mul C))

/-- **Fact 8 (Problem R)**, existential form. -/
theorem problemR_septuple_exists : ∃ t, IsRationalDiophantineTuple t ∧ t.card = 7 :=
  ⟨_, problemR_septuple A B C AB AC BC M hnd h0⟩

end septuple

end Septuple
