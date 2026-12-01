import Septuple.RegularFifth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The two remaining edges and the extra sextuple edge on the S3 chart. -/

namespace AS039S3

open DiophantineTuple Septuple

/-- Denominator-cleared `ce` identity for the S3 octad chart. -/
theorem ce_numerator (r η : ℚ) :
    let U := η ^ 2 + 3
    let V := (η ^ 2 - 1) * (η ^ 2 - 9)
    let W := 4 * V * r ^ 2 + U ^ 2
    4 * V ^ 2 * W ^ 2 - U ^ 2 * (η ^ 2 - 5) * (5 * η ^ 2 - 9) *
      (16 * V ^ 2 * r ^ 2 - U ^ 4) =
      (8 * V ^ 2 * r ^ 2 - U ^ 2 * (3 * η ^ 4 - 14 * η ^ 2 + 27)) ^ 2 := by
  dsimp
  ring

/-- On the explicit rooted sextuple, only the two displayed edges remain after the regular fifth. -/
theorem finish {a b c dp dm e f : ℚ}
    (hS : IsRationalDiophantineTuple ({a, b, c, dp, dm, e} : Finset ℚ))
    (hc : ({a, b, c, dp, dm, e} : Finset ℚ).card = 6)
    (hf : IsRegularFifth a b dp e f) (hf0 : f ≠ 0)
    (hfS : f ∉ ({a, b, c, dp, dm, e} : Finset ℚ))
    (hA : IsSquare (1 + dm * f)) (hB : IsSquare (1 + c * f)) :
    IsRationalDiophantineTuple (insert f {a, b, c, dp, dm, e}) ∧
      (insert f ({a, b, c, dp, dm, e} : Finset ℚ)).card = 7 := by
  refine ⟨insert_tuple hS hf0 ?_, by rw [Finset.card_insert_of_notMem hfS, hc]⟩
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h | h | h | h | h | h
  · subst q
    exact hf.compatible a (by simp)
  · subst q
    exact hf.compatible b (by simp)
  · subst q
    simpa [add_comm, mul_comm] using hB
  · subst q
    exact hf.compatible dp (by simp)
  · subst q
    simpa [add_comm, mul_comm] using hA
  · subst q
    exact hf.compatible e (by simp)

theorem control_A :
    1 + (-(298207 / 93840) : ℚ) * (-(692714880 / 72719353) : ℚ) =
      ((356401 / 63733) : ℚ) ^ 2 := by norm_num

theorem control_B :
    1 + (-(49300 / 6279) : ℚ) * (-(692714880 / 72719353) : ℚ) =
      (52198263049 / 688695049 : ℚ) := by norm_num

#print axioms ce_numerator
#print axioms finish
#print axioms control_A
#print axioms control_B

end AS039S3
