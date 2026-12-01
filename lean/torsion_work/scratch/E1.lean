import Mathlib

instance : Fact (Nat.Prime 673) := ⟨by norm_num⟩

set_option maxRecDepth 100000 in
example : ((5 : ZMod 673)) ^ (673 / 2) ≠ 1 := by decide

/-- Nat-level route: compute the power with `norm_num`. -/
example : ((5 : ZMod 673)) ^ (673 / 2) ≠ 1 := by
  have h : ((5 : ZMod 673)) ^ (673 / 2) = ((5 ^ 336 % 673 : ℕ) : ZMod 673) := by
    rw [ZMod.natCast_mod]
    push_cast
    norm_num
  rw [h]
  norm_num
  decide
