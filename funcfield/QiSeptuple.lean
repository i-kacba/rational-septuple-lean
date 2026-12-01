import Mathlib

/-!
rStation paper 21, Section 6: the set i*{q_0,...,q_6} below is a Diophantine septuple over Q(i).
For x = i*q, y = i*r one has x*y + 1 = 1 - q*r, a rational number; it is a square in Q(i) iff it is
plus or minus a rational square. Each theorem gives the explicit rational square root s with
1 - q_a*q_b = s^2 or 1 - q_a*q_b = -s^2 (the latter is (i*s)^2). The q_a are distinct and nonzero.
-/

namespace FuncField.QiSeptuple

theorem pair_01 : (1 : ℚ) - (9/10) * (25/24) = (1/4 : ℚ)^2 := by norm_num
theorem pair_02 : (1 : ℚ) - (9/10) * (16/15) = (1/5 : ℚ)^2 := by norm_num
theorem pair_03 : (1 : ℚ) - (9/10) * (480704/547215) = (437/955 : ℚ)^2 := by norm_num
theorem pair_04 : (1 : ℚ) - (9/10) * (3296631/3433960) = (2161/5860 : ℚ)^2 := by norm_num
theorem pair_05 : (1 : ℚ) - (9/10) * (450450/516961) = (334/719 : ℚ)^2 := by norm_num
theorem pair_06 : (1 : ℚ) - (9/10) * (1374025/1236696) = (7/908 : ℚ)^2 := by norm_num
theorem pair_12 : (1 : ℚ) - (25/24) * (16/15) = -((1/3 : ℚ)^2) := by norm_num
theorem pair_13 : (1 : ℚ) - (25/24) * (480704/547215) = (167/573 : ℚ)^2 := by norm_num
theorem pair_14 : (1 : ℚ) - (25/24) * (3296631/3433960) = -((7/2344 : ℚ)^2) := by norm_num
theorem pair_15 : (1 : ℚ) - (25/24) * (450450/516961) = (437/1438 : ℚ)^2 := by norm_num
theorem pair_16 : (1 : ℚ) - (25/24) * (1374025/1236696) = -((2161/5448 : ℚ)^2) := by norm_num
theorem pair_23 : (1 : ℚ) - (16/15) * (480704/547215) = (719/2865 : ℚ)^2 := by norm_num
theorem pair_24 : (1 : ℚ) - (16/15) * (3296631/3433960) = -((227/1465 : ℚ)^2) := by norm_num
theorem pair_25 : (1 : ℚ) - (16/15) * (450450/516961) = (191/719 : ℚ)^2 := by norm_num
theorem pair_26 : (1 : ℚ) - (16/15) * (1374025/1236696) = -((293/681 : ℚ)^2) := by norm_num
theorem pair_34 : (1 : ℚ) - (480704/547215) * (3296631/3433960) = (110757/279815 : ℚ)^2 := by norm_num
theorem pair_35 : (1 : ℚ) - (480704/547215) * (450450/516961) = (66511/137329 : ℚ)^2 := by norm_num
theorem pair_36 : (1 : ℚ) - (480704/547215) * (1374025/1236696) = (20149/130071 : ℚ)^2 := by norm_num
theorem pair_45 : (1 : ℚ) - (3296631/3433960) * (450450/516961) = (170369/421334 : ℚ)^2 := by norm_num
theorem pair_46 : (1 : ℚ) - (3296631/3433960) * (1374025/1236696) = -((137329/532088 : ℚ)^2) := by norm_num
theorem pair_56 : (1 : ℚ) - (450450/516961) * (1374025/1236696) = (58301/326426 : ℚ)^2 := by norm_num

theorem distinct_nonzero : List.Nodup [(9/10 : ℚ), (25/24 : ℚ), (16/15 : ℚ), (480704/547215 : ℚ), (3296631/3433960 : ℚ), (450450/516961 : ℚ), (1374025/1236696 : ℚ)] ∧ ∀ q ∈ [(9/10 : ℚ), (25/24 : ℚ), (16/15 : ℚ), (480704/547215 : ℚ), (3296631/3433960 : ℚ), (450450/516961 : ℚ), (1374025/1236696 : ℚ)], q ≠ 0 := by
  constructor
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; norm_num
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil] at hq; rcases hq with h|h|h|h|h|h|h|h <;> (try subst h) <;> norm_num at *

end FuncField.QiSeptuple
