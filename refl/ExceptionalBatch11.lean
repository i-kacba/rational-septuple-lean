import Septuple.C0Census
import ExceptionalIdentities

/-! Generated constructive certificates for new four-mark configurations. -/
namespace ExceptionalRows
open Septuple.C0 DiophantineTuple

/-- **`C = 0` for census row `315,561,567,578`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0145)`, `R4(0356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_567_578 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₄ x₅ = 0)
    (hQ3 : R4 x₀ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0145 : R4 x₀ x₁ x₄ x₅ = 0 := hQ2
  have hc0356 : R4 x₀ x₃ x₅ x₆ = 0 := hQ3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0145_pr_ab := r4_pr_ab hc0145
  have c0145_pr_ac := r4_pr_ac hc0145
  have c0145_pr_ad := r4_pr_ad hc0145
  have c0356_pr_ab := r4_pr_ab hc0356
  have c0356_pr_ad := r4_pr_ad hc0356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a).mul c0356_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac).mul c0356_pr_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n34) n35) n36) n36) n46) n56) ?_
    convert ((((((b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n16) n24) n24) n25) n45) n56) ?_
    convert (((((((b12456_tp_ac).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,567,597`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0145)`, `R5(01236)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_567_597 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₂ x₃ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0145 : R4 x₀ x₁ x₄ x₅ = 0 := hQ2
  have hb01236 : R5 x₀ x₁ x₂ x₃ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0145_pr_ab := r4_pr_ab hc0145
  have c0145_pr_ac := r4_pr_ac hc0145
  have c0145_pr_ad := r4_pr_ad hc0145
  have b01236_tp_ad := r5_tp_ad hb01236
  have b01236_tp_ae := r5_tp_ae hb01236
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n25) n26) n34) n36) n46) n56) ?_
    convert (((((b12456_tp_ac).mul b12456_tp_bc).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul b01236_tp_ad using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n14) n23) n24) n35) n36) n45) n46) n56) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a).mul b01236_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n34) n35) n36) n36) n46) n56) ?_
    convert ((((((b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n16) n24) n24) n25) n45) n56) ?_
    convert (((((((b12456_tp_ac).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,567,602`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0145)`, `R5(01346)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_567_602 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₄ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0145 : R4 x₀ x₁ x₄ x₅ = 0 := hQ2
  have hb01346 : R5 x₀ x₁ x₃ x₄ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0145_pr_ab := r4_pr_ab hc0145
  have c0145_pr_ac := r4_pr_ac hc0145
  have c0145_pr_ad := r4_pr_ad hc0145
  have b01346_tp_ac := r5_tp_ac hb01346
  have b01346_tp_ae := r5_tp_ae hb01346
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n14) n15) n15) n16) n24) n24) n25) n26) n34) n35) n36) n36) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac).mul b01346_tp_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₃ x₄ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n14) n15) n16) n24) n34) n45) n46) n56) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_bc).mul c0124_tr_a).mul b01346_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n34) n35) n36) n36) n46) n56) ?_
    convert ((((((b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n16) n24) n24) n25) n45) n56) ?_
    convert (((((((b12456_tp_ac).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,567,603`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0145)`, `R5(01356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_567_603 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0145 : R4 x₀ x₁ x₄ x₅ = 0 := hQ2
  have hb01356 : R5 x₀ x₁ x₃ x₅ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0145_pr_ab := r4_pr_ab hc0145
  have c0145_pr_ac := r4_pr_ac hc0145
  have c0145_pr_ad := r4_pr_ad hc0145
  have b01356_tp_ac := r5_tp_ac hb01356
  have b01356_tp_ae := r5_tp_ae hb01356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab).mul b01356_tp_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n14) n15) n15) n16) n24) n24) n25) n26) n34) n35) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n34) n35) n36) n36) n46) n56) ?_
    convert ((((((b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n16) n24) n24) n25) n45) n56) ?_
    convert (((((((b12456_tp_ac).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,567,606`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0145)`, `R5(02346)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_567_606 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₄ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0145 : R4 x₀ x₁ x₄ x₅ = 0 := hQ2
  have hb02346 : R5 x₀ x₂ x₃ x₄ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0145_pr_ab := r4_pr_ab hc0145
  have c0145_pr_ac := r4_pr_ac hc0145
  have c0145_pr_ad := r4_pr_ad hc0145
  have b02346_tp_ac := r5_tp_ac hb02346
  have b02346_tp_ae := r5_tp_ae hb02346
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n24) n26) n35) n36) n46) n56) ?_
    convert ((((((b12456_tp_ad).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac).mul b02346_tp_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n23) n24) n24) n34) n35) n36) n45) n46) n56) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a).mul b02346_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n34) n35) n36) n36) n46) n56) ?_
    convert ((((((b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n16) n24) n24) n25) n45) n56) ?_
    convert (((((((b12456_tp_ac).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,567,607`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0145)`, `R5(02356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_567_607 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0145 : R4 x₀ x₁ x₄ x₅ = 0 := hQ2
  have hb02356 : R5 x₀ x₂ x₃ x₅ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0145_pr_ab := r4_pr_ab hc0145
  have c0145_pr_ac := r4_pr_ac hc0145
  have c0145_pr_ad := r4_pr_ad hc0145
  have b02356_tp_ac := r5_tp_ac hb02356
  have b02356_tp_ae := r5_tp_ae hb02356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n15) n16) n23) n24) n24) n25) n26) n34) n35) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n24) n25) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n34) n35) n36) n36) n46) n56) ?_
    convert ((((((b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n16) n24) n24) n25) n45) n56) ?_
    convert (((((((b12456_tp_ac).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0145_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n45) n46) n56) ?_
    convert (((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0145_pr_ab).mul c0145_pr_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,569,576`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0156)`, `R4(0345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_569_576 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₅ x₆ = 0)
    (hQ3 : R4 x₀ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0156 : R4 x₀ x₁ x₅ x₆ = 0 := hQ2
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0156_pr_ab := r4_pr_ab hc0156
  have c0156_pr_ac := r4_pr_ac hc0156
  have c0156_pr_ad := r4_pr_ad hc0156
  have c0345_pr_ab := r4_pr_ab hc0345
  have c0345_pr_ac := r4_pr_ac hc0345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0156_pr_ad).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0156_pr_ab).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n15) n15) n16) n24) n24) n34) n35) n36) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0156_pr_ab).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n12) n14) n24) n35) n56) ?_
    convert (((((b13456_tp_ac).mul c0124_pr_ab).mul c0124_pr_ad).mul c0124_tr_a).mul c0156_pr_ab).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,569,596`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0156)`, `R5(01235)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_569_596 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₅ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₂ x₃ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0156 : R4 x₀ x₁ x₅ x₆ = 0 := hQ2
  have hb01235 : R5 x₀ x₁ x₂ x₃ x₅ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0156_pr_ab := r4_pr_ab hc0156
  have c0156_pr_ac := r4_pr_ac hc0156
  have c0156_pr_ad := r4_pr_ad hc0156
  have b01235_tp_ad := r5_tp_ad hb01235
  have b01235_tp_ae := r5_tp_ae hb01235
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n34) n35) n36) n36) n46) n56) ?_
    convert (((((b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n14) n23) n24) n35) n36) n45) n46) n56) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a).mul b01235_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n13) n14) n15) n16) n23) n24) n24) n35) n36) n45) n46) n56) n56) n56) ?_
    convert ((((((((((b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul b01235_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n13) n14) n16) n23) n24) n24) n35) n36) n45) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul b01235_tp_ae using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n12) n13) n14) n23) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a).mul c0156_pr_ac).mul b01235_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n13) n14) n15) n16) n23) n24) n24) n34) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul b01235_tp_ae using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n12) n13) n14) n15) n16) n23) n24) n25) n34) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ad).mul c0124_tr_a).mul c0156_pr_ac).mul b01235_tp_ae using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n13) n14) n15) n16) n23) n24) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul b01235_tp_ae using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n12) n13) n14) n15) n16) n23) n24) n25) n26) n34) n45) n46) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0124_tr_a).mul c0156_pr_ac).mul b01235_tp_ae using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,569,601`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0156)`, `R5(01345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_569_601 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₅ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0156 : R4 x₀ x₁ x₅ x₆ = 0 := hQ2
  have hb01345 : R5 x₀ x₁ x₃ x₄ x₅ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0156_pr_ab := r4_pr_ab hc0156
  have c0156_pr_ac := r4_pr_ac hc0156
  have c0156_pr_ad := r4_pr_ad hc0156
  have b01345_tp_ab := r5_tp_ab hb01345
  have b01345_tp_ac := r5_tp_ac hb01345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a).mul c0156_pr_ab).mul b01345_tp_ab).mul b01345_tp_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n34) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ad).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n24) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n24) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul c0124_tr_a).mul c0156_pr_ab).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n24) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n24) n25) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a).mul c0156_pr_ab).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a).mul c0156_pr_ab).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,569,603`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0156)`, `R5(01356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_569_603 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₅ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0156 : R4 x₀ x₁ x₅ x₆ = 0 := hQ2
  have hb01356 : R5 x₀ x₁ x₃ x₅ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0156_pr_ab := r4_pr_ab hc0156
  have c0156_pr_ac := r4_pr_ac hc0156
  have c0156_pr_ad := r4_pr_ad hc0156
  have b01356_tp_ac := r5_tp_ac hb01356
  have b01356_tp_ad := r5_tp_ad hb01356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul b01356_tp_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n14) n15) n16) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_tr_a).mul b01356_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n13) n14) n15) n15) n16) n16) n24) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul b01356_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n13) n14) n15) n16) n16) n24) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul b01356_tp_ad using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n12) n13) n14) n15) n16) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_tr_a).mul c0156_pr_ac).mul b01356_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n13) n14) n15) n15) n16) n16) n24) n24) n26) n34) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul b01356_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n12) n13) n14) n15) n15) n16) n16) n24) n24) n34) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul c0124_tr_a).mul c0156_pr_ac).mul b01356_tp_ad using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n13) n14) n16) n24) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul b01356_tp_ad using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n12) n13) n14) n16) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a).mul c0156_pr_ac).mul b01356_tp_ad using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,569,605`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0156)`, `R5(02345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_569_605 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₅ x₆ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0156 : R4 x₀ x₁ x₅ x₆ = 0 := hQ2
  have hb02345 : R5 x₀ x₂ x₃ x₄ x₅ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0156_pr_ab := r4_pr_ab hc0156
  have c0156_pr_ac := r4_pr_ac hc0156
  have c0156_pr_ad := r4_pr_ad hc0156
  have b02345_tp_ab := r5_tp_ab hb02345
  have b02345_tp_ac := r5_tp_ac hb02345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n14) n15) n16) n24) n24) n24) n25) n34) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ad).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ab).mul b02345_tp_ab).mul b02345_tp_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n14) n15) n16) n24) n24) n34) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_bc).mul b13456_tp_ad).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul b02345_tp_ab using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n12) n14) n15) n24) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ac).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ad).mul b02345_tp_ab using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n12) n14) n24) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ac).mul c0124_pr_ac).mul c0124_tr_a).mul b02345_tp_ab using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n14) n15) n24) n24) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ab).mul b12456_tp_bc).mul b13456_tp_ad).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ab).mul b02345_tp_ab using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n12) n14) n24) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ac).mul c0124_tr_a).mul b02345_tp_ab using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n14) n14) n24) n25) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ab).mul b12456_tp_ac).mul b13456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ab).mul b02345_tp_ab using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n12) n14) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ac).mul c0124_tr_a).mul b02345_tp_ab using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n14) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ab).mul b02345_tp_ab using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,569,607`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0156)`, `R5(02356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_569_607 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₁ x₅ x₆ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0156 : R4 x₀ x₁ x₅ x₆ = 0 := hQ2
  have hb02356 : R5 x₀ x₂ x₃ x₅ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0156_pr_ab := r4_pr_ab hc0156
  have c0156_pr_ac := r4_pr_ac hc0156
  have c0156_pr_ad := r4_pr_ad hc0156
  have b02356_tp_ac := r5_tp_ac hb02356
  have b02356_tp_ad := r5_tp_ad hb02356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_pr_ac).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n15) n16) n23) n24) n24) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n14) n15) n15) n16) n23) n24) n24) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((b12456_tp_ab).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n24) n25) n26) n35) n36) n45) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n14) n15) n16) n23) n24) n24) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n12) n14) n15) n15) n16) n23) n24) n24) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a).mul c0156_pr_ac).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n14) n15) n16) n23) n24) n24) n26) n34) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n12) n14) n15) n16) n23) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0124_tr_a).mul c0156_pr_ac).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_bc).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n14) n15) n16) n23) n24) n24) n25) n26) n34) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_bc).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n12) n14) n15) n16) n23) n24) n25) n26) n34) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_bc).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ad).mul c0124_tr_a).mul c0156_pr_ac).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,576,577`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0345)`, `R4(0346)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_576_577 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₃ x₄ x₅ = 0)
    (hQ3 : R4 x₀ x₃ x₄ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ2
  have hc0346 : R4 x₀ x₃ x₄ x₆ = 0 := hQ3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0345_pr_ab := r4_pr_ab hc0345
  have c0345_pr_ac := r4_pr_ac hc0345
  have c0345_pr_ad := r4_pr_ad hc0345
  have c0345_tr_a := r4_tr_a hc0345
  have c0346_pr_ad := r4_pr_ad hc0346
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ac).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a).mul c0346_pr_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n24) n25) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n25) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,576,578`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0345)`, `R4(0356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_576_578 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₃ x₄ x₅ = 0)
    (hQ3 : R4 x₀ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ2
  have hc0356 : R4 x₀ x₃ x₅ x₆ = 0 := hQ3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0345_pr_ab := r4_pr_ab hc0345
  have c0345_pr_ac := r4_pr_ac hc0345
  have c0345_pr_ad := r4_pr_ad hc0345
  have c0345_tr_a := r4_tr_a hc0345
  have c0356_pr_ad := r4_pr_ad hc0356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ac).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n35) n36) n56) ?_
    convert (((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac).mul c0356_pr_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n24) n25) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n25) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,576,579`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0345)`, `R4(0456)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_576_579 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₃ x₄ x₅ = 0)
    (hQ3 : R4 x₀ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ2
  have hc0456 : R4 x₀ x₄ x₅ x₆ = 0 := hQ3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0345_pr_ab := r4_pr_ab hc0345
  have c0345_pr_ac := r4_pr_ac hc0345
  have c0345_pr_ad := r4_pr_ad hc0345
  have c0345_tr_a := r4_tr_a hc0345
  have c0456_pr_ad := r4_pr_ad hc0456
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ac).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0456_pr_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n24) n25) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n25) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,576,597`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0345)`, `R5(01236)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_576_597 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₂ x₃ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ2
  have hb01236 : R5 x₀ x₁ x₂ x₃ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0345_pr_ab := r4_pr_ab hc0345
  have c0345_pr_ac := r4_pr_ac hc0345
  have c0345_pr_ad := r4_pr_ad hc0345
  have c0345_tr_a := r4_tr_a hc0345
  have b01236_tp_ae := r5_tp_ae hb01236
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ac).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n14) n23) n24) n35) n36) n45) n46) n56) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a).mul b01236_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n24) n25) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n25) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,576,599`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0345)`, `R5(01246)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_576_599 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₂ x₄ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ2
  have hb01246 : R5 x₀ x₁ x₂ x₄ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0345_pr_ab := r4_pr_ab hc0345
  have c0345_pr_ac := r4_pr_ac hc0345
  have c0345_pr_ad := r4_pr_ad hc0345
  have c0345_tr_a := r4_tr_a hc0345
  have b01246_tp_ae := r5_tp_ae hb01246
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ac).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄) (mul_ne_zero (mul_ne_zero (n12) n14) n24) ?_
    convert (c0124_tr_a).mul b01246_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n24) n25) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n25) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,576,600`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0345)`, `R5(01256)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_576_600 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₂ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ2
  have hb01256 : R5 x₀ x₁ x₂ x₅ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0345_pr_ab := r4_pr_ab hc0345
  have c0345_pr_ac := r4_pr_ac hc0345
  have c0345_pr_ad := r4_pr_ad hc0345
  have c0345_tr_a := r4_tr_a hc0345
  have b01256_tp_ae := r5_tp_ae hb01256
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ac).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n34) n35) n36) n36) n46) n56) ?_
    convert (((((b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a).mul b01256_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n24) n25) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n25) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,576,602`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0345)`, `R5(01346)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_576_602 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₄ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ2
  have hb01346 : R5 x₀ x₁ x₃ x₄ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0345_pr_ab := r4_pr_ab hc0345
  have c0345_pr_ac := r4_pr_ac hc0345
  have c0345_pr_ad := r4_pr_ad hc0345
  have c0345_tr_a := r4_tr_a hc0345
  have b01346_tp_ae := r5_tp_ae hb01346
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ac).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₃ x₄ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n14) n15) n16) n24) n34) n45) n46) n56) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_bc).mul c0124_tr_a).mul b01346_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n24) n25) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n25) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `315,561,576,603`**: DKMS star `D(0;123)`, `R4(0124)`, `R4(0345)`, `R5(01356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_315_561_576_603 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hD0_12 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hD0_13 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hD0_23 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hQ1 : R4 x₀ x₁ x₂ x₄ = 0)
    (hQ2 : R4 x₀ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hD0_12
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hD0_13
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hD0_23
  have hc0124 : R4 x₀ x₁ x₂ x₄ = 0 := hQ1
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ2
  have hb01356 : R5 x₀ x₁ x₃ x₅ x₆ = 0 := hF3
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have b12456_tp_bc := r5_tp_bc hb12456
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have c0124_pr_ab := r4_pr_ab hc0124
  have c0124_pr_ac := r4_pr_ac hc0124
  have c0124_pr_ad := r4_pr_ad hc0124
  have c0124_tr_a := r4_tr_a hc0124
  have c0345_pr_ab := r4_pr_ab hc0345
  have c0345_pr_ac := r4_pr_ac hc0345
  have c0345_pr_ad := r4_pr_ad hc0345
  have c0345_tr_a := r4_tr_a hc0345
  have b01356_tp_ae := r5_tp_ae hb01356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ab).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ac).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n45) n46) n46) n56) ?_
    convert ((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n14) n15) n15) n16) n24) n24) n25) n26) n34) n35) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n35) n36) n56) ?_
    convert ((b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n15) n15) n16) n24) n25) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n16) n24) n24) n25) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n24) n25) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b13456_tp_ac).mul b13456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n45) n46) n56) n56) ?_
    convert ((((b12456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n25) n26) n34) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) n56) ?_
    convert (((((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n15) n16) n24) n24) n26) n34) n35) n36) n46) n56) n56) ?_
    convert ((((((((b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_bc).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n15) n24) n25) n26) n34) n35) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_pr_ad).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n12) n14) n24) n35) n36) n56) ?_
    convert ((((b13456_tp_ac).mul b23456_tp_ac).mul c0124_pr_ad).mul c0124_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n25) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b12456_tp_ae).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n24) n25) n26) n34) n36) n46) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b13456_tp_ad).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((b12456_tp_ab).mul b12456_tp_ae).mul b12456_tp_bc).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0124_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n15) n16) n24) n24) n25) n26) n45) n46) n56) ?_
    convert (((((b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad).mul b12456_tp_ae).mul b12456_tp_bc).mul c0124_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

end ExceptionalRows
