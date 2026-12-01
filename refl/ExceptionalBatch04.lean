import Septuple.C0Census
import ExceptionalIdentities

/-! Generated constructive certificates for new four-mark configurations. -/
namespace ExceptionalRows
open Septuple.C0 DiophantineTuple

/-- **`C = 0` for census row `0,564,601,607`**: Piezas `P(0;12;34|56)`, `R4(0134)`, `R5(01345)`, `R5(02356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_564_601_607 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₄ = 0)
    (hF2 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0134 : R4 x₀ x₁ x₃ x₄ = 0 := hQ1
  have hb01345 : R5 x₀ x₁ x₃ x₄ x₅ = 0 := hF2
  have hb02356 : R5 x₀ x₂ x₃ x₅ x₆ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0134_pr_ab := r4_pr_ab hc0134
  have c0134_pr_ac := r4_pr_ac hc0134
  have c0134_pr_ad := r4_pr_ad hc0134
  have b01345_tp_ab := r5_tp_ab hb01345
  have b01345_tp_ac := r5_tp_ac hb01345
  have b01345_tp_ae := r5_tp_ae hb01345
  have b02356_tp_ab := r5_tp_ab hb02356
  have b02356_tp_ac := r5_tp_ac hb02356
  have b02356_tp_ae := r5_tp_ae hb02356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₃ x₄) (n34) ?_
    convert (s34_0).mul c0134_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n15) n16) n25) n26) n34) n34) n34) n35) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ab).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n25) n26) n34) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b23456_tp_ae).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n13) n14) n25) n26) n34) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul c0134_pr_ad).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n15) n16) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b01345_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n14) n15) n23) n25) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s56_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0134_pr_ab).mul b01345_tp_ab).mul b01345_tp_ac).mul b02356_tp_ac).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n25) n26) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n15) n16) n25) n26) n34) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n16) n34) n34) n35) n45) n56) ?_
    convert ((((s56_0).mul b13456_tp_ae).mul b13456_tp_bc).mul c0134_pr_ab).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n34) n34) n35) n45) ?_
    convert (((s34_0).mul b13456_tp_ae).mul c0134_pr_ab).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n25) n26) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n15) n16) n25) n26) n34) n34) n34) n35) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul c0134_pr_ab).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n34) n34) n35) n45) ?_
    convert (((s34_0).mul b23456_tp_ae).mul c0134_pr_ab).mul b01345_tp_ab using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n15) n16) n34) n45) n56) ?_
    convert ((((s56_0).mul b13456_tp_ae).mul b13456_tp_bc).mul c0134_pr_ac).mul b01345_tp_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n15) n25) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ad).mul b23456_tp_ae).mul b01345_tp_ac).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n14) n15) n16) n34) n34) n35) n45) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ae).mul b13456_tp_bc).mul c0134_pr_ab).mul c0134_pr_ac).mul b01345_tp_ab).mul b01345_tp_ac using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n14) n15) n16) n25) n26) n34) n34) n34) n35) n35) n36) n45) n45) n56) n56) ?_
    convert (((((((((s56_0).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ab).mul b01345_tp_ab).mul b01345_tp_ac).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,564,603,605`**: Piezas `P(0;12;34|56)`, `R4(0134)`, `R5(01356)`, `R5(02345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_564_603_605 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₄ = 0)
    (hF2 : R5 x₀ x₁ x₃ x₅ x₆ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0134 : R4 x₀ x₁ x₃ x₄ = 0 := hQ1
  have hb01356 : R5 x₀ x₁ x₃ x₅ x₆ = 0 := hF2
  have hb02345 : R5 x₀ x₂ x₃ x₄ x₅ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0134_pr_ab := r4_pr_ab hc0134
  have c0134_pr_ac := r4_pr_ac hc0134
  have c0134_pr_ad := r4_pr_ad hc0134
  have b01356_tp_ab := r5_tp_ab hb01356
  have b01356_tp_ad := r5_tp_ad hb01356
  have b01356_tp_ae := r5_tp_ae hb01356
  have b02345_tp_ab := r5_tp_ab hb02345
  have b02345_tp_ac := r5_tp_ac hb02345
  have b02345_tp_ad := r5_tp_ad hb02345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₃ x₄) (n34) ?_
    convert (s34_0).mul c0134_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n14) n34) n35) n36) n56) ?_
    convert ((((s34_0).mul b13456_tp_ac).mul c0134_pr_ab).mul c0134_pr_ac).mul b01356_tp_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0134_pr_ab).mul c0134_pr_ad).mul b01356_tp_ab using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n16) n23) n25) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ad).mul c0134_pr_ad).mul b01356_tp_ad).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n13) n15) n16) n23) n25) n34) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((((s56_0).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0134_pr_ab).mul c0134_pr_ad).mul b01356_tp_ab).mul b01356_tp_ae).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0134_pr_ab).mul b01356_tp_ab using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n34) n35) n36) n56) ?_
    convert (((s34_0).mul b13456_tp_ac).mul c0134_pr_ab).mul b01356_tp_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n16) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) n56) ?_
    convert ((((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul c0134_pr_ab).mul b01356_tp_ab using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n34) n35) n36) n56) ?_
    convert (((s34_0).mul b23456_tp_ac).mul c0134_pr_ab).mul b01356_tp_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n15) n16) n23) n24) n25) n34) n34) n35) n35) n36) n36) n45) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n15) n16) n24) n25) n34) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert ((((((((s56_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0134_pr_ac).mul b02345_tp_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n14) n15) n16) n24) n25) n34) n34) n34) n35) n35) n36) n36) n45) n46) n56) n56) ?_
    convert ((((((((((s34_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0134_pr_ab).mul c0134_pr_ac).mul b01356_tp_ab).mul b02345_tp_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n16) n23) n25) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0134_pr_ad).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₃ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n13) n23) n25) n34) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((s56_0).mul b13456_tp_ab).mul b23456_tp_ab).mul b23456_tp_ad).mul c0134_pr_ab).mul c0134_pr_ad).mul b01356_tp_ab).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,564,605,606`**: Piezas `P(0;12;34|56)`, `R4(0134)`, `R5(02345)`, `R5(02346)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_564_605_606 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₄ = 0)
    (hF2 : R5 x₀ x₂ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₄ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0134 : R4 x₀ x₁ x₃ x₄ = 0 := hQ1
  have hb02345 : R5 x₀ x₂ x₃ x₄ x₅ = 0 := hF2
  have hb02346 : R5 x₀ x₂ x₃ x₄ x₆ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0134_pr_ab := r4_pr_ab hc0134
  have c0134_pr_ac := r4_pr_ac hc0134
  have c0134_pr_ad := r4_pr_ad hc0134
  have b02345_tp_ab := r5_tp_ab hb02345
  have b02345_tp_ac := r5_tp_ac hb02345
  have b02345_tp_ad := r5_tp_ad hb02345
  have b02345_tp_ae := r5_tp_ae hb02345
  have b02346_tp_ac := r5_tp_ac hb02346
  have b02346_tp_ae := r5_tp_ae hb02346
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₃ x₄) (n34) ?_
    convert (s34_0).mul c0134_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n24) n25) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02345_tp_ac).mul b02346_tp_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n13) n15) n16) n24) n25) n26) n34) n34) n34) n35) n36) n45) n45) n46) n46) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ad).mul b02345_tp_ac).mul b02346_tp_ac using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n23) n24) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n23) n24) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b02346_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n15) n16) n24) n25) n26) n34) n34) n34) n35) n36) n45) n45) n46) n46) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b23456_tp_ae).mul b02345_tp_ac).mul b02346_tp_ac using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n24) n25) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b13456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul b02345_tp_ac).mul b02346_tp_ac using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n16) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) n56) ?_
    convert ((((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n15) n16) n24) n25) n26) n34) n34) n34) n35) n36) n45) n45) n46) n46) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul b23456_tp_ae).mul b02345_tp_ac).mul b02346_tp_ac using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n24) n25) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b23456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul b02345_tp_ac).mul b02346_tp_ac using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n15) n16) n23) n24) n25) n34) n34) n35) n35) n36) n36) n45) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n15) n16) n24) n25) n34) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert ((((((((s56_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0134_pr_ac).mul b02345_tp_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((((s56_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0134_pr_ac).mul b02346_tp_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n16) n23) n25) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0134_pr_ad).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n23) n24) n25) n26) n34) n35) n45) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ab).mul b23456_tp_ab).mul b23456_tp_ae).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad).mul b02346_tp_ac using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,564,605,607`**: Piezas `P(0;12;34|56)`, `R4(0134)`, `R5(02345)`, `R5(02356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_564_605_607 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₄ = 0)
    (hF2 : R5 x₀ x₂ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0134 : R4 x₀ x₁ x₃ x₄ = 0 := hQ1
  have hb02345 : R5 x₀ x₂ x₃ x₄ x₅ = 0 := hF2
  have hb02356 : R5 x₀ x₂ x₃ x₅ x₆ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0134_pr_ab := r4_pr_ab hc0134
  have c0134_pr_ac := r4_pr_ac hc0134
  have c0134_pr_ad := r4_pr_ad hc0134
  have b02345_tp_ab := r5_tp_ab hb02345
  have b02345_tp_ac := r5_tp_ac hb02345
  have b02345_tp_ad := r5_tp_ad hb02345
  have b02345_tp_ae := r5_tp_ae hb02345
  have b02356_tp_ab := r5_tp_ab hb02356
  have b02356_tp_ae := r5_tp_ae hb02356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₃ x₄) (n34) ?_
    convert (s34_0).mul c0134_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₄ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n04) n13) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ad).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad).mul b02356_tp_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n03) n14) n15) n16) n23) n24) n25) n34) n34) n35) n35) n35) n36) n36) n45) n45) n46) n56) n56) n56) ?_
    convert (((((((((((s56_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad).mul b02356_tp_ab using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n23) n24) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n03) n14) n15) n16) n23) n24) n25) n34) n34) n35) n35) n35) n36) n36) n45) n45) n46) n56) n56) n56) ?_
    convert (((((((((((s56_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul b02345_tp_ab).mul b02345_tp_ac).mul b02356_tp_ab).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n03) n04) n14) n15) n16) n23) n24) n25) n34) n34) n35) n35) n35) n36) n36) n45) n45) n46) n56) n56) n56) ?_
    convert ((((((((((((s56_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad).mul b02356_tp_ab using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n03) n04) n13) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad).mul b02356_tp_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n16) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) n56) ?_
    convert ((((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n03) n04) n13) n14) n15) n16) n24) n25) n34) n34) n35) n35) n35) n36) n36) n45) n45) n46) n56) n56) n56) ?_
    convert ((((((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad).mul b02356_tp_ab using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n03) n04) n13) n14) n23) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad).mul b02356_tp_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n15) n16) n23) n24) n25) n34) n34) n35) n35) n36) n36) n45) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n13) n14) n23) n24) n25) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0134_pr_ac).mul c0134_pr_ad).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n15) n16) n24) n25) n34) n34) n35) n36) n36) n45) n46) n56) n56) ?_
    convert ((((((((s56_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0134_pr_ac).mul b02345_tp_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n04) n13) n15) n16) n23) n25) n34) n34) n34) n35) n35) n36) n45) n45) n46) n46) n56) n56) ?_
    convert ((((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0134_pr_ad).mul b02345_tp_ab).mul b02345_tp_ad).mul b02356_tp_ab using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n16) n23) n25) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0134_pr_ad).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₃ * q x₁ x₄ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n03) n14) n24) n25) n34) n35) n35) n36) n36) n45) n56) n56) ?_
    convert (((((((s56_0).mul b13456_tp_ac).mul b23456_tp_ac).mul b23456_tp_ad).mul c0134_pr_ac).mul b02345_tp_ab).mul b02345_tp_ac).mul b02356_tp_ab using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,564,607,610`**: Piezas `P(0;12;34|56)`, `R4(0134)`, `R5(02356)`, `R5(12345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_564_607_610 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₄ = 0)
    (hF2 : R5 x₀ x₂ x₃ x₅ x₆ = 0)
    (hF3 : R5 x₁ x₂ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0134 : R4 x₀ x₁ x₃ x₄ = 0 := hQ1
  have hb02356 : R5 x₀ x₂ x₃ x₅ x₆ = 0 := hF2
  have hb12345 : R5 x₁ x₂ x₃ x₄ x₅ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0134_pr_ab := r4_pr_ab hc0134
  have c0134_pr_ac := r4_pr_ac hc0134
  have c0134_pr_ad := r4_pr_ad hc0134
  have b02356_tp_ab := r5_tp_ab hb02356
  have b02356_tp_ac := r5_tp_ac hb02356
  have b02356_tp_ad := r5_tp_ad hb02356
  have b02356_tp_ae := r5_tp_ae hb02356
  have b12345_tp_ab := r5_tp_ab hb12345
  have b12345_tp_ac := r5_tp_ac hb12345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₃ x₄) (n34) ?_
    convert (s34_0).mul c0134_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n15) n16) n25) n26) n34) n34) n34) n35) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ab).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n25) n26) n34) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b23456_tp_ae).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n13) n14) n25) n26) n34) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul c0134_pr_ad).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n15) n16) n23) n24) n25) n26) n34) n34) n34) n35) n35) n36) n36) n45) n45) n45) n46) n46) n56) n56) ?_
    convert (((((((((((s12_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul b02356_tp_ad).mul b12345_tp_ab).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n13) n14) n15) n16) n23) n24) n25) n25) n26) n34) n34) n34) n35) n35) n35) n36) n36) n45) n45) n45) n46) n46) n56) n56) n56) ?_
    convert ((((((((((((((s12_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ac).mul b02356_tp_ae).mul b12345_tp_ab).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n25) n26) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n15) n16) n25) n26) n34) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n16) n34) n34) n35) n45) n56) ?_
    convert (((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ae).mul b13456_tp_bc).mul b12345_tp_ab using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n34) n35) n45) ?_
    convert ((s12_0).mul b13456_tp_ae).mul b12345_tp_ab using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n25) n26) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n14) n15) n16) n25) n26) n34) n34) n34) n35) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n15) n16) n34) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b12345_tp_ab using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n34) n35) n45) ?_
    convert ((s12_0).mul b23456_tp_ae).mul b12345_tp_ab using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n24) n25) n34) n36) n45) n46) n56) ?_
    convert ((((s34_0).mul b13456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n13) n14) n15) n16) n24) n25) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) n56) ?_
    convert ((((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ac).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s12_0).mul b13456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul b12345_tp_ab).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n13) n14) n24) n25) n26) n34) n35) n35) n36) n45) n45) n56) n56) ?_
    convert ((((((((s12_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul b23456_tp_ae).mul c0134_pr_ac).mul b02356_tp_ac).mul b12345_tp_ab).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,566,573`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0136)`, `R4(0245)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_566_573 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₁ x₃ x₆ = 0)
    (hQ3 : R4 x₀ x₂ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0136 : R4 x₀ x₁ x₃ x₆ = 0 := hQ2
  have hc0245 : R4 x₀ x₂ x₄ x₅ = 0 := hQ3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0136_pr_ab := r4_pr_ab hc0136
  have c0136_pr_ad := r4_pr_ad hc0136
  have c0245_pr_ab := r4_pr_ab hc0245
  have c0245_pr_ac := r4_pr_ac hc0245
  have c0245_tr_a := r4_tr_a hc0245
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n25) n34) n34) n35) n36) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0136_pr_ab).mul c0245_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul c0135_pr_ab).mul c0135_tr_a).mul c0136_pr_ab).mul c0245_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0135_pr_ac).mul c0135_tr_a).mul c0245_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ac).mul c0135_tr_a).mul c0245_pr_ac).mul c0245_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0135_pr_ad).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0136_pr_ab).mul c0136_pr_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n35) n36) n56) ?_
    convert (((s56_0).mul b13456_tp_ac).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n24) n25) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s34_0).mul b13456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0135_tr_a).mul c0245_tr_a using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n24) n25) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0135_tr_a).mul c0245_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n35) n36) n56) ?_
    convert (((s56_0).mul b23456_tp_ac).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n24) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ac).mul c0135_tr_a).mul c0245_tr_a using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n24) n25) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0245_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n24) n25) n34) n34) n35) n36) n36) n45) n46) n56) ?_
    convert (((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0135_pr_ab).mul c0136_pr_ab).mul c0245_tr_a using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n25) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul c0245_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n34) n35) n36) n46) n56) ?_
    convert ((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul c0135_pr_ab).mul c0135_tr_a).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,566,595`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0136)`, `R5(01234)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_566_595 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₁ x₃ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₂ x₃ x₄ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0136 : R4 x₀ x₁ x₃ x₆ = 0 := hQ2
  have hb01234 : R5 x₀ x₁ x₂ x₃ x₄ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0136_pr_ab := r4_pr_ab hc0136
  have c0136_pr_ad := r4_pr_ad hc0136
  have b01234_tp_ab := r5_tp_ab hb01234
  have b01234_tp_ac := r5_tp_ac hb01234
  have b01234_tp_ae := r5_tp_ae hb01234
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n23) n24) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n15) n16) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b01234_tp_ac using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n23) n24) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b23456_tp_ab).mul b23456_tp_ac).mul c0135_pr_ac).mul c0135_tr_a).mul c0136_pr_ab).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n23) n45) n46) n56) ?_
    convert (((s12_0).mul b13456_tp_ab).mul b23456_tp_ab).mul b01234_tp_ae using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0135_pr_ad).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0136_pr_ab).mul c0136_pr_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n35) n36) n56) ?_
    convert (((s56_0).mul b13456_tp_ac).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n23) n24) n34) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b23456_tp_ab).mul b23456_tp_ac).mul c0135_tr_a).mul c0136_pr_ab).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n23) n24) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0135_tr_a).mul c0136_pr_ab).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n35) n36) n56) ?_
    convert (((s56_0).mul b23456_tp_ac).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n23) n24) n34) n34) n35) n36) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0135_tr_a).mul c0136_pr_ab).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n23) n24) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_tr_a).mul c0136_pr_ab).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n23) n24) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0135_pr_ab).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n23) n24) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0136_pr_ab).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n34) n35) n36) n46) n56) ?_
    convert ((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul c0135_pr_ab).mul c0135_tr_a).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,566,608`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0136)`, `R5(02456)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_566_608 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₁ x₃ x₆ = 0)
    (hF3 : R5 x₀ x₂ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0136 : R4 x₀ x₁ x₃ x₆ = 0 := hQ2
  have hb02456 : R5 x₀ x₂ x₄ x₅ x₆ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0136_pr_ab := r4_pr_ab hc0136
  have c0136_pr_ad := r4_pr_ad hc0136
  have b02456_tp_ab := r5_tp_ab hb02456
  have b02456_tp_ac := r5_tp_ac hb02456
  have b02456_tp_ad := r5_tp_ad hb02456
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n13) n24) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ad).mul c0136_pr_ab).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0136_pr_ab).mul b02456_tp_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n13) n15) n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ac).mul c0135_pr_ad).mul c0135_tr_a).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n25) n26) n34) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b23456_tp_ae).mul b02456_tp_ac using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0135_pr_ad).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0136_pr_ab).mul c0136_pr_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n35) n36) n56) ?_
    convert (((s56_0).mul b13456_tp_ac).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n13) n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert (((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ad).mul c0135_tr_a).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n13) n15) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ad).mul c0135_tr_a).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n35) n36) n56) ?_
    convert (((s56_0).mul b23456_tp_ac).mul c0135_pr_ab).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n13) n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert (((((((b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0135_pr_ad).mul c0135_tr_a).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n13) n15) n24) n34) n35) n36) n46) n56) ?_
    convert ((((((s34_0).mul s56_0).mul b13456_tp_ad).mul b23456_tp_ac).mul c0135_pr_ad).mul c0135_tr_a).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n13) n24) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_pr_ad).mul c0136_pr_ab).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₁ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n13) n24) n26) n34) n35) n45) n46) n56) ?_
    convert (((((s34_0).mul b13456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ad).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n34) n35) n36) n46) n56) ?_
    convert ((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul c0135_pr_ab).mul c0135_tr_a).mul c0136_pr_ab using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,568,572`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0146)`, `R4(0236)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_568_572 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₁ x₄ x₆ = 0)
    (hQ3 : R4 x₀ x₂ x₃ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0146 : R4 x₀ x₁ x₄ x₆ = 0 := hQ2
  have hc0236 : R4 x₀ x₂ x₃ x₆ = 0 := hQ3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0146_pr_ab := r4_pr_ab hc0146
  have c0146_pr_ac := r4_pr_ac hc0146
  have c0146_pr_ad := r4_pr_ad hc0146
  have c0236_pr_ab := r4_pr_ab hc0236
  have c0236_tr_a := r4_tr_a hc0236
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c0146_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul s56_0).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul c0146_pr_ab).mul c0236_pr_ab).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n46) n56) n56) ?_
    convert (((((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_pr_ac).mul c0135_tr_a).mul c0146_pr_ab).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n46) n56) ?_
    convert ((((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab).mul c0146_pr_ac).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ad).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0146_pr_ad).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n46) n56) n56) ?_
    convert ((((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n46) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n46) n56) n56) ?_
    convert ((((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n23) n34) n35) n36) n45) n46) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ab).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n23) n26) n34) n35) n45) n46) n56) ?_
    convert ((((((s34_0).mul s56_0).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul c0146_pr_ab).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n23) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,568,595`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0146)`, `R5(01234)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_568_595 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₁ x₄ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₂ x₃ x₄ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0146 : R4 x₀ x₁ x₄ x₆ = 0 := hQ2
  have hb01234 : R5 x₀ x₁ x₂ x₃ x₄ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0146_pr_ab := r4_pr_ab hc0146
  have c0146_pr_ac := r4_pr_ac hc0146
  have c0146_pr_ad := r4_pr_ad hc0146
  have b01234_tp_ac := r5_tp_ac hb01234
  have b01234_tp_ad := r5_tp_ad hb01234
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c0146_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n15) n16) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b01234_tp_ac using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n14) n24) n35) n36) n56) ?_
    convert (((s12_0).mul b13456_tp_ac).mul b23456_tp_ac).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n14) n15) n16) n24) n34) n35) n36) n56) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ac).mul b13456_tp_bc).mul b23456_tp_ac).mul c0135_pr_ac).mul c0146_pr_ac).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n14) n15) n16) n24) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((((((s12_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul c0135_pr_ab).mul c0135_pr_ac).mul c0135_pr_ad).mul c0146_pr_ab).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n14) n15) n24) n34) n35) n36) n46) n56) ?_
    convert (((((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ad).mul b23456_tp_ac).mul c0135_pr_ab).mul c0135_pr_ac).mul c0146_pr_ab).mul c0146_pr_ad).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n14) n15) n16) n24) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((((s12_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul c0135_pr_ab).mul c0135_pr_ac).mul c0146_pr_ab).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n15) n24) n34) n35) n36) n46) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ad).mul b23456_tp_ac).mul c0135_pr_ab).mul c0135_pr_ac).mul c0146_pr_ab).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₄ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n14) n24) n35) n36) n56) ?_
    convert ((((s12_0).mul b13456_tp_ac).mul b23456_tp_ac).mul c0135_pr_ac).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n14) n15) n24) n34) n35) n36) n56) n56) ?_
    convert (((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ac).mul b13456_tp_bc).mul b23456_tp_ac).mul c0135_pr_ac).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n14) n15) n16) n24) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((((s12_0).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0135_pr_ab).mul c0135_pr_ac).mul c0146_pr_ab).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n14) n15) n34) n35) n36) n46) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ac).mul b13456_tp_ad).mul c0135_pr_ab).mul c0135_pr_ac).mul c0146_pr_ab).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n14) n15) n24) n34) n35) n36) n36) n46) n56) ?_
    convert ((((((s12_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ad).mul c0135_pr_ac).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n14) n15) n16) n24) n34) n34) n35) n35) n36) n45) n56) n56) ?_
    convert (((((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ac).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n13) n14) n15) n15) n16) n24) n34) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((((((s34_0).mul s12_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul c0135_pr_ac).mul c0135_tr_a).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n14) n15) n24) n35) n35) n36) n46) n56) n56) ?_
    convert (((((((((s56_0).mul s12_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul c0135_pr_ab).mul c0135_pr_ac).mul c0135_tr_a).mul c0146_pr_ab).mul b01234_tp_ad using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,568,596`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0146)`, `R5(01235)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_568_596 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₁ x₄ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₂ x₃ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0146 : R4 x₀ x₁ x₄ x₆ = 0 := hQ2
  have hb01235 : R5 x₀ x₁ x₂ x₃ x₅ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0146_pr_ab := r4_pr_ab hc0146
  have c0146_pr_ac := r4_pr_ac hc0146
  have c0146_pr_ad := r4_pr_ad hc0146
  have b01235_tp_ac := r5_tp_ac hb01235
  have b01235_tp_ad := r5_tp_ad hb01235
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c0146_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (n13) n15) n35) ?_
    convert (c0135_tr_a).mul b01235_tp_ac using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₅ * q x₂ x₅ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n15) n25) n34) n36) n46) ?_
    convert (((s12_0).mul b13456_tp_ad).mul b23456_tp_ad).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n15) n15) n16) n25) n34) n34) n36) n46) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0135_pr_ac).mul c0146_pr_ac).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n15) n15) n16) n25) n34) n34) n35) n36) n45) n46) n46) n56) ?_
    convert ((((((((((s12_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_pr_ac).mul c0135_pr_ad).mul c0146_pr_ab).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n14) n15) n25) n34) n35) n36) n46) n56) ?_
    convert (((((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ac).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_pr_ac).mul c0146_pr_ab).mul c0146_pr_ad).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n15) n15) n16) n25) n34) n34) n35) n36) n45) n46) n46) n56) ?_
    convert (((((((((s12_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_pr_ac).mul c0146_pr_ab).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₅ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n15) n25) n34) n35) n36) n46) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ac).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_pr_ac).mul c0146_pr_ab).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₅ * q x₂ x₅ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n15) n25) n34) n36) n46) ?_
    convert ((((s12_0).mul b13456_tp_ad).mul b23456_tp_ad).mul c0135_pr_ac).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n15) n15) n25) n34) n34) n36) n46) n56) ?_
    convert (((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ad).mul c0135_pr_ac).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n15) n15) n16) n25) n34) n34) n35) n36) n45) n46) n46) n56) ?_
    convert (((((((((s12_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_pr_ac).mul c0146_pr_ab).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₅ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n15) n25) n34) n35) n36) n46) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul s12_0).mul b23456_tp_ac).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_pr_ac).mul c0146_pr_ab).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₅) (mul_ne_zero (mul_ne_zero (n03) n12) n15) ?_
    convert ((s12_0).mul c0135_pr_ac).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n15) n15) n16) n25) n34) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul b23456_tp_ae).mul c0135_pr_ac).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n12) n13) n15) n15) n16) n25) n34) n34) n35) n45) n46) n56) ?_
    convert ((((((((s34_0).mul s12_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul c0135_pr_ac).mul c0135_tr_a).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₅ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n15) n15) n25) n34) n35) n36) n46) n46) n56) ?_
    convert (((((((((s56_0).mul s12_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_pr_ac).mul c0135_tr_a).mul c0146_pr_ab).mul b01235_tp_ad using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,568,597`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0146)`, `R5(01236)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_568_597 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₁ x₄ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₂ x₃ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0146 : R4 x₀ x₁ x₄ x₆ = 0 := hQ2
  have hb01236 : R5 x₀ x₁ x₂ x₃ x₆ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0146_pr_ab := r4_pr_ab hc0146
  have c0146_pr_ac := r4_pr_ac hc0146
  have c0146_pr_ad := r4_pr_ad hc0146
  have b01236_tp_ab := r5_tp_ab hb01236
  have b01236_tp_ac := r5_tp_ac hb01236
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c0146_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0146_pr_ab).mul b01236_tp_ab).mul b01236_tp_ac using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_pr_ac).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n23) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul c0146_pr_ac).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n23) n26) n34) n34) n35) n36) n45) n45) n46) n46) n56) n56) ?_
    convert (((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ad).mul c0146_pr_ab).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₄ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n14) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ae).mul c0146_pr_ab).mul c0146_pr_ad).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n23) n26) n34) n34) n35) n36) n45) n45) n46) n46) n56) n56) ?_
    convert ((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0146_pr_ab).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s34_0).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ae).mul c0146_pr_ab).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n23) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ae).mul c0146_pr_ab).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s34_0).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0146_pr_ab).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b23456_tp_ab).mul b23456_tp_ad).mul b23456_tp_ae).mul c0135_pr_ab).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n23) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul c0135_pr_ab).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n23) n26) n34) n34) n35) n35) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_tr_a).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n23) n26) n34) n35) n36) n45) n46) n46) n56) ?_
    convert ((((((b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0146_pr_ab).mul b01236_tp_ab using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,568,605`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0146)`, `R5(02345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_568_605 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₁ x₄ x₆ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0146 : R4 x₀ x₁ x₄ x₆ = 0 := hQ2
  have hb02345 : R5 x₀ x₂ x₃ x₄ x₅ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0146_pr_ab := r4_pr_ab hc0146
  have c0146_pr_ac := r4_pr_ac hc0146
  have c0146_pr_ad := r4_pr_ad hc0146
  have b02345_tp_ab := r5_tp_ab hb02345
  have b02345_tp_ad := r5_tp_ad hb02345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c0146_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n16) n23) n25) n34) n34) n35) n35) n36) n45) n45) n46) n46) n56) ?_
    convert ((((((((b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ad).mul c0135_tr_a).mul c0146_pr_ac).mul b02345_tp_ab).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n15) n16) n23) n25) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0135_pr_ac).mul c0135_tr_a).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n23) n25) n34) n35) n36) n45) n46) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ad).mul c0135_tr_a).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n13) n15) n16) n23) n25) n34) n34) n35) n35) n36) n45) n46) n46) n56) ?_
    convert (((((((((((s34_0).mul s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_pr_ad).mul c0135_tr_a).mul c0146_pr_ab).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n13) n14) n15) n16) n23) n25) n34) n35) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((((b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab).mul c0146_pr_ac).mul c0146_pr_ad).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n15) n16) n23) n25) n34) n34) n35) n35) n36) n45) n46) n46) n56) ?_
    convert ((((((((((s34_0).mul s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n13) n15) n16) n23) n25) n34) n35) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n16) n23) n25) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0135_tr_a).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n23) n25) n34) n35) n36) n45) n46) n46) n56) ?_
    convert ((((((b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ad).mul c0135_tr_a).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n13) n15) n16) n25) n34) n34) n35) n35) n36) n45) n46) n46) n56) ?_
    convert ((((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n13) n15) n16) n23) n25) n34) n35) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n16) n23) n34) n35) n45) n46) n56) n56) ?_
    convert (((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_bc).mul b23456_tp_ab).mul c0135_tr_a).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n16) n23) n25) n34) n34) n35) n35) n36) n45) n45) n46) n46) n56) ?_
    convert ((((((((b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0135_tr_a).mul c0146_pr_ab using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n16) n23) n25) n34) n35) n45) n46) n56) ?_
    convert (((((s56_0).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ad).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n04) n15) n16) n23) n25) n34) n34) n35) n36) n46) n46) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul c0135_pr_ab).mul c0146_pr_ab).mul c0146_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,572,576`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0236)`, `R4(0345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_572_576 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₂ x₃ x₆ = 0)
    (hQ3 : R4 x₀ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0236 : R4 x₀ x₂ x₃ x₆ = 0 := hQ2
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0236_pr_ab := r4_pr_ab hc0236
  have c0236_pr_ad := r4_pr_ad hc0236
  have c0236_tr_a := r4_tr_a hc0236
  have c0345_pr_ab := r4_pr_ab hc0345
  have c0345_pr_ac := r4_pr_ac hc0345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n15) n16) n34) n35) n45) n56) ?_
    convert (((((s56_0).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0135_pr_ac).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n13) n15) n23) n26) n34) n35) n36) n45) n45) n46) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ac).mul c0135_tr_a).mul c0236_pr_ab).mul c0236_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n23) n26) n34) n34) n35) n36) n45) n45) n46) n56) ?_
    convert ((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0236_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n15) n16) n34) n35) n45) n56) ?_
    convert (((((s56_0).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ac).mul c0345_pr_ab).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ad).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_pr_ad).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n15) n16) n23) n26) n34) n34) n35) n36) n45) n45) n46) n56) ?_
    convert (((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ac).mul c0236_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n15) n23) n26) n34) n34) n35) n36) n45) n45) n46) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ac).mul c0236_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n15) n16) n23) n26) n34) n34) n35) n36) n45) n45) n46) n56) ?_
    convert (((((((b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ad).mul b23456_tp_ae).mul c0135_pr_ac).mul c0236_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n15) n23) n34) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul s56_0).mul b13456_tp_ad).mul b23456_tp_ab).mul c0135_pr_ac).mul c0236_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n15) n16) n34) n45) n56) ?_
    convert ((((s56_0).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ac).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n13) n15) n23) n26) n34) n35) n45) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ab).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ac).mul c0135_tr_a).mul c0236_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n23) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,572,595`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0236)`, `R5(01234)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_572_595 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₂ x₃ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₂ x₃ x₄ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0236 : R4 x₀ x₂ x₃ x₆ = 0 := hQ2
  have hb01234 : R5 x₀ x₁ x₂ x₃ x₄ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0236_pr_ab := r4_pr_ab hc0236
  have c0236_pr_ad := r4_pr_ad hc0236
  have c0236_tr_a := r4_tr_a hc0236
  have b01234_tp_ab := r5_tp_ab hb01234
  have b01234_tp_ae := r5_tp_ae hb01234
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n23) n24) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n23) n24) n26) n34) n34) n35) n35) n36) n36) n45) n46) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_tr_a).mul c0236_pr_ab).mul c0236_tr_a).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n23) n24) n26) n34) n34) n35) n35) n36) n45) n56) ?_
    convert (((((((b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_pr_ac).mul c0236_tr_a).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n23) n45) n46) n56) ?_
    convert (((s12_0).mul b13456_tp_ab).mul b23456_tp_ab).mul b01234_tp_ae using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ad).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_pr_ad).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n16) n23) n24) n26) n34) n34) n35) n35) n36) n45) n56) ?_
    convert ((((((b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ab).mul c0236_tr_a).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n23) n24) n26) n34) n34) n35) n35) n36) n45) n56) ?_
    convert (((((((s34_0).mul s56_0).mul b13456_tp_ae).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ab).mul c0236_tr_a).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n23) n24) n26) n34) n34) n34) n35) n35) n36) n36) n45) n46) n56) ?_
    convert ((((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0135_pr_ab).mul c0236_tr_a).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n23) n24) n34) n35) n36) n56) ?_
    convert (((((s34_0).mul s56_0).mul b23456_tp_ac).mul c0135_pr_ab).mul c0236_tr_a).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n23) n24) n34) n34) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((s56_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul c0135_pr_ab).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n23) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_tr_a).mul c0236_tr_a).mul b01234_tp_ab using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n23) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,572,604`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0236)`, `R5(01456)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_572_604 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₂ x₃ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0236 : R4 x₀ x₂ x₃ x₆ = 0 := hQ2
  have hb01456 : R5 x₀ x₁ x₄ x₅ x₆ = 0 := hF3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0236_pr_ab := r4_pr_ab hc0236
  have c0236_pr_ad := r4_pr_ad hc0236
  have c0236_tr_a := r4_tr_a hc0236
  have b01456_tp_ab := r5_tp_ab hb01456
  have b01456_tp_ac := r5_tp_ac hb01456
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n23) n26) n34) n35) n36) n45) n45) n46) n46) n56) n56) ?_
    convert (((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a).mul b01456_tp_ab using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul c0236_pr_ab).mul b01456_tp_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ab).mul c0135_pr_ab).mul c0135_pr_ac).mul c0135_tr_a).mul b01456_tp_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n34) n56) ?_
    convert ((s34_0).mul b13456_tp_bc).mul b01456_tp_ac using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ad).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_pr_ad).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n23) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n35) n45) n46) n56) ?_
    convert (((b13456_tp_ab).mul c0135_pr_ab).mul c0135_tr_a).mul b01456_tp_ab using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n34) n35) n45) n46) n56) n56) ?_
    convert ((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_bc).mul c0135_pr_ab).mul c0135_tr_a).mul b01456_tp_ab using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n23) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_tr_a).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n34) n35) n36) n45) n46) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ad).mul c0135_pr_ab).mul c0135_tr_a).mul b01456_tp_ab using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n16) n34) n34) n35) n35) n45) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_tr_a).mul b01456_tp_ab using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n13) n15) n23) n26) n34) n35) n36) n45) n45) n46) n46) n56) n56) ?_
    convert ((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_pr_ab).mul c0135_tr_a).mul c0236_tr_a).mul b01456_tp_ab using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n15) n16) n34) n34) n35) n45) n46) n56) ?_
    convert (((((s34_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ab).mul b01456_tp_ab using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n23) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0236_tr_a using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,574,576`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0246)`, `R4(0345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_574_576 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₂ x₄ x₆ = 0)
    (hQ3 : R4 x₀ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0246 : R4 x₀ x₂ x₄ x₆ = 0 := hQ2
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0246_pr_ab := r4_pr_ab hc0246
  have c0246_pr_ac := r4_pr_ac hc0246
  have c0246_pr_ad := r4_pr_ad hc0246
  have c0246_tr_a := r4_tr_a hc0246
  have c0345_pr_ac := r4_pr_ac hc0345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ab).mul c0246_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c0246_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n15) n24) n26) n34) n35) n36) n46) n56) ?_
    convert (((((((s34_0).mul s56_0).mul b13456_tp_ad).mul b23456_tp_ac).mul c0135_pr_ac).mul c0246_pr_ac).mul c0246_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n16) n26) n34) n34) n35) n35) n45) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ae).mul c0135_pr_ad).mul c0135_tr_a).mul c0246_pr_ac).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n24) n26) n34) n35) n35) n36) n45) n46) n56) ?_
    convert (((((((b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_tr_a).mul c0246_pr_ac).mul c0246_pr_ad).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n15) n16) n26) n34) n34) n35) n35) n45) n56) ?_
    convert (((((((s34_0).mul s56_0).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ae).mul c0135_tr_a).mul c0246_pr_ac).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n26) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0246_pr_ac).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n24) n26) n34) n35) n36) n46) n56) ?_
    convert ((((((s34_0).mul s56_0).mul b13456_tp_ad).mul b23456_tp_ac).mul c0246_pr_ac).mul c0246_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n15) n24) n26) n34) n35) n36) n46) n56) ?_
    convert (((((b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul c0246_pr_ac).mul c0246_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n16) n26) n34) n34) n35) n35) n45) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul b23456_tp_ae).mul c0135_tr_a).mul c0246_pr_ac).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n26) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_tr_a).mul c0246_pr_ac).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n24) n26) n34) n35) n36) n46) n56) ?_
    convert ((((((s34_0).mul s56_0).mul b23456_tp_ac).mul b23456_tp_ad).mul c0246_pr_ac).mul c0246_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert (((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_pr_ac).mul c0246_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n13) n15) n16) n24) n26) n34) n35) n35) n45) n46) n56) n56) ?_
    convert ((((((((s56_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul c0135_tr_a).mul c0246_pr_ac).mul c0246_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n04) n26) n34) n35) ?_
    convert (((s34_0).mul b23456_tp_ae).mul c0246_pr_ac).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,574,582`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0246)`, `R4(1236)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_574_582 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₂ x₄ x₆ = 0)
    (hQ3 : R4 x₁ x₂ x₃ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0246 : R4 x₀ x₂ x₄ x₆ = 0 := hQ2
  have hc1236 : R4 x₁ x₂ x₃ x₆ = 0 := hQ3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0246_pr_ab := r4_pr_ab hc0246
  have c0246_pr_ac := r4_pr_ac hc0246
  have c0246_pr_ad := r4_pr_ad hc0246
  have c0246_tr_a := r4_tr_a hc0246
  have c1236_pr_ab := r4_pr_ab hc1236
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ab).mul c0246_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c0246_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n15) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((((s34_0).mul s12_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ac).mul c0135_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n15) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s56_0).mul s12_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0246_pr_ac).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n24) n26) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul s12_0).mul b13456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ad).mul c0246_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n15) n16) n24) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((((s56_0).mul s12_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ae).mul c0246_pr_ad).mul c0246_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n24) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul s12_0).mul b13456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n15) n16) n24) n26) n34) n34) n35) n35) n36) n36) n45) n46) n56) n56) ?_
    convert (((((((((s56_0).mul s12_0).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul s12_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n15) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul s12_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul c0135_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n24) n26) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s34_0).mul s12_0).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₅ * q x₁ x₆ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n15) n16) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s56_0).mul s12_0).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ae).mul c0246_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n15) n16) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((((s34_0).mul s12_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul c0135_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n15) n34) n35) n36) n45) n46) n56) ?_
    convert ((((((s56_0).mul s12_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₂) (n12) ?_
    convert (s12_0).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n12) n13) n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((((((s34_0).mul s56_0).mul s12_0).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_tr_a).mul c0246_tr_a).mul c1236_pr_ab using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,574,586`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0246)`, `R4(1345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_574_586 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₂ x₄ x₆ = 0)
    (hQ3 : R4 x₁ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0246 : R4 x₀ x₂ x₄ x₆ = 0 := hQ2
  have hc1345 : R4 x₁ x₃ x₄ x₅ = 0 := hQ3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0246_pr_ab := r4_pr_ab hc0246
  have c0246_pr_ac := r4_pr_ac hc0246
  have c0246_pr_ad := r4_pr_ad hc0246
  have c0246_tr_a := r4_tr_a hc0246
  have c1345_pr_ac := r4_pr_ac hc1345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ab).mul c0246_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c0246_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n15) n15) n16) n34) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ac).mul c0135_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n15) n26) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c0246_pr_ac).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n24) n26) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ad).mul c0246_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert (((((((b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ae).mul c0246_pr_ad).mul c0246_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n26) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n15) n16) n34) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n15) n34) n35) n35) n36) n45) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul c0135_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n24) n26) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((s34_0).mul s56_0).mul b13456_tp_ac).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n16) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_ac).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ae).mul c0246_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n15) n16) n34) n34) n35) n35) n36) n45) n46) n56) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ad).mul c0135_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n15) n34) n35) n35) n36) n45) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ad).mul b23456_tp_ae).mul c0135_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₃ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (n14) n35) n56) ?_
    convert ((s56_0).mul b13456_tp_ac).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n14) n15) n16) n24) n26) n34) n34) n35) n35) n35) n36) n45) n46) n56) n56) ?_
    convert (((((((((s34_0).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_tr_a).mul c0246_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `0,565,574,587`**: Piezas `P(0;12;34|56)`, `R4(0135)`, `R4(0246)`, `R4(1346)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_0_565_574_587 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (hP0m : (x₃ * x₄ * x₅ * x₆ - 1) ^ 2 = 4 * q x₃ x₄ * q x₅ x₆)
    (hP0M : x₃ * x₄ * x₅ * x₆ ≠ 1)
    (hP0e : R5 x₃ x₄ x₅ x₆ x₁ = 0) (hP0f : R5 x₃ x₄ x₅ x₆ x₂ = 0)
    (hQ1 : R4 x₀ x₁ x₃ x₅ = 0)
    (hQ2 : R4 x₀ x₂ x₄ x₆ = 0)
    (hQ3 : R4 x₁ x₃ x₄ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have d12 : x₁ ≠ x₂ := fun h => by rw [h] at hnd; simp at hnd
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0e]; unfold R5; ring
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := by rw [← hP0f]; unfold R5; ring
  have hc0135 : R4 x₀ x₁ x₃ x₅ = 0 := hQ1
  have hc0246 : R4 x₀ x₂ x₄ x₆ = 0 := hQ2
  have hc1346 : R4 x₁ x₃ x₄ x₆ = 0 := hQ3
  have s34_0 := piezas_single hP0m hP0M
  have s56_0 := piezas_single' hP0m hP0M
  have s12_0 := piezas_fifths hP0m hP0M hP0e hP0f d12
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ad := r5_tp_ad hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have c0135_pr_ab := r4_pr_ab hc0135
  have c0135_pr_ac := r4_pr_ac hc0135
  have c0135_pr_ad := r4_pr_ad hc0135
  have c0135_tr_a := r4_tr_a hc0135
  have c0246_pr_ab := r4_pr_ab hc0246
  have c0246_pr_ac := r4_pr_ac hc0246
  have c0246_pr_ad := r4_pr_ad hc0246
  have c0246_tr_a := r4_tr_a hc0246
  have c1346_pr_ab := r4_pr_ab hc1346
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n26) n34) n34) n35) n35) n36) n45) n46) n56) ?_
    convert ((((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ab).mul c0246_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c0246_pr_ab using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n24) n26) n34) n35) n36) n45) n46) n46) n56) ?_
    convert ((((((b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_pr_ac).mul c0246_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n24) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert (((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul c0246_pr_ac).mul c0246_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_pr_ad).mul c0135_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n24) n34) n35) n36) n46) n56) ?_
    convert ((((((s34_0).mul s56_0).mul b13456_tp_ad).mul b23456_tp_ac).mul c0135_tr_a).mul c0246_pr_ad).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := s12_0
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n34) n35) n36) n46) n56) ?_
    convert (((((s34_0).mul s56_0).mul b13456_tp_ac).mul b13456_tp_ad).mul c0135_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n24) n26) n34) n35) n36) n45) n46) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b13456_tp_ad).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n24) n26) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ab).mul c0135_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n34) n35) n36) n46) n56) ?_
    convert (((((s34_0).mul s56_0).mul b13456_tp_ad).mul b23456_tp_ac).mul c0135_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n24) n26) n34) n35) n36) n45) n46) n46) n56) ?_
    convert (((((b13456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae).mul c0246_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₄ x₆ * q x₅ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n24) n34) n34) n35) n36) n45) n46) n46) n56) n56) ?_
    convert ((((((((s34_0).mul s56_0).mul b13456_tp_ab).mul b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul c0246_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := s34_0
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n24) n26) n34) n34) n35) n36) n45) n46) n56) ?_
    convert (((((b13456_tp_ad).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0246_tr_a using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n24) n26) n34) n34) n35) n35) n45) n46) n56) ?_
    convert (((((((s34_0).mul b13456_tp_ae).mul b13456_tp_bc).mul b23456_tp_ac).mul b23456_tp_ae).mul c0135_tr_a).mul c0246_tr_a).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (n13) n46) n56) ?_
    convert ((s56_0).mul b13456_tp_ab).mul c1346_pr_ab using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n35) n45) n56) ?_
    convert (((b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc).mul c0135_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := s56_0
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

end ExceptionalRows
