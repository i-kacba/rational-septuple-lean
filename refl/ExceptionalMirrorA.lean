import Septuple.C0Census
import ExceptionalIdentities

/-! Generated constructive certificates for new four-mark configurations. -/
namespace ExceptionalRows
open Septuple.C0 DiophantineTuple

/-- **`C = 0` for census row `560,569,576`**: full strong-anchor reflection, `R4(0123)`, `R4(0156)`, `R4(0345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_569_576 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₀ x₁ x₅ x₆ = 0)
    (hQ3 : R4 x₀ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc0156 : R4 x₀ x₁ x₅ x₆ = 0 := hQ2
  have hc0345 : R4 x₀ x₃ x₄ x₅ = 0 := hQ3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c0156_pr_ab := r4_pr_ab hc0156
  have c0156_pr_ac := r4_pr_ac hc0156
  have c0156_pr_ad := r4_pr_ad hc0156
  have c0156_tr_a := r4_tr_a hc0156
  have c0345_pr_ab := r4_pr_ab hc0345
  have c0345_pr_ac := r4_pr_ac hc0345
  have c0345_pr_ad := r4_pr_ad hc0345
  have c0345_tr_a := r4_tr_a hc0345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n06) n15) n16) n56) ?_
    convert ((((m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert (((((m12).mul m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n34) n35) n45) ?_
    convert ((((m34).mul c0345_pr_ab).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n05) n34) n35) n45) ?_
    convert (((((m34).mul m56).mul c0345_pr_ab).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n05) n06) n15) n16) n56) ?_
    convert ((((((m12).mul m56).mul c0123_pr_ac).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n05) n06) n34) n35) n45) ?_
    convert ((((((m34).mul m56).mul c0156_pr_ad).mul c0345_pr_ab).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n05) n34) n35) n45) ?_
    convert (((((m34).mul c0156_pr_ac).mul c0345_pr_ab).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert (((((m56).mul c0123_pr_ab).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert ((((m56).mul m16).mul c0156_pr_ab).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n15) n16) n56) ?_
    convert (((m15).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n35) n45) ?_
    convert (((m34).mul c0345_pr_ab).mul c0345_pr_ac).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n12) n13) n23) ?_
    convert ((((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c0345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n05) n34) n35) n45) ?_
    convert ((((m34).mul m36).mul c0345_pr_ac).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c0345_pr_ab using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n05) n34) n35) n45) ?_
    convert (((m35).mul c0345_pr_ab).mul c0345_pr_ad).mul c0345_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n06) n15) n16) ?_
    convert (((m56).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,569,586`**: full strong-anchor reflection, `R4(0123)`, `R4(0156)`, `R4(1345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_569_586 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₀ x₁ x₅ x₆ = 0)
    (hQ3 : R4 x₁ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc0156 : R4 x₀ x₁ x₅ x₆ = 0 := hQ2
  have hc1345 : R4 x₁ x₃ x₄ x₅ = 0 := hQ3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c0156_pr_ab := r4_pr_ab hc0156
  have c0156_pr_ac := r4_pr_ac hc0156
  have c0156_pr_ad := r4_pr_ad hc0156
  have c0156_tr_a := r4_tr_a hc0156
  have c1345_pr_ab := r4_pr_ab hc1345
  have c1345_pr_ac := r4_pr_ac hc1345
  have c1345_pr_ad := r4_pr_ad hc1345
  have c1345_tr_a := r4_tr_a hc1345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n06) n15) n16) n56) ?_
    convert ((((m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert (((((m12).mul m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n14) n15) n16) n23) n34) n35) n45) n56) ?_
    convert (((((((((m14).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n14) n15) n16) n23) n34) n35) n45) n56) ?_
    convert ((((((((((m56).mul m14).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n05) n06) n15) n16) n56) ?_
    convert ((((((m12).mul m56).mul c0123_pr_ac).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n12) n13) n14) n15) n16) n23) n34) n35) n45) n56) ?_
    convert (((((((((((m56).mul m14).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n14) n15) n23) n34) n35) n45) n56) ?_
    convert ((((((((m14).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ab).mul c0156_tr_a).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert (((((m56).mul c0123_pr_ab).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert ((((m56).mul m16).mul c0156_pr_ab).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n15) n16) n56) ?_
    convert (((m15).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n12) n13) n14) n15) n16) n23) n35) n45) n56) ?_
    convert ((((((((((m56).mul m14).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_tr_a using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n23) ?_
    convert (((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n14) n15) n23) n34) n35) n45) ?_
    convert (((((((m56).mul m14).mul m36).mul c0123_pr_ab).mul c0156_pr_ad).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n05) n06) n13) n15) n16) n56) ?_
    convert (((((((m12).mul m56).mul c0123_pr_ac).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a).mul c1345_pr_ab using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n15) n16) n23) n34) n35) n45) n56) ?_
    convert (((((((((m35).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a).mul c1345_pr_ab).mul c1345_pr_ad).mul c1345_tr_a using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n06) n15) n16) ?_
    convert (((m56).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,569,601`**: full strong-anchor reflection, `R4(0123)`, `R4(0156)`, `R5(01345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_569_601 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₀ x₁ x₅ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc0156 : R4 x₀ x₁ x₅ x₆ = 0 := hQ2
  have hb01345 : R5 x₀ x₁ x₃ x₄ x₅ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c0156_pr_ab := r4_pr_ab hc0156
  have c0156_pr_ac := r4_pr_ac hc0156
  have c0156_pr_ad := r4_pr_ad hc0156
  have c0156_tr_a := r4_tr_a hc0156
  have b01345_tp_ab := r5_tp_ab hb01345
  have b01345_tp_ac := r5_tp_ac hb01345
  have b01345_tp_ad := r5_tp_ad hb01345
  have b01345_tp_ae := r5_tp_ae hb01345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n06) n15) n16) n56) ?_
    convert ((((m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert (((((m12).mul m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n06) n13) n14) n15) n15) n16) n34) n35) n45) n56) ?_
    convert (((((((((m34).mul m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n13) n14) n15) n15) n16) n34) n35) n45) n56) ?_
    convert ((((((((m34).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n05) n06) n15) n16) n56) ?_
    convert ((((((m12).mul m56).mul c0123_pr_ac).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n13) n14) n15) n16) n34) n35) n45) n56) ?_
    convert (((((((m34).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n06) n13) n14) n15) n15) n34) n35) n45) n56) ?_
    convert ((((((((m34).mul m56).mul c0156_pr_ab).mul c0156_pr_ad).mul c0156_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert (((((m56).mul c0123_pr_ab).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert ((((m56).mul m16).mul c0156_pr_ab).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n15) n16) n56) ?_
    convert (((m15).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n12) n13) n14) n15) n23) n35) n45) ?_
    convert ((((((m34).mul m14).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n12) n13) n14) n15) n23) n34) n45) ?_
    convert (((((((m56).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ad).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n05) n06) n12) n13) n14) n15) n23) n45) ?_
    convert ((((((((m12).mul m56).mul m14).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ad).mul b01345_tp_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n04) n05) n13) n14) n15) n16) n23) n34) n35) n56) ?_
    convert ((((((((m34).mul m14).mul c0123_pr_ab).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n13) n15) n16) n35) n56) ?_
    convert (((((((m12).mul m34).mul m35).mul c0123_pr_ac).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a).mul b01345_tp_ad using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n06) n15) n16) ?_
    convert (((m56).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,569,605`**: full strong-anchor reflection, `R4(0123)`, `R4(0156)`, `R5(02345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_569_605 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₀ x₁ x₅ x₆ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc0156 : R4 x₀ x₁ x₅ x₆ = 0 := hQ2
  have hb02345 : R5 x₀ x₂ x₃ x₄ x₅ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c0156_pr_ab := r4_pr_ab hc0156
  have c0156_pr_ac := r4_pr_ac hc0156
  have c0156_pr_ad := r4_pr_ad hc0156
  have c0156_tr_a := r4_tr_a hc0156
  have b02345_tp_ab := r5_tp_ab hb02345
  have b02345_tp_ac := r5_tp_ac hb02345
  have b02345_tp_ad := r5_tp_ad hb02345
  have b02345_tp_ae := r5_tp_ae hb02345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n06) n15) n16) n56) ?_
    convert ((((m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert (((((m12).mul m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n15) n16) n23) n24) n25) n34) n35) n45) n56) ?_
    convert ((((((((((m12).mul m34).mul m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n15) n16) n23) n24) n25) n34) n35) n45) n56) ?_
    convert (((((((((m12).mul m34).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n05) n06) n15) n16) n56) ?_
    convert ((((((m12).mul m56).mul c0123_pr_ac).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n16) n23) n24) n25) n34) n35) n45) n56) ?_
    convert ((((((((m12).mul m34).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n15) n23) n24) n25) n34) n35) n45) n56) ?_
    convert (((((((((m12).mul m34).mul m56).mul c0156_pr_ab).mul c0156_pr_ad).mul c0156_tr_a).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert (((((m56).mul c0123_pr_ab).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert ((((m56).mul m16).mul c0156_pr_ab).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n15) n16) n56) ?_
    convert (((m15).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n04) n12) n13) n23) n24) n25) n35) n45) ?_
    convert (((((((m12).mul m34).mul m13).mul c0123_pr_ad).mul c0123_tr_a).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n12) n13) n16) n23) n25) ?_
    convert (((((((m12).mul m34).mul m16).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ac).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n04) n05) n05) n12) n13) n16) n23) n23) n24) n25) n34) n35) n45) ?_
    convert (((((((((((m12).mul m34).mul m13).mul m16).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ac).mul b02345_tp_ab).mul b02345_tp_ad).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n06) n13) n15) n16) n24) n25) n56) ?_
    convert ((((((((m12).mul m56).mul m13).mul m16).mul c0123_pr_ac).mul c0156_pr_ab).mul c0156_pr_ad).mul c0156_tr_a).mul b02345_tp_ac using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n05) n06) n15) n16) n23) n24) n25) n34) n35) n45) n56) ?_
    convert ((((((((((m12).mul m56).mul m16).mul m35).mul c0123_pr_ab).mul c0156_pr_ab).mul c0156_pr_ad).mul c0156_tr_a).mul b02345_tp_ab).mul b02345_tp_ac).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n06) n15) n16) ?_
    convert (((m56).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,569,610`**: full strong-anchor reflection, `R4(0123)`, `R4(0156)`, `R5(12345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_569_610 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₀ x₁ x₅ x₆ = 0)
    (hF3 : R5 x₁ x₂ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc0156 : R4 x₀ x₁ x₅ x₆ = 0 := hQ2
  have hb12345 : R5 x₁ x₂ x₃ x₄ x₅ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c0156_pr_ab := r4_pr_ab hc0156
  have c0156_pr_ac := r4_pr_ac hc0156
  have c0156_pr_ad := r4_pr_ad hc0156
  have c0156_tr_a := r4_tr_a hc0156
  have b12345_tp_ab := r5_tp_ab hb12345
  have b12345_tp_ac := r5_tp_ac hb12345
  have b12345_tp_ad := r5_tp_ad hb12345
  have b12345_tp_ae := r5_tp_ae hb12345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n06) n15) n16) n56) ?_
    convert ((((m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert (((((m12).mul m56).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n12) n13) n14) n15) n16) n23) n23) n24) n25) n34) n35) n45) n56) ?_
    convert (((((((((((m12).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ad).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n12) n13) n14) n15) n16) n23) n23) n24) n25) n34) n35) n45) n56) ?_
    convert ((((((((((((m12).mul m56).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ad).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n05) n06) n15) n16) n56) ?_
    convert ((((((m12).mul m56).mul c0123_pr_ac).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n06) n12) n13) n14) n15) n16) n23) n23) n24) n25) n34) n35) n45) n56) ?_
    convert (((((((((((((m12).mul m56).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ad).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n12) n13) n14) n15) n23) n23) n24) n25) n34) n35) n45) n56) ?_
    convert ((((((((((m12).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0156_pr_ab).mul c0156_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ad).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert (((((m56).mul c0123_pr_ab).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n06) n15) n16) n56) ?_
    convert ((((m56).mul m16).mul c0156_pr_ab).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₅ * q x₁ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n15) n16) n56) ?_
    convert (((m15).mul c0156_pr_ab).mul c0156_pr_ac).mul c0156_tr_a using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n12) n13) n13) n14) n23) n23) n24) n25) n35) n45) ?_
    convert ((((((((m12).mul m13).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n12) n13) n14) n16) n23) n23) n25) ?_
    convert ((((((((m12).mul m14).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ac).mul b12345_tp_ad using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n01) n02) n03) n03) n05) n12) n13) n14) n15) n16) n23) n23) n24) n25) n34) n35) n45) n56) ?_
    convert ((((((((((((m12).mul m13).mul m14).mul m16).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0156_pr_ab).mul c0156_tr_a).mul b12345_tp_ab).mul b12345_tp_ad).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n12) n13) n13) n16) n23) n24) n25) ?_
    convert ((((((((m12).mul m13).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c0156_pr_ac).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n12) n13) n15) n16) n23) n24) n25) n34) n35) n45) n56) ?_
    convert ((((((((((m12).mul m16).mul m35).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0156_pr_ab).mul c0156_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₅ * q x₀ x₆ * q x₁ x₅ * q x₁ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n05) n06) n15) n16) ?_
    convert (((m56).mul c0156_pr_ac).mul c0156_pr_ad).mul c0156_tr_a using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,586,603`**: full strong-anchor reflection, `R4(0123)`, `R4(1345)`, `R5(01356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_586_603 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1345 : R4 x₁ x₃ x₄ x₅ = 0 := hQ2
  have hb01356 : R5 x₀ x₁ x₃ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1345_pr_ab := r4_pr_ab hc1345
  have c1345_pr_ac := r4_pr_ac hc1345
  have c1345_pr_ad := r4_pr_ad hc1345
  have c1345_tr_a := r4_tr_a hc1345
  have b01356_tp_ab := r5_tp_ab hb01356
  have b01356_tp_ac := r5_tp_ac hb01356
  have b01356_tp_ad := r5_tp_ad hb01356
  have b01356_tp_ae := r5_tp_ae hb01356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n06) n12) n13) n13) n15) n16) n23) n35) n36) n56) ?_
    convert (((((((((m12).mul m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01356_tp_ab).mul b01356_tp_ac).mul b01356_tp_ad).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n12) n13) n13) n15) n16) n23) n35) n36) n56) ?_
    convert ((((((((m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01356_tp_ab).mul b01356_tp_ac).mul b01356_tp_ad).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₆ * q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n06) n13) n15) n34) n35) n45) ?_
    convert ((((m56).mul c1345_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n34) n35) n45) ?_
    convert (((c1345_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n12) n13) n15) n16) n23) n35) n36) n56) ?_
    convert (((((((m56).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01356_tp_ab).mul b01356_tp_ac).mul b01356_tp_ad).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n06) n13) n13) n14) n15) n16) n23) n34) n35) n35) n36) n45) n56) ?_
    convert ((((((((((((m12).mul m56).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b01356_tp_ab).mul b01356_tp_ac).mul b01356_tp_ad).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₂ x₃ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n12) n13) n13) n23) n36) n45) ?_
    convert (((((((m12).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b01356_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n06) n12) n13) n13) n15) n16) n35) n36) n56) ?_
    convert ((((((((m12).mul m56).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01356_tp_ab).mul b01356_tp_ac).mul b01356_tp_ad).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n15) n16) n34) n35) n36) n45) n56) ?_
    convert (((((m16).mul m36).mul c1345_pr_ad).mul c1345_tr_a).mul b01356_tp_ab).mul b01356_tp_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n12) n13) n14) n15) n23) n35) ?_
    convert ((((((m56).mul m14).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n06) n13) n13) n14) n15) n16) n23) n35) n35) n36) n45) n56) ?_
    convert (((((((((((m12).mul m56).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_tr_a).mul b01356_tp_ab).mul b01356_tp_ac).mul b01356_tp_ad).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n23) ?_
    convert (((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n13) n15) n16) n34) n35) n36) n45) n56) ?_
    convert (((((((m12).mul m36).mul c0123_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b01356_tp_ab).mul b01356_tp_ac).mul b01356_tp_ad using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n12) n13) n13) n15) n16) n23) n35) n36) n56) ?_
    convert ((((((((m56).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b01356_tp_ab).mul b01356_tp_ac).mul b01356_tp_ad).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n13) n14) n15) n23) n34) n35) n35) n45) ?_
    convert ((((((((m56).mul m14).mul m35).mul c0123_pr_ab).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n06) n13) n14) n15) n23) n34) n35) n35) n36) n45) ?_
    convert ((((((((((m12).mul m56).mul m14).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b01356_tp_ab).mul b01356_tp_ae using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,586,604`**: full strong-anchor reflection, `R4(0123)`, `R4(1345)`, `R5(01456)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_586_604 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1345 : R4 x₁ x₃ x₄ x₅ = 0 := hQ2
  have hb01456 : R5 x₀ x₁ x₄ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1345_pr_ab := r4_pr_ab hc1345
  have c1345_pr_ac := r4_pr_ac hc1345
  have c1345_pr_ad := r4_pr_ad hc1345
  have c1345_tr_a := r4_tr_a hc1345
  have b01456_tp_ab := r5_tp_ab hb01456
  have b01456_tp_ac := r5_tp_ac hb01456
  have b01456_tp_ad := r5_tp_ad hb01456
  have b01456_tp_ae := r5_tp_ae hb01456
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n12) n13) n14) n15) n16) n23) n45) n46) n56) ?_
    convert ((((((((((m12).mul m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01456_tp_ab).mul b01456_tp_ac).mul b01456_tp_ad).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n06) n12) n13) n14) n15) n16) n23) n45) n46) n56) ?_
    convert (((((((((m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01456_tp_ab).mul b01456_tp_ac).mul b01456_tp_ad).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₆ * q x₁ x₄ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n06) n14) n15) n34) n35) n45) ?_
    convert ((((m56).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n34) n35) n45) ?_
    convert (((c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n06) n12) n14) n15) n16) n23) n45) n46) n56) ?_
    convert ((((((((m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01456_tp_ab).mul b01456_tp_ac).mul b01456_tp_ad).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n04) n05) n06) n13) n14) n14) n15) n16) n23) n34) n35) n45) n45) n46) n56) ?_
    convert (((((((((((((m12).mul m34).mul m56).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b01456_tp_ab).mul b01456_tp_ac).mul b01456_tp_ad).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n12) n13) n14) n23) n35) n46) ?_
    convert (((((((m12).mul m35).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b01456_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n12) n13) n14) n15) n16) n45) n46) n56) ?_
    convert (((((((((m12).mul m34).mul m56).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01456_tp_ab).mul b01456_tp_ac).mul b01456_tp_ad).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n15) n16) n34) n35) n45) n46) n56) ?_
    convert ((((((m34).mul m16).mul m35).mul c1345_pr_ad).mul c1345_tr_a).mul b01456_tp_ab).mul b01456_tp_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n12) n13) n14) n15) n23) n45) ?_
    convert ((((((m56).mul m14).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n04) n05) n06) n13) n14) n14) n15) n16) n23) n35) n45) n45) n46) n56) ?_
    convert ((((((((((((m12).mul m34).mul m56).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_tr_a).mul b01456_tp_ab).mul b01456_tp_ac).mul b01456_tp_ad).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n23) ?_
    convert (((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n13) n14) n15) n16) n34) n35) n45) n45) n46) n56) ?_
    convert ((((((((((m12).mul m34).mul m36).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b01456_tp_ab).mul b01456_tp_ac).mul b01456_tp_ad using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n06) n12) n13) n14) n15) n16) n23) n45) n46) n56) ?_
    convert (((((((((m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b01456_tp_ab).mul b01456_tp_ac).mul b01456_tp_ad).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n14) n15) n23) n34) n35) n45) ?_
    convert ((((((m56).mul m14).mul m35).mul c0123_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n06) n13) n14) n15) n23) n34) n35) n45) n45) n46) ?_
    convert ((((((((((m12).mul m56).mul m14).mul m35).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b01456_tp_ab).mul b01456_tp_ae using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,586,607`**: full strong-anchor reflection, `R4(0123)`, `R4(1345)`, `R5(02356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_586_607 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1345 : R4 x₁ x₃ x₄ x₅ = 0 := hQ2
  have hb02356 : R5 x₀ x₂ x₃ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1345_pr_ab := r4_pr_ab hc1345
  have c1345_pr_ac := r4_pr_ac hc1345
  have c1345_pr_ad := r4_pr_ad hc1345
  have c1345_tr_a := r4_tr_a hc1345
  have b02356_tp_ab := r5_tp_ab hb02356
  have b02356_tp_ac := r5_tp_ac hb02356
  have b02356_tp_ad := r5_tp_ad hb02356
  have b02356_tp_ae := r5_tp_ae hb02356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n03) n05) n06) n12) n13) n23) n23) n25) n26) n35) n36) n56) ?_
    convert ((((((((m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b02356_tp_ab).mul b02356_tp_ac).mul b02356_tp_ad).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n06) n12) n13) n23) n23) n25) n26) n35) n36) n56) ?_
    convert (((((((((m12).mul m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b02356_tp_ab).mul b02356_tp_ac).mul b02356_tp_ad).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n14) n15) n23) n26) n34) n35) n36) n45) ?_
    convert ((((((m14).mul m15).mul m36).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₅ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n05) n14) n15) n23) n26) n34) n35) n36) n45) ?_
    convert (((((((m56).mul m14).mul m15).mul m36).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n06) n12) n23) n23) n25) n26) n35) n36) n56) ?_
    convert ((((((((m12).mul m56).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b02356_tp_ab).mul b02356_tp_ac).mul b02356_tp_ad).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n06) n13) n14) n23) n23) n25) n26) n34) n35) n35) n36) n45) n56) ?_
    convert (((((((((((m56).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b02356_tp_ab).mul b02356_tp_ac).mul b02356_tp_ad).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n06) n12) n13) n14) n23) n23) n25) n35) ?_
    convert (((((((((m12).mul m56).mul m14).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n03) n05) n06) n12) n13) n23) n25) n26) n35) n36) n56) ?_
    convert (((((((m56).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b02356_tp_ab).mul b02356_tp_ac).mul b02356_tp_ad).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n15) n26) n34) n35) n36) n45) n56) ?_
    convert ((((((m12).mul m15).mul m36).mul c1345_pr_ad).mul c1345_tr_a).mul b02356_tp_ab).mul b02356_tp_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n05) n12) n13) n23) n36) n45) ?_
    convert ((((m36).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n06) n13) n14) n23) n23) n25) n26) n35) n35) n36) n45) n56) ?_
    convert ((((((((((m56).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_tr_a).mul b02356_tp_ab).mul b02356_tp_ac).mul b02356_tp_ad).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n23) ?_
    convert (((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n06) n13) n14) n15) n23) n25) n26) n34) n35) n35) n45) n56) ?_
    convert ((((((((((m56).mul m14).mul m15).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b02356_tp_ab).mul b02356_tp_ac).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n06) n12) n13) n23) n23) n25) n26) n35) n36) n56) ?_
    convert (((((((((m12).mul m56).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b02356_tp_ab).mul b02356_tp_ac).mul b02356_tp_ad).mul b02356_tp_ae using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₅ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n05) n15) n23) n26) n34) n35) n36) n45) ?_
    convert ((((((m15).mul m35).mul m36).mul c0123_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n05) n13) n15) n23) n26) n34) n35) n36) n45) ?_
    convert (((((((m15).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b02356_tp_ab).mul b02356_tp_ad using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,586,608`**: full strong-anchor reflection, `R4(0123)`, `R4(1345)`, `R5(02456)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_586_608 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₂ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1345 : R4 x₁ x₃ x₄ x₅ = 0 := hQ2
  have hb02456 : R5 x₀ x₂ x₄ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1345_pr_ab := r4_pr_ab hc1345
  have c1345_pr_ac := r4_pr_ac hc1345
  have c1345_pr_ad := r4_pr_ad hc1345
  have c1345_tr_a := r4_tr_a hc1345
  have b02456_tp_ab := r5_tp_ab hb02456
  have b02456_tp_ac := r5_tp_ac hb02456
  have b02456_tp_ad := r5_tp_ad hb02456
  have b02456_tp_ae := r5_tp_ae hb02456
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n03) n04) n05) n06) n12) n13) n23) n24) n25) n26) n45) n46) n56) ?_
    convert (((((((((m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b02456_tp_ab).mul b02456_tp_ac).mul b02456_tp_ad).mul b02456_tp_ae using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n12) n13) n23) n24) n25) n26) n45) n46) n56) ?_
    convert ((((((((((m12).mul m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b02456_tp_ab).mul b02456_tp_ac).mul b02456_tp_ad).mul b02456_tp_ae using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n13) n15) n24) n26) n34) n35) n45) n46) ?_
    convert ((((((m13).mul m15).mul m35).mul c1345_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n05) n13) n15) n24) n26) n34) n35) n45) n46) ?_
    convert (((((((m56).mul m13).mul m15).mul m35).mul c1345_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n12) n23) n24) n25) n26) n45) n46) n56) ?_
    convert (((((((((m12).mul m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b02456_tp_ab).mul b02456_tp_ac).mul b02456_tp_ad).mul b02456_tp_ae using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n13) n14) n23) n24) n25) n26) n34) n35) n45) n45) n46) n56) ?_
    convert ((((((((((((m34).mul m56).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b02456_tp_ab).mul b02456_tp_ac).mul b02456_tp_ad).mul b02456_tp_ae using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n06) n12) n13) n13) n23) n24) n25) n45) ?_
    convert (((((((((m12).mul m56).mul m13).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b02456_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n02) n03) n04) n05) n06) n12) n13) n24) n25) n26) n45) n46) n56) ?_
    convert ((((((((m34).mul m56).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b02456_tp_ab).mul b02456_tp_ac).mul b02456_tp_ad).mul b02456_tp_ae using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n15) n26) n34) n35) n45) n46) n56) ?_
    convert (((((((m12).mul m34).mul m15).mul m35).mul c1345_pr_ad).mul c1345_tr_a).mul b02456_tp_ab).mul b02456_tp_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₃ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n12) n13) n14) n23) n24) n35) n46) ?_
    convert ((((((m13).mul m14).mul m35).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n13) n14) n23) n24) n25) n26) n35) n45) n45) n46) n56) ?_
    convert (((((((((((m34).mul m56).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_tr_a).mul b02456_tp_ab).mul b02456_tp_ac).mul b02456_tp_ad).mul b02456_tp_ae using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n23) ?_
    convert (((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₀ x₆ * q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n04) n05) n05) n06) n13) n15) n24) n25) n26) n34) n35) n45) n45) n46) n56) ?_
    convert (((((((((((m34).mul m56).mul m13).mul m15).mul m35).mul m36).mul c0123_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b02456_tp_ab).mul b02456_tp_ac).mul b02456_tp_ae using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n12) n13) n23) n24) n25) n26) n45) n46) n56) ?_
    convert ((((((((((m12).mul m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b02456_tp_ab).mul b02456_tp_ac).mul b02456_tp_ad).mul b02456_tp_ae using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n05) n13) n14) n15) n23) n24) n26) n34) n35) n45) ?_
    convert ((((((((m13).mul m14).mul m15).mul c0123_pr_ab).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n13) n14) n15) n23) n24) n26) n34) n35) n45) n46) ?_
    convert (((((((((m13).mul m14).mul m15).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b02456_tp_ab).mul b02456_tp_ad using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,586,612`**: full strong-anchor reflection, `R4(0123)`, `R4(1345)`, `R5(12356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_586_612 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₁ x₂ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1345 : R4 x₁ x₃ x₄ x₅ = 0 := hQ2
  have hb12356 : R5 x₁ x₂ x₃ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1345_pr_ab := r4_pr_ab hc1345
  have c1345_pr_ac := r4_pr_ac hc1345
  have c1345_pr_ad := r4_pr_ad hc1345
  have c1345_tr_a := r4_tr_a hc1345
  have b12356_tp_ab := r5_tp_ab hb12356
  have b12356_tp_ac := r5_tp_ac hb12356
  have b12356_tp_ad := r5_tp_ad hb12356
  have b12356_tp_ae := r5_tp_ae hb12356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n05) n12) n13) n15) n23) n26) n36) n45) ?_
    convert (((((m15).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b12356_tp_ad using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n15) n23) n26) n36) n45) ?_
    convert ((((((m12).mul m15).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b12356_tp_ad using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n12) n13) n14) n16) n23) n23) n25) n35) ?_
    convert ((((((((m12).mul m14).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b12356_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n12) n13) n14) n16) n23) n23) n25) n35) ?_
    convert (((((((((m12).mul m56).mul m14).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b12356_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n12) n13) n15) n23) n26) n36) n45) ?_
    convert (((((((m12).mul m15).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b12356_tp_ad using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n14) n15) n23) n26) n34) n35) n36) n45) ?_
    convert ((((((m14).mul m15).mul m36).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b12356_tp_ad using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n14) n15) n23) n23) n25) n26) n34) n35) n35) n36) n45) n56) ?_
    convert ((((((((((m14).mul c0123_pr_ab).mul c0123_pr_ad).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b12356_tp_ab).mul b12356_tp_ac).mul b12356_tp_ad).mul b12356_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n15) n23) n26) n36) n45) ?_
    convert ((((((m15).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b12356_tp_ad using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n12) n13) n15) n26) n34) n35) n36) n45) n56) ?_
    convert ((((((((m12).mul m15).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c1345_pr_ad).mul c1345_tr_a).mul b12356_tp_ab).mul b12356_tp_ac using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n05) n13) n15) n16) n23) n25) n34) n35) n45) ?_
    convert ((((((((m12).mul m15).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b12356_tp_ae using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n14) n15) n23) n26) n35) n36) n45) ?_
    convert (((((m14).mul m15).mul m36).mul c1345_pr_ac).mul c1345_tr_a).mul b12356_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n23) ?_
    convert (((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n12) n13) n14) n15) n16) n23) n23) n25) n26) n35) ?_
    convert (((((((((m12).mul m14).mul m15).mul m16).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b12356_tp_ad).mul b12356_tp_ae using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n12) n13) n15) n23) n26) n36) ?_
    convert ((((((m12).mul m15).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b12356_tp_ad using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n12) n13) n16) n23) n25) n35) ?_
    convert ((((((m12).mul m16).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b12356_tp_ae using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n05) n12) n13) n15) n16) n23) n23) n25) n26) n35) n36) ?_
    convert ((((((((m12).mul m15).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a).mul b12356_tp_ab).mul b12356_tp_ad).mul b12356_tp_ae using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,586,613`**: full strong-anchor reflection, `R4(0123)`, `R4(1345)`, `R5(12456)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_586_613 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1345 : R4 x₁ x₃ x₄ x₅ = 0 := hQ2
  have hb12456 : R5 x₁ x₂ x₄ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1345_pr_ab := r4_pr_ab hc1345
  have c1345_pr_ac := r4_pr_ac hc1345
  have c1345_pr_ad := r4_pr_ad hc1345
  have c1345_tr_a := r4_tr_a hc1345
  have b12456_tp_ab := r5_tp_ab hb12456
  have b12456_tp_ac := r5_tp_ac hb12456
  have b12456_tp_ad := r5_tp_ad hb12456
  have b12456_tp_ae := r5_tp_ae hb12456
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n12) n13) n14) n15) n23) n24) n26) n35) n46) ?_
    convert (((((((m13).mul m14).mul m15).mul m35).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b12456_tp_ad using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n05) n12) n13) n14) n15) n23) n24) n26) n35) n46) ?_
    convert ((((((((m12).mul m13).mul m14).mul m15).mul m35).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b12456_tp_ad using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n12) n13) n13) n16) n23) n24) n25) n45) ?_
    convert ((((((((m12).mul m13).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b12456_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n12) n13) n13) n16) n23) n24) n25) n45) ?_
    convert (((((((((m12).mul m56).mul m13).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b12456_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n05) n12) n13) n14) n15) n23) n24) n26) n35) n46) ?_
    convert (((((((((m12).mul m13).mul m14).mul m15).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b12456_tp_ad using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n13) n15) n24) n26) n34) n35) n45) n46) ?_
    convert ((((((m13).mul m15).mul m35).mul c1345_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b12456_tp_ad using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n05) n12) n13) n14) n15) n23) n24) n25) n26) n34) n35) n45) n45) n46) n56) ?_
    convert (((((((((((m13).mul m14).mul m15).mul m35).mul c0123_pr_ab).mul c0123_pr_ad).mul c1345_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n05) n12) n13) n14) n15) n23) n24) n26) n35) n46) ?_
    convert ((((((((m13).mul m14).mul m15).mul m35).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b12456_tp_ad using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n15) n24) n26) n34) n35) n45) n46) n56) ?_
    convert (((((((((m12).mul m13).mul c0123_pr_ac).mul c0123_pr_ad).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b12456_tp_ab).mul b12456_tp_ac).mul b12456_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n01) n02) n03) n05) n13) n14) n15) n16) n23) n24) n25) n34) n35) n45) ?_
    convert ((((((((((m12).mul m13).mul m14).mul m15).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b12456_tp_ae using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n13) n15) n24) n26) n35) n45) n46) ?_
    convert (((((m13).mul m15).mul m35).mul c1345_pr_ab).mul c1345_tr_a).mul b12456_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n23) ?_
    convert (((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n05) n05) n12) n13) n14) n15) n16) n23) n24) n25) n26) n35) n45) n46) ?_
    convert (((((((((((m12).mul m14).mul m15).mul m16).mul m35).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul b12456_tp_ad).mul b12456_tp_ae using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n05) n12) n13) n13) n14) n15) n23) n24) n26) n35) n46) ?_
    convert ((((((((((m12).mul m13).mul m14).mul m15).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul c1345_pr_ac).mul b12456_tp_ad using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n05) n12) n13) n13) n14) n16) n23) n24) n25) n35) n45) ?_
    convert ((((((((((m12).mul m13).mul m14).mul m16).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul c1345_pr_ac).mul b12456_tp_ae using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n05) n12) n13) n15) n16) n23) n24) n25) n26) n45) n46) ?_
    convert ((((((((m12).mul m15).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a).mul b12456_tp_ab).mul b12456_tp_ad).mul b12456_tp_ae using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,586,614`**: full strong-anchor reflection, `R4(0123)`, `R4(1345)`, `R5(13456)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_586_614 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1345 : R4 x₁ x₃ x₄ x₅ = 0 := hQ2
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1345_pr_ab := r4_pr_ab hc1345
  have c1345_pr_ac := r4_pr_ac hc1345
  have c1345_pr_ad := r4_pr_ad hc1345
  have c1345_tr_a := r4_tr_a hc1345
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have b13456_tp_bc := r5_tp_bc hb13456
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n03) n05) n12) n13) n14) n23) n35) n36) n45) n46) n56) ?_
    convert ((((((m14).mul m35).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n12) n13) n14) n23) n35) n36) n45) n46) n56) ?_
    convert (((((((m12).mul m14).mul m35).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n13) n14) n15) n16) n23) n34) n34) n35) n35) n45) n45) n46) n56) ?_
    convert (((((((((m14).mul m35).mul c0123_pr_ab).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n13) n14) n15) n16) n23) n34) n34) n35) n35) n45) n45) n46) n56) ?_
    convert ((((((((((m56).mul m14).mul m35).mul c0123_pr_ab).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n05) n12) n13) n14) n23) n35) n36) n45) n46) n56) ?_
    convert ((((((((m12).mul m14).mul m35).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n05) n13) n14) n34) n35) n35) n36) n45) n45) n46) n56) ?_
    convert (((((((m35).mul m36).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (n34) n35) n45) ?_
    convert (c1345_tr_a).mul b13456_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n12) n13) n14) n23) n35) n36) n45) n46) n56) ?_
    convert (((((((m14).mul m35).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n14) n15) n16) n23) n34) n35) n36) n45) n56) ?_
    convert (((((((((m16).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul b13456_tp_ac).mul b13456_tp_bc using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n15) n16) n23) n34) n35) n45) n46) n56) ?_
    convert (((((((m15).mul m35).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n05) n13) n14) n35) n35) n36) n45) n45) n46) n56) ?_
    convert ((((((m35).mul m36).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_tr_a).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n23) ?_
    convert (((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n16) n34) n34) n35) n35) n45) n56) ?_
    convert (((((c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b13456_tp_ac).mul b13456_tp_ae).mul b13456_tp_bc using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n05) n12) n13) n13) n14) n23) n35) n36) n45) n46) n56) ?_
    convert (((((((((m12).mul m14).mul m35).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n13) n15) n16) n34) n34) n35) n45) n45) n56) ?_
    convert (((((c1345_pr_ab).mul c1345_pr_ad).mul c1345_tr_a).mul b13456_tp_ab).mul b13456_tp_ae).mul b13456_tp_bc using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₁ x₅ * q x₁ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n15) n16) n34) n34) n35) n45) ?_
    convert (((c1345_pr_ad).mul c1345_tr_a).mul b13456_tp_ae).mul b13456_tp_bc using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,586,615`**: full strong-anchor reflection, `R4(0123)`, `R4(1345)`, `R5(23456)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_586_615 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1345 : R4 x₁ x₃ x₄ x₅ = 0 := hQ2
  have hb23456 : R5 x₂ x₃ x₄ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1345_pr_ab := r4_pr_ab hc1345
  have c1345_pr_ac := r4_pr_ac hc1345
  have c1345_pr_ad := r4_pr_ad hc1345
  have c1345_tr_a := r4_tr_a hc1345
  have b23456_tp_ab := r5_tp_ab hb23456
  have b23456_tp_ac := r5_tp_ac hb23456
  have b23456_tp_ad := r5_tp_ad hb23456
  have b23456_tp_ae := r5_tp_ae hb23456
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n03) n05) n12) n13) n23) n24) n35) n36) n45) n46) n56) ?_
    convert ((((((m13).mul m35).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul b23456_tp_ab).mul b23456_tp_ac using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n12) n13) n23) n24) n35) n36) n45) n46) n56) ?_
    convert (((((((m12).mul m13).mul m35).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul b23456_tp_ab).mul b23456_tp_ac using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n14) n15) n23) n26) n34) n35) n45) ?_
    convert (((((((m14).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul b23456_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n14) n15) n23) n26) n34) n35) n45) ?_
    convert ((((((((m56).mul m14).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul b23456_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n05) n12) n13) n23) n24) n35) n36) n45) n46) n56) ?_
    convert ((((((((m12).mul m13).mul m35).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b23456_tp_ab).mul b23456_tp_ac using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n13) n14) n23) n24) n34) n35) n35) n36) n45) n45) n46) n56) ?_
    convert (((((((((m13).mul m14).mul m35).mul m36).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b23456_tp_ab).mul b23456_tp_ac using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n05) n13) n14) n15) n23) n24) n25) n26) n34) n34) n35) n35) n36) n45) n45) n46) n56) ?_
    convert (((((((((((m13).mul m14).mul m15).mul m16).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_pr_ad).mul c1345_tr_a).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ad).mul b23456_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n12) n13) n23) n24) n35) n36) n45) n46) n56) ?_
    convert (((((((m13).mul m35).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b23456_tp_ab).mul b23456_tp_ac using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n05) n34) n35) n36) n45) n46) ?_
    convert (((m35).mul m36).mul c1345_tr_a).mul b23456_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (n34) n35) n45) ?_
    convert (c1345_tr_a).mul b23456_tp_ae using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n13) n14) n23) n24) n35) n35) n36) n45) n45) n46) n56) ?_
    convert ((((((((m13).mul m14).mul m35).mul m36).mul c1345_pr_ab).mul c1345_pr_ac).mul c1345_tr_a).mul b23456_tp_ab).mul b23456_tp_ac using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n23) ?_
    convert (((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n05) n12) n13) n14) n15) n23) n23) n24) n26) n34) n35) n35) n45) n46) n56) ?_
    convert (((((((((((m13).mul m14).mul m15).mul m35).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ac).mul c1345_pr_ad).mul b23456_tp_ab).mul b23456_tp_ac).mul b23456_tp_ae using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n05) n12) n13) n13) n23) n24) n35) n36) n45) n46) n56) ?_
    convert (((((((((m12).mul m13).mul m35).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul b23456_tp_ab).mul b23456_tp_ac using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n15) n23) n26) n34) n35) n45) ?_
    convert (((((((m15).mul m35).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ab).mul c1345_pr_ad).mul b23456_tp_ae using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n12) n13) n15) n23) n26) n34) n35) n45) n46) ?_
    convert ((((((((m12).mul m15).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1345_pr_ad).mul b23456_tp_ab).mul b23456_tp_ae using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,588,601`**: full strong-anchor reflection, `R4(0123)`, `R4(1356)`, `R5(01345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_588_601 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₅ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1356 : R4 x₁ x₃ x₅ x₆ = 0 := hQ2
  have hb01345 : R5 x₀ x₁ x₃ x₄ x₅ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1356_pr_ab := r4_pr_ab hc1356
  have c1356_pr_ac := r4_pr_ac hc1356
  have c1356_pr_ad := r4_pr_ad hc1356
  have c1356_tr_a := r4_tr_a hc1356
  have b01345_tp_ab := r5_tp_ab hb01345
  have b01345_tp_ac := r5_tp_ac hb01345
  have b01345_tp_ae := r5_tp_ae hb01345
  have b01345_tp_bc := r5_tp_bc hb01345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n13) n14) n23) n34) n35) n36) n45) n56) ?_
    convert ((((((m14).mul m36).mul c0123_pr_ab).mul c1356_pr_ab).mul c1356_tr_a).mul b01345_tp_ab).mul b01345_tp_ae using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n05) n13) n14) n23) n34) n35) n36) n45) n56) ?_
    convert (((((((m12).mul m14).mul m36).mul c0123_pr_ab).mul c1356_pr_ab).mul c1356_tr_a).mul b01345_tp_ab).mul b01345_tp_ae using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n12) n13) n14) n15) n23) n36) n45) ?_
    convert (((((((m12).mul m14).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1356_pr_ac).mul b01345_tp_ac using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n05) n12) n13) n14) n15) n23) n36) n45) ?_
    convert ((((((((m12).mul m56).mul m14).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1356_pr_ac).mul b01345_tp_ac using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n13) n14) n23) n34) n35) n36) n45) n56) ?_
    convert ((((((((m12).mul m14).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_tr_a).mul b01345_tp_ab).mul b01345_tp_ae using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n04) n05) n13) n13) n14) n23) n34) n35) n36) n45) n56) ?_
    convert ((((((((((m12).mul m34).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_pr_ac).mul c1356_tr_a).mul b01345_tp_ab).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n05) n13) n35) n36) n45) n56) ?_
    convert (((((m34).mul m36).mul c1356_pr_ab).mul c1356_pr_ad).mul c1356_tr_a).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n13) n14) n34) n35) n36) n45) n56) ?_
    convert (((((m14).mul m36).mul c1356_pr_ab).mul c1356_tr_a).mul b01345_tp_ab).mul b01345_tp_ae using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n04) n05) n05) n12) n13) n13) n14) n15) n16) n23) n34) n35) n36) n45) n45) ?_
    convert (((((((((((((m12).mul m34).mul m16).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1356_pr_ac).mul c1356_pr_ad).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n05) n12) n13) n14) n15) n23) n45) ?_
    convert ((((((m34).mul m14).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n13) n14) n15) n23) n35) n36) n45) n56) ?_
    convert ((((((((m12).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_pr_ac).mul c1356_tr_a).mul b01345_tp_ab).mul b01345_tp_ac using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n04) n05) n13) n36) n45) n56) ?_
    convert ((((m34).mul m36).mul c1356_pr_ab).mul c1356_tr_a).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n04) n05) n13) n13) n14) n23) n34) n35) n45) n56) ?_
    convert (((((((((m12).mul m34).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_tr_a).mul b01345_tp_ab).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n13) n13) n14) n15) n34) n35) n36) n45) n56) ?_
    convert (((((((((m12).mul m34).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_pr_ac).mul c1356_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n05) n13) n14) n15) n23) n35) n36) n45) n56) ?_
    convert ((((((((m34).mul m14).mul m35).mul c0123_pr_ab).mul c1356_pr_ab).mul c1356_pr_ac).mul c1356_tr_a).mul b01345_tp_ac).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n13) n14) n23) n34) n35) n36) n45) ?_
    convert (((((((m12).mul m14).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c1356_tr_a).mul b01345_tp_ab).mul b01345_tp_ae using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,588,605`**: full strong-anchor reflection, `R4(0123)`, `R4(1356)`, `R5(02345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_588_605 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₅ x₆ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1356 : R4 x₁ x₃ x₅ x₆ = 0 := hQ2
  have hb02345 : R5 x₀ x₂ x₃ x₄ x₅ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1356_pr_ab := r4_pr_ab hc1356
  have c1356_pr_ac := r4_pr_ac hc1356
  have c1356_pr_ad := r4_pr_ad hc1356
  have c1356_tr_a := r4_tr_a hc1356
  have b02345_tp_ab := r5_tp_ab hb02345
  have b02345_tp_ad := r5_tp_ad hb02345
  have b02345_tp_ae := r5_tp_ae hb02345
  have b02345_tp_bc := r5_tp_bc hb02345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n13) n23) n24) n34) n35) n36) n45) n56) ?_
    convert (((((((m12).mul m13).mul m36).mul c0123_pr_ab).mul c1356_pr_ab).mul c1356_tr_a).mul b02345_tp_ab).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n13) n23) n24) n34) n35) n36) n45) n56) ?_
    convert ((((((m13).mul m36).mul c0123_pr_ab).mul c1356_pr_ab).mul c1356_tr_a).mul b02345_tp_ab).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₁ x₂ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n12) n13) n16) n23) n25) n35) ?_
    convert (((((((m12).mul m34).mul m16).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1356_pr_ad).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n12) n13) n16) n23) n25) n35) ?_
    convert ((((((((m12).mul m34).mul m56).mul m16).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1356_pr_ad).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n13) n23) n24) n34) n35) n36) n45) n56) ?_
    convert (((((((m13).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_tr_a).mul b02345_tp_ab).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n13) n23) n24) n34) n35) n36) n45) n56) ?_
    convert ((((((((m12).mul m34).mul m13).mul c1356_pr_ab).mul c1356_pr_ac).mul c1356_tr_a).mul b02345_tp_ab).mul b02345_tp_ae).mul b02345_tp_bc using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n13) n23) n35) n36) n45) n56) ?_
    convert ((((((((m12).mul m34).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_pr_ad).mul c1356_tr_a).mul b02345_tp_bc using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n13) n24) n34) n35) n36) n45) n56) ?_
    convert ((((((m12).mul m13).mul m36).mul c1356_pr_ab).mul c1356_tr_a).mul b02345_tp_ab).mul b02345_tp_ae using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n12) n13) n23) n23) n24) n34) n35) n45) ?_
    convert (((((((m12).mul m13).mul c0123_pr_ad).mul c0123_tr_a).mul b02345_tp_ab).mul b02345_tp_ad).mul b02345_tp_ae).mul b02345_tp_bc using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n04) n05) n05) n12) n13) n15) n16) n23) n23) n25) n35) n36) n45) ?_
    convert (((((((((((m12).mul m15).mul m16).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1356_pr_ac).mul c1356_pr_ad).mul b02345_tp_ad).mul b02345_tp_bc using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n13) n16) n23) n25) n35) n35) n36) n45) n56) ?_
    convert (((((((((m34).mul m16).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_pr_ad).mul c1356_tr_a).mul b02345_tp_ab).mul b02345_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₂ x₃ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n13) n23) n36) n45) n56) ?_
    convert (((((((m12).mul m34).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_tr_a).mul b02345_tp_bc using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n13) n23) n24) n34) n35) n45) n56) ?_
    convert (((((((m12).mul m34).mul m13).mul c1356_pr_ab).mul c1356_tr_a).mul b02345_tp_ab).mul b02345_tp_ae).mul b02345_tp_bc using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n04) n05) n05) n13) n16) n23) n23) n24) n25) n34) n35) n35) n36) n45) n56) ?_
    convert (((((((((((m12).mul m13).mul m16).mul m36).mul c0123_pr_ab).mul c1356_pr_ab).mul c1356_pr_ad).mul c1356_tr_a).mul b02345_tp_ab).mul b02345_tp_ad).mul b02345_tp_ae).mul b02345_tp_bc using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₅ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n05) n13) n16) n23) n25) n35) n35) n36) n45) n56) ?_
    convert (((((((((m12).mul m16).mul m35).mul m36).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_pr_ad).mul c1356_tr_a).mul b02345_tp_ad).mul b02345_tp_bc using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n13) n23) n24) n34) n35) n36) n45) ?_
    convert ((((((m13).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c1356_tr_a).mul b02345_tp_ab).mul b02345_tp_ae using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,588,610`**: full strong-anchor reflection, `R4(0123)`, `R4(1356)`, `R5(12345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_588_610 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₅ x₆ = 0)
    (hF3 : R5 x₁ x₂ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1356 : R4 x₁ x₃ x₅ x₆ = 0 := hQ2
  have hb12345 : R5 x₁ x₂ x₃ x₄ x₅ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1356_pr_ab := r4_pr_ab hc1356
  have c1356_pr_ac := r4_pr_ac hc1356
  have c1356_pr_ad := r4_pr_ad hc1356
  have c1356_tr_a := r4_tr_a hc1356
  have b12345_tp_ab := r5_tp_ab hb12345
  have b12345_tp_ac := r5_tp_ac hb12345
  have b12345_tp_ad := r5_tp_ad hb12345
  have b12345_tp_ae := r5_tp_ae hb12345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₃ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n13) n13) n16) n24) n25) n35) n36) n45) n56) ?_
    convert ((((((((m12).mul m13).mul m16).mul m36).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_pr_ad).mul c1356_tr_a).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₃ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n13) n13) n16) n24) n25) n35) n36) n45) n56) ?_
    convert (((((((m13).mul m16).mul m36).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_pr_ad).mul c1356_tr_a).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n12) n13) n14) n16) n23) n23) n25) n35) ?_
    convert ((((((((m12).mul m14).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1356_pr_ad).mul b12345_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n12) n13) n14) n16) n23) n23) n25) n35) ?_
    convert (((((((((m12).mul m56).mul m14).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1356_pr_ad).mul b12345_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n13) n16) n24) n25) n35) n36) n45) n56) ?_
    convert ((((((m13).mul m16).mul m36).mul c1356_pr_ab).mul c1356_pr_ad).mul c1356_tr_a).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n05) n12) n13) n14) n16) n23) n23) n24) n25) n34) n35) n35) n36) n45) n56) ?_
    convert (((((((((((m13).mul m14).mul m16).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c1356_pr_ab).mul c1356_pr_ad).mul c1356_tr_a).mul b12345_tp_ab).mul b12345_tp_ad).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n14) n15) n23) n23) n24) n25) n34) n35) n35) n36) n45) n56) ?_
    convert ((((((((((m14).mul c0123_pr_ab).mul c0123_pr_ad).mul c1356_pr_ab).mul c1356_pr_ac).mul c1356_pr_ad).mul c1356_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ad).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₃ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n13) n13) n16) n24) n25) n35) n36) n45) n56) ?_
    convert (((((((((m12).mul m13).mul m16).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c1356_pr_ab).mul c1356_pr_ad).mul c1356_tr_a).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n15) n16) n23) n24) n34) n35) n36) n45) ?_
    convert (((((((m13).mul m16).mul m36).mul c0123_tr_a).mul c1356_pr_ac).mul c1356_pr_ad).mul b12345_tp_ab).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n05) n12) n13) n15) n16) n23) n24) n25) n34) n35) n45) ?_
    convert ((((((m15).mul m16).mul c0123_tr_a).mul c1356_pr_ad).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n12) n13) n13) n14) n23) n23) n24) n25) n35) n45) ?_
    convert ((((((((m12).mul m13).mul m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n14) n15) n23) n23) n24) n25) n34) n35) n36) n45) n56) ?_
    convert (((((((((m14).mul c0123_pr_ab).mul c0123_pr_ad).mul c1356_pr_ab).mul c1356_pr_ac).mul c1356_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ad).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n05) n12) n13) n14) n15) n16) n23) n23) n24) n25) n34) n35) n35) n36) n45) n56) ?_
    convert ((((((((((((m13).mul m14).mul m16).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c1356_pr_ab).mul c1356_pr_ac).mul c1356_pr_ad).mul c1356_tr_a).mul b12345_tp_ab).mul b12345_tp_ad).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n15) n23) n24) n34) n35) n36) n56) ?_
    convert (((((((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c1356_pr_ab).mul c1356_pr_ac).mul c1356_tr_a).mul b12345_tp_ab).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n15) n16) n23) n24) n25) n34) n35) n35) n36) n45) n56) ?_
    convert ((((((((((m16).mul m35).mul c0123_pr_ab).mul c0123_pr_ad).mul c1356_pr_ab).mul c1356_pr_ac).mul c1356_pr_ad).mul c1356_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₃ * q x₁ x₆ * q x₂ x₄ * q x₂ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n13) n16) n24) n25) n35) n36) n45) ?_
    convert (((((m13).mul m16).mul m36).mul c1356_pr_ad).mul c1356_tr_a).mul b12345_tp_ac using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,589,610`**: full strong-anchor reflection, `R4(0123)`, `R4(1456)`, `R5(12345)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_589_610 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₄ x₅ x₆ = 0)
    (hF3 : R5 x₁ x₂ x₃ x₄ x₅ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hc1456 : R4 x₁ x₄ x₅ x₆ = 0 := hQ2
  have hb12345 : R5 x₁ x₂ x₃ x₄ x₅ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have c1456_pr_ab := r4_pr_ab hc1456
  have c1456_pr_ac := r4_pr_ac hc1456
  have c1456_pr_ad := r4_pr_ad hc1456
  have c1456_tr_a := r4_tr_a hc1456
  have b12345_tp_ab := r5_tp_ab hb12345
  have b12345_tp_ac := r5_tp_ac hb12345
  have b12345_tp_ae := r5_tp_ae hb12345
  have b12345_tp_bc := r5_tp_bc hb12345
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n23) n45) n46) n56) ?_
    convert ((((c0123_pr_ab).mul c1456_pr_ab).mul c1456_pr_ac).mul c1456_tr_a).mul b12345_tp_bc using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n14) n15) n23) n45) n46) n56) ?_
    convert (((((m12).mul c0123_pr_ab).mul c1456_pr_ab).mul c1456_pr_ac).mul c1456_tr_a).mul b12345_tp_bc using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n12) n13) n13) n16) n23) n24) n25) n45) ?_
    convert ((((((((m12).mul m13).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1456_pr_ad).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n05) n12) n13) n13) n16) n23) n24) n25) n45) ?_
    convert (((((((((m12).mul m56).mul m13).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1456_pr_ad).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n14) n15) n23) n45) n46) n56) ?_
    convert ((((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c1456_pr_ab).mul c1456_pr_ac).mul c1456_tr_a).mul b12345_tp_bc using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n14) n15) n16) n23) n23) n24) n25) n34) n35) n45) n45) n46) ?_
    convert (((((((((m14).mul m16).mul m35).mul c0123_tr_a).mul c1456_pr_ac).mul c1456_pr_ad).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ae).mul b12345_tp_bc using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n12) n13) n14) n15) n23) n24) n25) n34) n35) n45) n45) n46) n56) ?_
    convert ((((((((((m12).mul m16).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c1456_pr_ab).mul c1456_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ae).mul b12345_tp_bc using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₁ x₄ * q x₁ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n14) n15) n45) n46) n56) ?_
    convert (((c1456_pr_ab).mul c1456_pr_ac).mul c1456_tr_a).mul b12345_tp_bc using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n15) n16) n23) n24) n34) n35) n45) n46) ?_
    convert (((((((m13).mul m16).mul m35).mul c0123_tr_a).mul c1456_pr_ac).mul c1456_pr_ad).mul b12345_tp_ab).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n05) n12) n13) n14) n15) n23) n24) n34) n35) n45) n46) n56) ?_
    convert ((((((((((m12).mul m13).mul m14).mul m15).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c1456_pr_ab).mul c1456_tr_a).mul b12345_tp_ab).mul b12345_tp_ae using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n05) n12) n13) n14) n16) n23) n24) n25) n35) n45) n45) n46) n56) ?_
    convert ((((((((((m13).mul m14).mul m16).mul m35).mul c0123_pr_ab).mul c0123_pr_ad).mul c1456_pr_ab).mul c1456_pr_ad).mul c1456_tr_a).mul b12345_tp_ab).mul b12345_tp_ac using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n14) n15) n23) n23) n24) n34) n45) ?_
    convert (((((m13).mul m14).mul c0123_tr_a).mul b12345_tp_ab).mul b12345_tp_ae).mul b12345_tp_bc using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n05) n12) n13) n14) n15) n23) n24) n34) n35) n45) n45) n46) n56) ?_
    convert ((((((((((m12).mul m13).mul m35).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c1456_pr_ab).mul c1456_tr_a).mul b12345_tp_ab).mul b12345_tp_ae).mul b12345_tp_bc using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n12) n13) n14) n15) n16) n23) n24) n25) n34) n35) n45) n45) n46) n56) ?_
    convert (((((((((((m12).mul m16).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c1456_pr_ab).mul c1456_pr_ad).mul c1456_tr_a).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ae).mul b12345_tp_bc using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n14) n15) n16) n23) n23) n24) n25) n34) n35) n45) n45) ?_
    convert ((((((((m14).mul m16).mul m35).mul c0123_tr_a).mul c1456_pr_ad).mul b12345_tp_ab).mul b12345_tp_ac).mul b12345_tp_ae).mul b12345_tp_bc using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n23) ?_
    convert (((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul c1456_pr_ab using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,601,603`**: full strong-anchor reflection, `R4(0123)`, `R5(01345)`, `R5(01356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_601_603 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hF2 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hb01345 : R5 x₀ x₁ x₃ x₄ x₅ = 0 := hF2
  have hb01356 : R5 x₀ x₁ x₃ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have b01345_tp_ab := r5_tp_ab hb01345
  have b01345_tp_ac := r5_tp_ac hb01345
  have b01345_tp_ad := r5_tp_ad hb01345
  have b01345_tp_ae := r5_tp_ae hb01345
  have b01345_tp_bc := r5_tp_bc hb01345
  have b01356_tp_ab := r5_tp_ab hb01356
  have b01356_tp_ac := r5_tp_ac hb01356
  have b01356_tp_ae := r5_tp_ae hb01356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n06) n12) n13) n13) n14) n15) n23) n34) n35) n45) ?_
    convert (((((((((m12).mul m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n12) n13) n13) n14) n15) n23) n34) n35) n45) ?_
    convert ((((((((m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n06) n12) n13) n13) n15) n23) n35) ?_
    convert ((((((((m12).mul m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ad).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n12) n13) n13) n15) n23) n35) ?_
    convert (((((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ad).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n06) n12) n13) n14) n15) n23) n34) n35) n45) ?_
    convert (((((((m56).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n12) n13) n13) n14) n23) n34) n35) n45) ?_
    convert ((((((m14).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n04) n05) n05) n06) n12) n13) n13) n13) n14) n15) n15) n23) n34) n35) n35) n36) n45) n45) n56) ?_
    convert ((((((((((((((m12).mul m56).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc).mul b01356_tp_ab).mul b01356_tp_ac).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n05) n06) n12) n13) n13) n14) n15) n34) n35) n45) ?_
    convert ((((((((m12).mul m56).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n04) n05) n05) n06) n12) n13) n13) n15) n16) n23) n35) n36) n45) n56) ?_
    convert ((((((((((((m12).mul m34).mul m56).mul m16).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_bc).mul b01356_tp_ab).mul b01356_tp_ac).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n05) n12) n13) n14) n15) n23) n45) ?_
    convert ((((((m34).mul m14).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n12) n13) n14) n15) n23) n35) n45) ?_
    convert ((((((m34).mul m14).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n04) n05) n06) n12) n13) n13) n14) n15) n23) n45) ?_
    convert (((((((((m12).mul m34).mul m56).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_bc).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n05) n05) n06) n12) n13) n13) n14) n15) n23) n34) n35) n45) n45) ?_
    convert ((((((((((m34).mul m56).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b01345_tp_bc).mul b01356_tp_ae using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n12) n13) n13) n14) n15) n23) n34) n35) n45) ?_
    convert (((((((c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n04) n05) n12) n13) n13) n14) n15) n23) n35) n45) ?_
    convert ((((((((m12).mul m14).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n06) n12) n13) n14) n15) n23) n35) n36) n45) ?_
    convert (((((((m56).mul m14).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01356_tp_ab).mul b01356_tp_ae using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,601,604`**: full strong-anchor reflection, `R4(0123)`, `R5(01345)`, `R5(01456)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_601_604 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hF2 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hb01345 : R5 x₀ x₁ x₃ x₄ x₅ = 0 := hF2
  have hb01456 : R5 x₀ x₁ x₄ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have b01345_tp_ab := r5_tp_ab hb01345
  have b01345_tp_ac := r5_tp_ac hb01345
  have b01345_tp_ad := r5_tp_ad hb01345
  have b01345_tp_ae := r5_tp_ae hb01345
  have b01345_tp_bc := r5_tp_bc hb01345
  have b01456_tp_ab := r5_tp_ab hb01456
  have b01456_tp_ac := r5_tp_ac hb01456
  have b01456_tp_ae := r5_tp_ae hb01456
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n12) n13) n13) n14) n15) n23) n34) n35) n45) ?_
    convert ((((((((((m12).mul m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n06) n12) n13) n13) n14) n15) n23) n34) n35) n45) ?_
    convert (((((((((m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n06) n12) n13) n14) n15) n23) n45) ?_
    convert (((((((m12).mul m56).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n14) n15) n23) n45) ?_
    convert ((((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n06) n12) n13) n14) n15) n23) n34) n35) n45) ?_
    convert ((((((((m34).mul m56).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n12) n13) n13) n14) n23) n34) n35) n45) ?_
    convert ((((((m14).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n04) n05) n05) n06) n12) n13) n13) n14) n15) n23) n34) n35) n45) n45) n46) n56) ?_
    convert ((((((((((((m12).mul m56).mul m35).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ae).mul b01345_tp_bc).mul b01456_tp_ab).mul b01456_tp_ac).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n12) n13) n13) n14) n15) n34) n35) n45) ?_
    convert (((((((((m12).mul m34).mul m56).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n04) n04) n05) n05) n06) n12) n13) n13) n14) n15) n15) n16) n23) n35) n45) n45) n46) n56) ?_
    convert ((((((((((((((m12).mul m34).mul m56).mul m16).mul m35).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_bc).mul b01456_tp_ab).mul b01456_tp_ac).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n05) n12) n13) n14) n15) n23) n45) ?_
    convert ((((((m34).mul m14).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n12) n13) n14) n15) n23) n35) n45) ?_
    convert ((((((m34).mul m14).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n06) n12) n13) n13) n14) n15) n23) n45) ?_
    convert ((((((((m12).mul m56).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ad).mul b01345_tp_bc).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n05) n06) n12) n13) n13) n14) n15) n23) n34) n35) n45) n45) ?_
    convert (((((((((m56).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc).mul b01456_tp_ae using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n12) n13) n13) n14) n15) n23) n34) n35) n45) ?_
    convert (((((((c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n04) n05) n12) n13) n13) n14) n15) n23) n35) n45) ?_
    convert ((((((((m12).mul m14).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₆ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n05) n06) n12) n13) n14) n15) n23) n35) n45) n46) ?_
    convert ((((((((m34).mul m56).mul m14).mul m35).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ad).mul b01456_tp_ab).mul b01456_tp_ae using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,601,607`**: full strong-anchor reflection, `R4(0123)`, `R5(01345)`, `R5(02356)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_601_607 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hF2 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₂ x₃ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hb01345 : R5 x₀ x₁ x₃ x₄ x₅ = 0 := hF2
  have hb02356 : R5 x₀ x₂ x₃ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have b01345_tp_ab := r5_tp_ab hb01345
  have b01345_tp_ac := r5_tp_ac hb01345
  have b01345_tp_ad := r5_tp_ad hb01345
  have b01345_tp_ae := r5_tp_ae hb01345
  have b01345_tp_bc := r5_tp_bc hb01345
  have b02356_tp_ab := r5_tp_ab hb02356
  have b02356_tp_ac := r5_tp_ac hb02356
  have b02356_tp_ad := r5_tp_ad hb02356
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n04) n05) n05) n12) n13) n13) n14) n15) n23) n23) n26) n34) n35) n36) n45) ?_
    convert ((((((((((((m12).mul m34).mul m14).mul m15).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n04) n05) n05) n12) n13) n13) n14) n15) n23) n23) n26) n34) n35) n36) n45) ?_
    convert (((((((((((m34).mul m14).mul m15).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₆ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n05) n12) n13) n14) n15) n23) n23) n26) n36) n45) ?_
    convert (((((((((m12).mul m14).mul m15).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₆ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n05) n05) n12) n13) n14) n15) n23) n23) n26) n36) n45) ?_
    convert ((((((((((m12).mul m56).mul m14).mul m15).mul m36).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n04) n05) n05) n12) n13) n14) n15) n23) n23) n26) n34) n35) n36) n45) ?_
    convert ((((((((((m34).mul m14).mul m15).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n12) n13) n13) n14) n23) n34) n35) n45) ?_
    convert ((((((m14).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₂ x₃ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n04) n05) n05) n12) n13) n13) n14) n23) n23) n25) n26) n34) n35) n36) n45) n56) ?_
    convert ((((((((((((m34).mul m14).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ae).mul b01345_tp_bc).mul b02356_tp_ab).mul b02356_tp_ac).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n04) n05) n05) n12) n13) n13) n14) n15) n23) n26) n34) n35) n36) n45) ?_
    convert (((((((((((m12).mul m34).mul m14).mul m15).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n04) n05) n12) n13) n13) n14) n15) n23) n23) n26) n35) n36) n45) n56) ?_
    convert ((((((((((m14).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_bc).mul b02356_tp_ab).mul b02356_tp_ac).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n05) n12) n13) n14) n15) n23) n45) ?_
    convert ((((((m34).mul m14).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n12) n13) n14) n15) n23) n35) n45) ?_
    convert ((((((m34).mul m14).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n05) n12) n13) n13) n15) n23) n26) n36) n45) ?_
    convert ((((((((m12).mul m15).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ad).mul b01345_tp_bc).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₃ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n04) n05) n05) n12) n13) n13) n14) n15) n23) n23) n26) n34) n35) n45) ?_
    convert (((((((((m14).mul m15).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc).mul b02356_tp_ad using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n12) n13) n13) n14) n15) n23) n34) n35) n45) ?_
    convert (((((((c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n04) n05) n12) n13) n13) n14) n15) n23) n35) n45) ?_
    convert ((((((((m12).mul m14).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₆ * q x₃ x₅ * q x₃ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n12) n13) n15) n23) n26) n35) n36) ?_
    convert (((((((m12).mul m34).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ad).mul b02356_tp_ab).mul b02356_tp_ad using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,601,608`**: full strong-anchor reflection, `R4(0123)`, `R5(01345)`, `R5(02456)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_601_608 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hF2 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₂ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hb01345 : R5 x₀ x₁ x₃ x₄ x₅ = 0 := hF2
  have hb02456 : R5 x₀ x₂ x₄ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have b01345_tp_ab := r5_tp_ab hb01345
  have b01345_tp_ac := r5_tp_ac hb01345
  have b01345_tp_ad := r5_tp_ad hb01345
  have b01345_tp_ae := r5_tp_ae hb01345
  have b01345_tp_bc := r5_tp_bc hb01345
  have b02456_tp_ab := r5_tp_ab hb02456
  have b02456_tp_ac := r5_tp_ac hb02456
  have b02456_tp_ad := r5_tp_ad hb02456
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n05) n05) n12) n13) n13) n14) n15) n23) n24) n26) n34) n35) n45) n46) ?_
    convert (((((((((((m12).mul m13).mul m15).mul m35).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n05) n05) n12) n13) n13) n14) n15) n23) n24) n26) n34) n35) n45) n46) ?_
    convert ((((((((((m13).mul m15).mul m35).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n04) n05) n12) n13) n13) n15) n23) n24) n26) n35) n46) ?_
    convert ((((((((((m12).mul m34).mul m13).mul m15).mul m35).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ad).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n04) n05) n05) n12) n13) n13) n15) n23) n24) n26) n35) n46) ?_
    convert (((((((((((m12).mul m34).mul m56).mul m13).mul m15).mul m35).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ad).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n05) n05) n12) n13) n14) n15) n23) n24) n26) n34) n35) n45) n46) ?_
    convert (((((((((m13).mul m15).mul m35).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n12) n13) n13) n14) n23) n34) n35) n45) ?_
    convert ((((((m14).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₅ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n04) n04) n05) n05) n12) n13) n13) n13) n14) n15) n23) n24) n25) n26) n34) n35) n45) n45) n46) n56) ?_
    convert ((((((((((((((m34).mul m13).mul m16).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc).mul b02456_tp_ab).mul b02456_tp_ac).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n05) n05) n12) n13) n13) n14) n15) n24) n26) n34) n35) n45) n46) ?_
    convert ((((((((((m12).mul m13).mul m15).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n04) n05) n12) n13) n13) n23) n24) n26) n45) n46) n56) ?_
    convert ((((((((m13).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_bc).mul b02456_tp_ab).mul b02456_tp_ac).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n05) n12) n13) n14) n15) n23) n45) ?_
    convert ((((((m34).mul m14).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n12) n13) n14) n15) n23) n35) n45) ?_
    convert ((((((m34).mul m14).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n03) n04) n05) n05) n12) n13) n13) n14) n15) n23) n24) n26) n45) n46) ?_
    convert (((((((((((m12).mul m34).mul m13).mul m14).mul m15).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_bc).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n03) n03) n03) n04) n05) n05) n05) n12) n13) n13) n14) n15) n23) n24) n26) n34) n35) n45) n45) n46) ?_
    convert ((((((((((((m34).mul m13).mul m15).mul m35).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ae).mul b01345_tp_bc).mul b02456_tp_ad using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n12) n13) n13) n14) n15) n23) n34) n35) n45) ?_
    convert (((((((c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n04) n05) n12) n13) n13) n14) n15) n23) n35) n45) ?_
    convert ((((((((m12).mul m14).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₂ x₄ * q x₂ x₆ * q x₄ x₅ * q x₄ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n01) n02) n03) n03) n05) n12) n13) n14) n15) n23) n24) n26) n45) n46) ?_
    convert ((((((((m12).mul m13).mul m14).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b02456_tp_ab).mul b02456_tp_ad using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

/-- **`C = 0` for census row `560,601,614`**: full strong-anchor reflection, `R4(0123)`, `R5(01345)`, `R5(13456)`. On the guarded chart all 21 radicands are squares. -/
theorem c0_row_560_601_614 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hF2 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hq
  obtain ⟨⟨n01, n02, n03, n04, n05, n06⟩, ⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56⟩ := hq
  have hc0123 : R4 x₀ x₁ x₂ x₃ = 0 := hQ1
  have hb01345 : R5 x₀ x₁ x₃ x₄ x₅ = 0 := hF2
  have hb13456 : R5 x₁ x₃ x₄ x₅ x₆ = 0 := hF3
  have m12 := show IsSquare (q x₀ x₁ * q x₀ x₂) from ExceptionalIdentities.refl_spoke x₀ x₁ x₂ h h12 hh
  have m34 := show IsSquare (q x₀ x₃ * q x₀ x₄) from ExceptionalIdentities.refl_spoke x₀ x₃ x₄ h h34 hh
  have m56 := show IsSquare (q x₀ x₅ * q x₀ x₆) from ExceptionalIdentities.refl_spoke x₀ x₅ x₆ h h56 hh
  have m13 := show IsSquare (q x₁ x₃ * q x₂ x₄ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₃ x₄ h h12 h34 hh
  have m14 := show IsSquare (q x₁ x₄ * q x₂ x₃ * q x₀ x₁ * q x₀ x₃) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₃ x₄ h12 h34
  have m15 := show IsSquare (q x₁ x₅ * q x₂ x₆ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₁ x₂ x₅ x₆ h h12 h56 hh
  have m16 := show IsSquare (q x₁ x₆ * q x₂ x₅ * q x₀ x₁ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₁ x₂ x₅ x₆ h12 h56
  have m35 := show IsSquare (q x₃ x₅ * q x₄ x₆ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_parallel x₀ x₃ x₄ x₅ x₆ h h34 h56 hh
  have m36 := show IsSquare (q x₃ x₆ * q x₄ x₅ * q x₀ x₃ * q x₀ x₅) from ExceptionalIdentities.refl_cross x₀ x₃ x₄ x₅ x₆ h34 h56
  have c0123_pr_ab := r4_pr_ab hc0123
  have c0123_pr_ac := r4_pr_ac hc0123
  have c0123_pr_ad := r4_pr_ad hc0123
  have c0123_tr_a := r4_tr_a hc0123
  have b01345_tp_ab := r5_tp_ab hb01345
  have b01345_tp_ac := r5_tp_ac hb01345
  have b01345_tp_ad := r5_tp_ad hb01345
  have b01345_tp_ae := r5_tp_ae hb01345
  have b01345_tp_bc := r5_tp_bc hb01345
  have b13456_tp_ab := r5_tp_ab hb13456
  have b13456_tp_ac := r5_tp_ac hb13456
  have b13456_tp_ae := r5_tp_ae hb13456
  have e01 : IsSquare (q x₀ x₁) := by
    refine sq_cancel (Z := q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n03) n03) n05) n12) n13) n14) n23) n35) n36) n45) n46) n56) ?_
    convert ((((((m14).mul m35).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e02 : IsSquare (q x₀ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n12) n13) n14) n23) n35) n36) n45) n46) n56) ?_
    convert (((((((m12).mul m14).mul m35).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e03 : IsSquare (q x₀ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n12) n13) n23) ?_
    convert ((((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e04 : IsSquare (q x₀ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert (((((m12).mul m34).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e05 : IsSquare (q x₀ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n03) n04) n05) n12) n13) n13) n14) n14) n15) n23) n34) n35) n35) n36) n45) n45) n46) n56) ?_
    convert (((((((((((m34).mul m14).mul m35).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e06 : IsSquare (q x₀ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n03) n04) n05) n05) n12) n13) n13) n14) n14) n15) n23) n34) n35) n35) n36) n45) n45) n46) n56) ?_
    convert ((((((((((((m34).mul m56).mul m14).mul m35).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e12 : IsSquare (q x₁ x₂) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n13) n23) ?_
    convert (((m12).mul c0123_pr_ab).mul c0123_pr_ac).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e13 : IsSquare (q x₁ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n05) n12) n13) n14) n23) n35) n36) n45) n46) n56) ?_
    convert ((((((((m12).mul m14).mul m35).mul m36).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e14 : IsSquare (q x₁ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n12) n13) n23) ?_
    convert ((((m12).mul m14).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e15 : IsSquare (q x₁ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n12) n13) n13) n14) n23) n34) n35) n45) ?_
    convert ((((((m14).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e16 : IsSquare (q x₁ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n12) n13) n14) n23) n34) n35) n35) n36) n45) n45) n46) n56) ?_
    convert ((((((((m14).mul m35).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae using 1 <;> first | ring | rfl
  have e23 : IsSquare (q x₂ x₃) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n05) n12) n13) n14) n23) n35) n36) n45) n46) n56) ?_
    convert (((((((m14).mul m35).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e24 : IsSquare (q x₂ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₁ x₂ * q x₁ x₃ * q x₂ x₃) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n12) n13) n23) ?_
    convert (((m13).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a using 1 <;> first | ring | rfl
  have e25 : IsSquare (q x₂ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₄ * q x₁ x₅ * q x₁ x₆ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n03) n04) n05) n05) n12) n13) n13) n14) n14) n15) n16) n23) n34) n35) n35) n36) n45) n45) n46) n56) ?_
    convert ((((((((((((m34).mul m14).mul m16).mul m35).mul m36).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae).mul b13456_tp_ab).mul b13456_tp_ac).mul b13456_tp_ae using 1 <;> first | ring | rfl
  have e26 : IsSquare (q x₂ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n05) n12) n13) n14) n15) n23) n45) ?_
    convert ((((((m34).mul m14).mul m15).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e34 : IsSquare (q x₃ x₄) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n12) n13) n14) n15) n23) n35) n45) ?_
    convert ((((((m34).mul m14).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad using 1 <;> first | ring | rfl
  have e35 : IsSquare (q x₃ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n03) n04) n05) n05) n12) n13) n13) n14) n23) n34) n35) n36) n45) n45) n46) n56) ?_
    convert ((((((((((m34).mul m35).mul m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ae).mul b01345_tp_bc).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e36 : IsSquare (q x₃ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅ * q x₄ x₆ * q x₅ x₆) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n04) n05) n12) n13) n13) n14) n23) n35) n45) n46) n56) ?_
    convert (((((((((m12).mul m34).mul m14).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_bc).mul b13456_tp_ab).mul b13456_tp_ac using 1 <;> first | ring | rfl
  have e45 : IsSquare (q x₄ x₅) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n04) n05) n12) n13) n13) n14) n15) n23) n34) n35) n45) ?_
    convert (((((((c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_ae).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e46 : IsSquare (q x₄ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₂ * q x₀ x₃ * q x₀ x₃ * q x₀ x₄ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₃ * q x₁ x₄ * q x₁ x₅ * q x₂ x₃ * q x₃ x₅ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n02) n03) n03) n04) n05) n12) n13) n13) n14) n15) n23) n35) n45) ?_
    convert ((((((((m12).mul m14).mul m35).mul c0123_pr_ac).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ac).mul b01345_tp_ad).mul b01345_tp_bc using 1 <;> first | ring | rfl
  have e56 : IsSquare (q x₅ x₆) := by
    refine sq_cancel (Z := q x₀ x₁ * q x₀ x₃ * q x₀ x₅ * q x₁ x₂ * q x₁ x₃ * q x₁ x₄ * q x₂ x₃ * q x₃ x₄ * q x₃ x₅ * q x₃ x₆ * q x₄ x₅) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (n01) n03) n05) n12) n13) n14) n23) n34) n35) n36) n45) ?_
    convert ((((((m36).mul c0123_pr_ab).mul c0123_pr_ad).mul c0123_tr_a).mul b01345_tp_ab).mul b01345_tp_ae).mul b13456_tp_ac using 1 <;> first | ring | rfl
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_of_q e01, sq_of_q e02, sq_of_q e03, sq_of_q e04, sq_of_q e05, sq_of_q e06⟩, ⟨sq_of_q e12, sq_of_q e13, sq_of_q e14, sq_of_q e15, sq_of_q e16⟩, ⟨sq_of_q e23, sq_of_q e24, sq_of_q e25, sq_of_q e26⟩, ⟨sq_of_q e34, sq_of_q e35, sq_of_q e36⟩, ⟨sq_of_q e45, sq_of_q e46⟩, sq_of_q e56⟩

end ExceptionalRows
