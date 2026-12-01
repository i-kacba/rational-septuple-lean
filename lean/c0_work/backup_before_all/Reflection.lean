import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-!
# Fact 6: reflection symmetry

For a slope `τ`, the map `ι τ x = (τ - x)/(1 + τ x)` is an involution, and

* `τ · ι x + 1 = (1 + τ²)/(1 + τ x)`,
* `x · ι x + 1 = (1 + 2τx - x²)/(1 + τ x)`,
* `ι x · ι y + 1 = (1 + τ²)(1 + x y)/((1 + τ x)(1 + τ y))`,
* `x · ι y + 1 = (1 + τ(x + y) - x y)/(1 + τ y)`.

Consequently `{τ, x₁, x₂, x₃, ι x₁, ι x₂, ι x₃}` is a rational Diophantine septuple as soon as
`1 + τ²`, the `1 + τ xₖ`, the `1 + 2τxₖ - xₖ²`, the `1 + xₖ xₗ` and the
`1 + τ(xₖ + xₗ) - xₖ xₗ` are squares and the seven entries are distinct and nonzero
(`reflection_septuple`). The conditions `1 + τ xₖ ≠ 0` are not needed as hypotheses:
they follow from `ι τ xₖ ≠ 0`.
-/

namespace Septuple

open DiophantineTuple

/-- A list of distinct nonzero rationals whose pairwise products plus one are squares (checked
on the pairs in list order) is a rational Diophantine tuple with as many elements as the list. -/
theorem tuple_of_pairwise (L : List ℚ) (hnd : L.Nodup) (h0 : ∀ x ∈ L, x ≠ 0)
    (hsq : L.Pairwise fun x y => IsSquare (x * y + 1)) :
    IsRationalDiophantineTuple L.toFinset ∧ L.toFinset.card = L.length := by
  have : Std.Symm fun x y : ℚ => IsSquare (x * y + 1) := ⟨fun a b h => by rwa [mul_comm]⟩
  refine ⟨⟨fun x hx => h0 x (List.mem_toFinset.mp hx), fun x hx y hy hxy => ?_⟩,
    List.toFinset_card_of_nodup hnd⟩
  exact hsq.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy

/-- The reflection `x ↦ (τ - x)/(1 + τ x)` attached to the slope `τ`. -/
def ι (τ x : ℚ) : ℚ := (τ - x) / (1 + τ * x)

theorem one_add_mul_ne_zero_of_ι_ne_zero {τ x : ℚ} (h : ι τ x ≠ 0) : 1 + τ * x ≠ 0 := by
  intro h0
  exact h (by simp [ι, h0])

theorem tau_mul_ι_add_one {τ x : ℚ} (hx : 1 + τ * x ≠ 0) :
    τ * ι τ x + 1 = (1 + τ ^ 2) / (1 + τ * x) := by
  unfold ι
  field_simp
  ring

theorem mul_ι_self_add_one {τ x : ℚ} (hx : 1 + τ * x ≠ 0) :
    x * ι τ x + 1 = (1 + 2 * τ * x - x ^ 2) / (1 + τ * x) := by
  unfold ι
  rw [mul_div_assoc', div_add_one hx]
  congr 1
  ring

theorem ι_mul_ι_add_one {τ x y : ℚ} (hx : 1 + τ * x ≠ 0) (hy : 1 + τ * y ≠ 0) :
    ι τ x * ι τ y + 1 = (1 + τ ^ 2) * (1 + x * y) / ((1 + τ * x) * (1 + τ * y)) := by
  unfold ι
  field_simp
  ring

theorem mul_ι_add_one {τ x y : ℚ} (hy : 1 + τ * y ≠ 0) :
    x * ι τ y + 1 = (1 + τ * (x + y) - x * y) / (1 + τ * y) := by
  unfold ι
  field_simp
  ring

/-- `ι τ` is an involution away from its pole. -/
theorem ι_ι {τ x : ℚ} (hx : 1 + τ * x ≠ 0) : ι τ (ι τ x) = x := by
  have hτ : 1 + τ ^ 2 ≠ 0 := by positivity
  have h1 : 1 + τ * ι τ x = (1 + τ ^ 2) / (1 + τ * x) := by
    rw [add_comm]
    exact tau_mul_ι_add_one hx
  show (τ - ι τ x) / (1 + τ * ι τ x) = x
  rw [h1]
  unfold ι
  field_simp
  ring

/- Square conditions for each kind of pair. -/

section pairs

variable {τ x y : ℚ}

theorem sq_tau_x (h : IsSquare (1 + τ * x)) : IsSquare (τ * x + 1) := by
  rwa [add_comm]

theorem sq_x_y (h : IsSquare (1 + x * y)) : IsSquare (x * y + 1) := by
  rwa [add_comm]

theorem sq_tau_ι (hτ : IsSquare (1 + τ ^ 2)) (hx : IsSquare (1 + τ * x))
    (hx0 : 1 + τ * x ≠ 0) : IsSquare (τ * ι τ x + 1) := by
  rw [tau_mul_ι_add_one hx0]
  exact hτ.div hx

theorem sq_x_ιx (hx : IsSquare (1 + τ * x)) (hk : IsSquare (1 + 2 * τ * x - x ^ 2))
    (hx0 : 1 + τ * x ≠ 0) : IsSquare (x * ι τ x + 1) := by
  rw [mul_ι_self_add_one hx0]
  exact hk.div hx

theorem sq_x_ιy (hy : IsSquare (1 + τ * y)) (hxy : IsSquare (1 + τ * (x + y) - x * y))
    (hy0 : 1 + τ * y ≠ 0) : IsSquare (x * ι τ y + 1) := by
  rw [mul_ι_add_one hy0]
  exact hxy.div hy

theorem sq_ι_ι (hτ : IsSquare (1 + τ ^ 2)) (hx : IsSquare (1 + τ * x)) (hy : IsSquare (1 + τ * y))
    (hxy : IsSquare (1 + x * y)) (hx0 : 1 + τ * x ≠ 0) (hy0 : 1 + τ * y ≠ 0) :
    IsSquare (ι τ x * ι τ y + 1) := by
  rw [ι_mul_ι_add_one hx0 hy0]
  exact (hτ.mul hxy).div (hx.mul hy)

theorem cross_symm (h : IsSquare (1 + τ * (x + y) - x * y)) :
    IsSquare (1 + τ * (y + x) - y * x) := by
  rwa [add_comm y, mul_comm y]

end pairs

/- The septuple. -/

section septuple

variable {τ x₁ x₂ x₃ : ℚ}
  (hτ : IsSquare (1 + τ ^ 2))
  (a₁ : IsSquare (1 + τ * x₁)) (a₂ : IsSquare (1 + τ * x₂)) (a₃ : IsSquare (1 + τ * x₃))
  (b₁ : IsSquare (1 + 2 * τ * x₁ - x₁ ^ 2)) (b₂ : IsSquare (1 + 2 * τ * x₂ - x₂ ^ 2))
  (b₃ : IsSquare (1 + 2 * τ * x₃ - x₃ ^ 2))
  (c₁₂ : IsSquare (1 + x₁ * x₂)) (c₁₃ : IsSquare (1 + x₁ * x₃)) (c₂₃ : IsSquare (1 + x₂ * x₃))
  (d₁₂ : IsSquare (1 + τ * (x₁ + x₂) - x₁ * x₂)) (d₁₃ : IsSquare (1 + τ * (x₁ + x₃) - x₁ * x₃))
  (d₂₃ : IsSquare (1 + τ * (x₂ + x₃) - x₂ * x₃))
  (hnd : [τ, x₁, x₂, x₃, ι τ x₁, ι τ x₂, ι τ x₃].Nodup)
  (h0 : ∀ x ∈ [τ, x₁, x₂, x₃, ι τ x₁, ι τ x₂, ι τ x₃], x ≠ 0)
include hτ a₁ a₂ a₃ b₁ b₂ b₃ c₁₂ c₁₃ c₂₃ d₁₂ d₁₃ d₂₃ hnd h0

/-- **Fact 6.** Nine square conditions on `(τ, x₁, x₂, x₃)` (plus `1 + τ²` square) make
`{τ, x₁, x₂, x₃, ι x₁, ι x₂, ι x₃}` a rational Diophantine septuple, provided the seven entries
are distinct and nonzero. -/
theorem reflection_septuple :
    IsRationalDiophantineTuple [τ, x₁, x₂, x₃, ι τ x₁, ι τ x₂, ι τ x₃].toFinset ∧
      [τ, x₁, x₂, x₃, ι τ x₁, ι τ x₂, ι τ x₃].toFinset.card = 7 := by
  have n₁ : 1 + τ * x₁ ≠ 0 := one_add_mul_ne_zero_of_ι_ne_zero (h0 _ (by simp))
  have n₂ : 1 + τ * x₂ ≠ 0 := one_add_mul_ne_zero_of_ι_ne_zero (h0 _ (by simp))
  have n₃ : 1 + τ * x₃ ≠ 0 := one_add_mul_ne_zero_of_ι_ne_zero (h0 _ (by simp))
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨sq_tau_x a₁, sq_tau_x a₂, sq_tau_x a₃,
      sq_tau_ι hτ a₁ n₁, sq_tau_ι hτ a₂ n₂, sq_tau_ι hτ a₃ n₃⟩,
    ⟨sq_x_y c₁₂, sq_x_y c₁₃, sq_x_ιx a₁ b₁ n₁, sq_x_ιy a₂ d₁₂ n₂, sq_x_ιy a₃ d₁₃ n₃⟩,
    ⟨sq_x_y c₂₃, sq_x_ιy a₁ (cross_symm d₁₂) n₁, sq_x_ιx a₂ b₂ n₂, sq_x_ιy a₃ d₂₃ n₃⟩,
    ⟨sq_x_ιy a₁ (cross_symm d₁₃) n₁, sq_x_ιy a₂ (cross_symm d₂₃) n₂, sq_x_ιx a₃ b₃ n₃⟩,
    ⟨sq_ι_ι hτ a₁ a₂ c₁₂ n₁ n₂, sq_ι_ι hτ a₁ a₃ c₁₃ n₁ n₃⟩,
    sq_ι_ι hτ a₂ a₃ c₂₃ n₂ n₃⟩

/-- **Fact 6**, existential form. -/
theorem reflection_septuple_exists : ∃ t, IsRationalDiophantineTuple t ∧ t.card = 7 :=
  ⟨_, reflection_septuple hτ a₁ a₂ a₃ b₁ b₂ b₃ c₁₂ c₁₃ c₂₃ d₁₂ d₁₃ d₂₃ hnd h0⟩

end septuple

theorem sq_of_eq_div {u v w : ℚ} (hw : w ≠ 0) (e : u = v / w) (hu : IsSquare u)
    (hw' : IsSquare w) : IsSquare v := by
  have : v = u * w := by rw [e, div_mul_cancel₀ _ hw]
  rw [this]
  exact hu.mul hw'

/-- The pair conditions of a Diophantine tuple given as a duplicate-free list. -/
theorem pairwise_of_tuple {L : List ℚ} (ht : IsRationalDiophantineTuple L.toFinset)
    (hnd : L.Nodup) : L.Pairwise fun x y => IsSquare (x * y + 1) :=
  hnd.imp_of_mem fun ha hb hne =>
    ht.2 _ (List.mem_toFinset.mpr ha) _ (List.mem_toFinset.mpr hb) hne

/-- **Fact 6, converse.** If `{τ, x₁, x₂, x₃, ι x₁, ι x₂, ι x₃}` (seven distinct entries) is a
rational Diophantine tuple, then all square conditions of `reflection_septuple` hold, so the
reflection construction is an equivalence. -/
theorem reflection_conditions {τ x₁ x₂ x₃ : ℚ}
    (ht : IsRationalDiophantineTuple [τ, x₁, x₂, x₃, ι τ x₁, ι τ x₂, ι τ x₃].toFinset)
    (hnd : [τ, x₁, x₂, x₃, ι τ x₁, ι τ x₂, ι τ x₃].Nodup) :
    IsSquare (1 + τ ^ 2) ∧
      (IsSquare (1 + τ * x₁) ∧ IsSquare (1 + τ * x₂) ∧ IsSquare (1 + τ * x₃)) ∧
      (IsSquare (1 + 2 * τ * x₁ - x₁ ^ 2) ∧ IsSquare (1 + 2 * τ * x₂ - x₂ ^ 2) ∧
        IsSquare (1 + 2 * τ * x₃ - x₃ ^ 2)) ∧
      (IsSquare (1 + x₁ * x₂) ∧ IsSquare (1 + x₁ * x₃) ∧ IsSquare (1 + x₂ * x₃)) ∧
      (IsSquare (1 + τ * (x₁ + x₂) - x₁ * x₂) ∧ IsSquare (1 + τ * (x₁ + x₃) - x₁ * x₃) ∧
        IsSquare (1 + τ * (x₂ + x₃) - x₂ * x₃)) := by
  have n₁ : 1 + τ * x₁ ≠ 0 :=
    one_add_mul_ne_zero_of_ι_ne_zero (ht.1 _ (List.mem_toFinset.mpr (by simp)))
  have n₂ : 1 + τ * x₂ ≠ 0 :=
    one_add_mul_ne_zero_of_ι_ne_zero (ht.1 _ (List.mem_toFinset.mpr (by simp)))
  have n₃ : 1 + τ * x₃ ≠ 0 :=
    one_add_mul_ne_zero_of_ι_ne_zero (ht.1 _ (List.mem_toFinset.mpr (by simp)))
  have hp := pairwise_of_tuple ht hnd
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hp
  obtain ⟨⟨t₁, t₂, t₃, ti₁, -, -⟩, ⟨p₁₂, p₁₃, q₁₁, q₁₂, q₁₃⟩, ⟨p₂₃, -, q₂₂, q₂₃⟩,
    ⟨-, -, q₃₃⟩, -, -⟩ := hp
  have a₁ : IsSquare (1 + τ * x₁) := by rwa [add_comm]
  have a₂ : IsSquare (1 + τ * x₂) := by rwa [add_comm]
  have a₃ : IsSquare (1 + τ * x₃) := by rwa [add_comm]
  refine ⟨sq_of_eq_div n₁ (tau_mul_ι_add_one n₁) ti₁ a₁, ⟨a₁, a₂, a₃⟩,
    ⟨sq_of_eq_div n₁ (mul_ι_self_add_one n₁) q₁₁ a₁, sq_of_eq_div n₂ (mul_ι_self_add_one n₂) q₂₂ a₂,
      sq_of_eq_div n₃ (mul_ι_self_add_one n₃) q₃₃ a₃⟩,
    ⟨by rwa [add_comm], by rwa [add_comm], by rwa [add_comm]⟩,
    ⟨sq_of_eq_div n₂ (mul_ι_add_one n₂) q₁₂ a₂, sq_of_eq_div n₃ (mul_ι_add_one n₃) q₁₃ a₃,
      sq_of_eq_div n₃ (mul_ι_add_one n₃) q₂₃ a₃⟩⟩

end Septuple
