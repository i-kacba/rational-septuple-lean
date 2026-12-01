import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-!
# Fact 12 (and fact 3): Dujella's regular fifth, common fifths

For a quadruple `a₁, a₂, a₃, a₄` with chosen roots `aᵢaⱼ + 1 = tᵢⱼ²` and `P = a₁a₂a₃a₄ ≠ 1`,
Dujella's regular fifth is

  `e = ((Σ aᵢ)(P + 1) + 2 Σ aᵢaⱼaₖ + 2 t₁₂t₁₃t₁₄t₂₃t₂₄t₃₄)/(P - 1)²`

(`regFifth`; flipping the sign of one root gives the other regular fifth), and

  `a₁ e + 1 = ((a₁ t₂₃t₂₄t₃₄ + t₁₂t₁₃t₁₄)/(P - 1))²`

and symmetrically for `a₂, a₃, a₄` (`regFifth_root₁ … ₄`). Hence (`septuple_of_common_regular_fifth`)
a number `x ∉ S`, `x ≠ 0`, that is a regular fifth of two sub-quadruples `Q₁, Q₂` of a
sextuple `S` with `Q₁ ∪ Q₂ = S` extends `S` to a septuple.

Fact 3: the two regular fifths satisfy `e₊e₋ + 1 = G₄/(P - 1)²` with
`G₄ = P² - 6P - 3 + (Σ aᵢ)² - 4 Σ aᵢaⱼ` (`regFifth_mul_regFifth_neg`).
-/

namespace Septuple

open DiophantineTuple

/-- Dujella's regular fifth of `a₁, a₂, a₃, a₄` for the chosen roots `tᵢⱼ` of `aᵢaⱼ + 1`. -/
def regFifth (a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ : ℚ) : ℚ :=
  ((a₁ + a₂ + a₃ + a₄) * (a₁ * a₂ * a₃ * a₄ + 1) +
      2 * (a₁ * a₂ * a₃ + a₁ * a₂ * a₄ + a₁ * a₃ * a₄ + a₂ * a₃ * a₄) +
      2 * (t₁₂ * t₁₃ * t₁₄ * t₂₃ * t₂₄ * t₃₄)) / (a₁ * a₂ * a₃ * a₄ - 1) ^ 2

section root

variable {a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ : ℚ}
  (h₁₂ : a₁ * a₂ + 1 = t₁₂ ^ 2) (h₁₃ : a₁ * a₃ + 1 = t₁₃ ^ 2) (h₁₄ : a₁ * a₄ + 1 = t₁₄ ^ 2)
  (h₂₃ : a₂ * a₃ + 1 = t₂₃ ^ 2) (h₂₄ : a₂ * a₄ + 1 = t₂₄ ^ 2) (h₃₄ : a₃ * a₄ + 1 = t₃₄ ^ 2)
  (hP : a₁ * a₂ * a₃ * a₄ ≠ 1)
include h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hP

/-- Dujella's square root for the first element. -/
theorem regFifth_root₁ :
    a₁ * regFifth a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ + 1 =
      ((a₁ * t₂₃ * t₂₄ * t₃₄ + t₁₂ * t₁₃ * t₁₄) / (a₁ * a₂ * a₃ * a₄ - 1)) ^ 2 := by
  have hD : (a₁ * a₂ * a₃ * a₄ - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hP)
  rw [div_pow, eq_div_iff hD]
  unfold regFifth
  rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hD]
  linear_combination a₁ ^ 2 * t₂₄ ^ 2 * t₃₄ ^ 2 * h₂₃ + a₁ ^ 2 * (a₂ * a₃ + 1) * t₃₄ ^ 2 * h₂₄ +
    a₁ ^ 2 * (a₂ * a₃ + 1) * (a₂ * a₄ + 1) * h₃₄ + t₁₃ ^ 2 * t₁₄ ^ 2 * h₁₂ +
    (a₁ * a₂ + 1) * t₁₄ ^ 2 * h₁₃ + (a₁ * a₂ + 1) * (a₁ * a₃ + 1) * h₁₄

theorem regFifth_root₂ :
    a₂ * regFifth a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ + 1 =
      ((a₂ * t₁₃ * t₁₄ * t₃₄ + t₁₂ * t₂₃ * t₂₄) / (a₁ * a₂ * a₃ * a₄ - 1)) ^ 2 := by
  have e : regFifth a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ =
      regFifth a₂ a₁ a₃ a₄ t₁₂ t₂₃ t₂₄ t₁₃ t₁₄ t₃₄ := by
    unfold regFifth
    ring
  rw [e, show a₁ * a₂ * a₃ * a₄ = a₂ * a₁ * a₃ * a₄ by ring]
  exact regFifth_root₁ (by linear_combination h₁₂) h₂₃ h₂₄ h₁₃ h₁₄ h₃₄
    (by rwa [show a₂ * a₁ * a₃ * a₄ = a₁ * a₂ * a₃ * a₄ by ring])

theorem regFifth_root₃ :
    a₃ * regFifth a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ + 1 =
      ((a₃ * t₁₂ * t₁₄ * t₂₄ + t₁₃ * t₂₃ * t₃₄) / (a₁ * a₂ * a₃ * a₄ - 1)) ^ 2 := by
  have e : regFifth a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ =
      regFifth a₃ a₁ a₂ a₄ t₁₃ t₂₃ t₃₄ t₁₂ t₁₄ t₂₄ := by
    unfold regFifth
    ring
  rw [e, show a₁ * a₂ * a₃ * a₄ = a₃ * a₁ * a₂ * a₄ by ring]
  exact regFifth_root₁ (by linear_combination h₁₃) (by linear_combination h₂₃) h₃₄ h₁₂ h₁₄ h₂₄
    (by rwa [show a₃ * a₁ * a₂ * a₄ = a₁ * a₂ * a₃ * a₄ by ring])

theorem regFifth_root₄ :
    a₄ * regFifth a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ + 1 =
      ((a₄ * t₁₂ * t₁₃ * t₂₃ + t₁₄ * t₂₄ * t₃₄) / (a₁ * a₂ * a₃ * a₄ - 1)) ^ 2 := by
  have e : regFifth a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ =
      regFifth a₄ a₁ a₂ a₃ t₁₄ t₂₄ t₃₄ t₁₂ t₁₃ t₂₃ := by
    unfold regFifth
    ring
  rw [e, show a₁ * a₂ * a₃ * a₄ = a₄ * a₁ * a₂ * a₃ by ring]
  exact regFifth_root₁ (by linear_combination h₁₄) (by linear_combination h₂₄)
    (by linear_combination h₃₄) h₁₂ h₁₃ h₂₃
    (by rwa [show a₄ * a₁ * a₂ * a₃ = a₁ * a₂ * a₃ * a₄ by ring])

/-- **Fact 3.** The two regular fifths `e₊, e₋` (roots `t₁₂` and `-t₁₂`) satisfy
`e₊e₋ + 1 = G₄/(P - 1)²`. -/
theorem regFifth_mul_regFifth_neg :
    regFifth a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ * regFifth a₁ a₂ a₃ a₄ (-t₁₂) t₁₃ t₁₄ t₂₃ t₂₄ t₃₄
        + 1 =
      ((a₁ * a₂ * a₃ * a₄) ^ 2 - 6 * (a₁ * a₂ * a₃ * a₄) - 3 + (a₁ + a₂ + a₃ + a₄) ^ 2 -
          4 * (a₁ * a₂ + a₁ * a₃ + a₁ * a₄ + a₂ * a₃ + a₂ * a₄ + a₃ * a₄)) /
        (a₁ * a₂ * a₃ * a₄ - 1) ^ 2 := by
  have hD : a₁ * a₂ * a₃ * a₄ - 1 ≠ 0 := sub_ne_zero.mpr hP
  unfold regFifth
  field_simp
  linear_combination (4 : ℚ) * (t₁₃ ^ 2 * t₁₄ ^ 2 * t₂₃ ^ 2 * t₂₄ ^ 2 * t₃₄ ^ 2 * h₁₂ +
    (a₁ * a₂ + 1) * t₁₄ ^ 2 * t₂₃ ^ 2 * t₂₄ ^ 2 * t₃₄ ^ 2 * h₁₃ +
    (a₁ * a₂ + 1) * (a₁ * a₃ + 1) * t₂₃ ^ 2 * t₂₄ ^ 2 * t₃₄ ^ 2 * h₁₄ +
    (a₁ * a₂ + 1) * (a₁ * a₃ + 1) * (a₁ * a₄ + 1) * t₂₄ ^ 2 * t₃₄ ^ 2 * h₂₃ +
    (a₁ * a₂ + 1) * (a₁ * a₃ + 1) * (a₁ * a₄ + 1) * (a₂ * a₃ + 1) * t₃₄ ^ 2 * h₂₄ +
    (a₁ * a₂ + 1) * (a₁ * a₃ + 1) * (a₁ * a₄ + 1) * (a₂ * a₃ + 1) * (a₂ * a₄ + 1) * h₃₄)

/-- The regular fifth is compatible with all four members of its quadruple. -/
theorem regFifth_compatible :
    ∀ q ∈ ({a₁, a₂, a₃, a₄} : Finset ℚ),
      IsSquare (regFifth a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ * q + 1) := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · rw [mul_comm, regFifth_root₁ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hP]
    exact IsSquare.sq _
  · rw [mul_comm, regFifth_root₂ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hP]
    exact IsSquare.sq _
  · rw [mul_comm, regFifth_root₃ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hP]
    exact IsSquare.sq _
  · rw [mul_comm, regFifth_root₄ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hP]
    exact IsSquare.sq _

end root

/-- `x` is a regular (Dujella) fifth of `{a₁, a₂, a₃, a₄}`: `P ≠ 1` and `x = regFifth` for some
choice of square roots `tᵢⱼ` of `aᵢaⱼ + 1`. -/
def IsRegularFifth (a₁ a₂ a₃ a₄ x : ℚ) : Prop :=
  a₁ * a₂ * a₃ * a₄ ≠ 1 ∧ ∃ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ : ℚ,
    a₁ * a₂ + 1 = t₁₂ ^ 2 ∧ a₁ * a₃ + 1 = t₁₃ ^ 2 ∧ a₁ * a₄ + 1 = t₁₄ ^ 2 ∧
    a₂ * a₃ + 1 = t₂₃ ^ 2 ∧ a₂ * a₄ + 1 = t₂₄ ^ 2 ∧ a₃ * a₄ + 1 = t₃₄ ^ 2 ∧
    x = regFifth a₁ a₂ a₃ a₄ t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄

theorem IsRegularFifth.compatible {a₁ a₂ a₃ a₄ x : ℚ} (h : IsRegularFifth a₁ a₂ a₃ a₄ x) :
    ∀ q ∈ ({a₁, a₂, a₃, a₄} : Finset ℚ), IsSquare (x * q + 1) := by
  obtain ⟨hP, t₁₂, t₁₃, t₁₄, t₂₃, t₂₄, t₃₄, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄, rfl⟩ := h
  exact regFifth_compatible h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄ hP

/-- Adding a nonzero element compatible with every member keeps a Diophantine tuple. -/
theorem insert_tuple {S : Finset ℚ} (hS : IsRationalDiophantineTuple S) {x : ℚ} (hx0 : x ≠ 0)
    (hx : ∀ q ∈ S, IsSquare (x * q + 1)) : IsRationalDiophantineTuple (insert x S) := by
  refine ⟨fun y hy => ?_, fun y hy z hz hyz => ?_⟩
  · rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hx0
    · exact hS.1 y hy'
  · rcases Finset.mem_insert.mp hy with hyx | hy' <;>
      rcases Finset.mem_insert.mp hz with hzx | hz'
    · exact absurd (hyx.trans hzx.symm) hyz
    · rw [hyx]
      exact hx z hz'
    · rw [hzx, mul_comm]
      exact hx y hy'
    · exact hS.2 y hy' z hz' hyz

/-- **Common fifth.** A nonzero `x ∉ S` compatible with two sub-sets `Q₁, Q₂` covering `S`
extends `S`. -/
theorem extend_of_common_fifth {S Q₁ Q₂ : Finset ℚ} (hS : IsRationalDiophantineTuple S)
    (hQ : Q₁ ∪ Q₂ = S) {x : ℚ} (hx0 : x ≠ 0) (hxS : x ∉ S)
    (h₁ : ∀ q ∈ Q₁, IsSquare (x * q + 1)) (h₂ : ∀ q ∈ Q₂, IsSquare (x * q + 1)) :
    IsRationalDiophantineTuple (insert x S) ∧ (insert x S).card = S.card + 1 := by
  refine ⟨insert_tuple hS hx0 fun q hq => ?_, Finset.card_insert_of_notMem hxS⟩
  rw [← hQ, Finset.mem_union] at hq
  rcases hq with hq | hq
  · exact h₁ q hq
  · exact h₂ q hq

/-- **Dujella.** A nonzero regular fifth `x ∉ Q` of a rational Diophantine quadruple `Q` extends
it to a quintuple. -/
theorem regular_quintuple {a₁ a₂ a₃ a₄ x : ℚ}
    (hQ : IsRationalDiophantineTuple ({a₁, a₂, a₃, a₄} : Finset ℚ))
    (hcard : ({a₁, a₂, a₃, a₄} : Finset ℚ).card = 4) (hx : IsRegularFifth a₁ a₂ a₃ a₄ x)
    (hx0 : x ≠ 0) (hxQ : x ∉ ({a₁, a₂, a₃, a₄} : Finset ℚ)) :
    IsRationalDiophantineTuple (insert x {a₁, a₂, a₃, a₄}) ∧
      (insert x ({a₁, a₂, a₃, a₄} : Finset ℚ)).card = 5 := by
  obtain ⟨h1, h2⟩ :=
    extend_of_common_fifth hQ (Finset.union_self _) hx0 hxQ hx.compatible hx.compatible
  exact ⟨h1, by rw [h2, hcard]⟩

/-- **Fact 12.** If `x ≠ 0`, `x ∉ S` is a regular fifth of two quadruples `Q₁, Q₂` of a
rational Diophantine sextuple `S` with `Q₁ ∪ Q₂ = S`, then `S ∪ {x}` is a septuple. -/
theorem septuple_of_common_regular_fifth {S : Finset ℚ} (hS : IsRationalDiophantineTuple S)
    (hS6 : S.card = 6) {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ x : ℚ}
    (hcover : ({a₁, a₂, a₃, a₄} : Finset ℚ) ∪ {b₁, b₂, b₃, b₄} = S)
    (hx₁ : IsRegularFifth a₁ a₂ a₃ a₄ x) (hx₂ : IsRegularFifth b₁ b₂ b₃ b₄ x)
    (hx0 : x ≠ 0) (hxS : x ∉ S) :
    IsRationalDiophantineTuple (insert x S) ∧ (insert x S).card = 7 := by
  obtain ⟨h1, h2⟩ := extend_of_common_fifth hS hcover hx0 hxS hx₁.compatible hx₂.compatible
  exact ⟨h1, by rw [h2, hS6]⟩

/-- **Fact 12**, existential form. -/
theorem septuple_of_common_regular_fifth_exists {S : Finset ℚ}
    (hS : IsRationalDiophantineTuple S) (hS6 : S.card = 6) {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ x : ℚ}
    (hcover : ({a₁, a₂, a₃, a₄} : Finset ℚ) ∪ {b₁, b₂, b₃, b₄} = S)
    (hx₁ : IsRegularFifth a₁ a₂ a₃ a₄ x) (hx₂ : IsRegularFifth b₁ b₂ b₃ b₄ x)
    (hx0 : x ≠ 0) (hxS : x ∉ S) : ∃ t, IsRationalDiophantineTuple t ∧ t.card = 7 :=
  ⟨_, septuple_of_common_regular_fifth hS hS6 hcover hx₁ hx₂ hx0 hxS⟩

end Septuple
