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

/- Regular fifth bridge and the Chart I extension (regconf "Lean statements"). -/

/-- regconf's regular-quintuple polynomial `R5 = (σ₁ - σ₅)² - 4(1 + σ₂ + σ₄)` (as in `C0Census`). -/
def R5 (a b c d e : ℚ) : ℚ :=
  ((a + b + c + d + e) - a * b * c * d * e) ^ 2 -
    4 * (1 + (a * b + a * c + a * d + a * e + b * c + b * d + b * e + c * d + c * e + d * e) +
      (a * b * c * d + a * b * c * e + a * b * d * e + a * c * d * e + b * c * d * e))

/-- **Regular fifth bridge.** On a rooted board with `P ≠ 1`, `R5(a₁a₂a₃a₄x) = 0` makes `x` a
regular fifth: `(Lx - N)² - 4∏q = L·R5`, so `Lx - N = ±2∏t`, and the sign is absorbed by `t₁₂`. -/
theorem bridge {a₁ a₂ a₃ a₄ x t₁₂ t₁₃ t₁₄ t₂₃ t₂₄ t₃₄ : ℚ}
    (h₁₂ : a₁ * a₂ + 1 = t₁₂ ^ 2) (h₁₃ : a₁ * a₃ + 1 = t₁₃ ^ 2) (h₁₄ : a₁ * a₄ + 1 = t₁₄ ^ 2)
    (h₂₃ : a₂ * a₃ + 1 = t₂₃ ^ 2) (h₂₄ : a₂ * a₄ + 1 = t₂₄ ^ 2) (h₃₄ : a₃ * a₄ + 1 = t₃₄ ^ 2)
    (hP : a₁ * a₂ * a₃ * a₄ ≠ 1) (hR : R5 a₁ a₂ a₃ a₄ x = 0) :
    IsRegularFifth a₁ a₂ a₃ a₄ x := by
  have hL : (a₁ * a₂ * a₃ * a₄ - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hP)
  have key : ((a₁ * a₂ * a₃ * a₄ - 1) ^ 2 * x - ((a₁ + a₂ + a₃ + a₄) * (a₁ * a₂ * a₃ * a₄ + 1) +
      2 * (a₁ * a₂ * a₃ + a₁ * a₂ * a₄ + a₁ * a₃ * a₄ + a₂ * a₃ * a₄))) ^ 2 =
      (2 * (t₁₂ * t₁₃ * t₁₄ * t₂₃ * t₂₄ * t₃₄)) ^ 2 := by
    rw [show (2 * (t₁₂ * t₁₃ * t₁₄ * t₂₃ * t₂₄ * t₃₄)) ^ 2 =
      4 * (t₁₂ ^ 2 * t₁₃ ^ 2 * t₁₄ ^ 2 * t₂₃ ^ 2 * t₂₄ ^ 2 * t₃₄ ^ 2) by ring,
      ← h₁₂, ← h₁₃, ← h₁₄, ← h₂₃, ← h₂₄, ← h₃₄]
    unfold R5 at hR
    linear_combination (a₁ * a₂ * a₃ * a₄ - 1) ^ 2 * hR
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp key with h | h
  · refine ⟨hP, t₁₂, t₁₃, t₁₄, t₂₃, t₂₄, t₃₄, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄, ?_⟩
    unfold regFifth
    rw [eq_div_iff hL]
    linear_combination h
  · refine ⟨hP, -t₁₂, t₁₃, t₁₄, t₂₃, t₂₄, t₃₄, by linear_combination h₁₂, h₁₃, h₁₄, h₂₃, h₂₄,
      h₃₄, ?_⟩
    unfold regFifth
    rw [eq_div_iff hL]
    linear_combination h

private theorem tuple_of_pairwise (L : List ℚ) (hnd : L.Nodup) (h0 : ∀ x ∈ L, x ≠ 0)
    (hsq : L.Pairwise fun x y => IsSquare (x * y + 1)) :
    IsRationalDiophantineTuple L.toFinset ∧ L.toFinset.card = L.length := by
  have : Std.Symm fun x y : ℚ => IsSquare (x * y + 1) := ⟨fun a b h => by rwa [mul_comm]⟩
  refine ⟨⟨fun x hx => h0 x (List.mem_toFinset.mp hx), fun x hx y hy hxy => ?_⟩,
    List.toFinset_card_of_nodup hnd⟩
  exact hsq.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy

/-- A root `r` of `u` as a square fact. -/
theorem isSquare_of_eq_sq {u r : ℚ} (h : u = r ^ 2) : IsSquare u := ⟨r, by rw [h]; ring⟩

/-- **Chart I extension** (regconf). A rooted board `a, b, c, d` with `abcd ≠ 1`, the Piezas
equation for the matching `ad|bc`, two fifths `e ≠ f` (`R5(abcde) = R5(abcdf) = 0`), and `x` with
`R5(abcex) = R5(bdefx) = 0`, `abce ≠ 1`, `bdef ≠ 1` give the septuple `{a, b, c, d, e, f, x}`
(seven distinct nonzero entries). No radicand needs to be nonzero: the bridge roots `ae, …, df`,
the Piezas identity gives `1 + ef = ((a + d - b - c)/(abcd - 1))²`, and the bridges on `abce` and
`bdef` root the six edges at `x`. -/
theorem chartI_extension {a b c d e f x tab tac tad tbc tbd tcd : ℚ}
    (hab : a * b + 1 = tab ^ 2) (hac : a * c + 1 = tac ^ 2) (had : a * d + 1 = tad ^ 2)
    (hbc : b * c + 1 = tbc ^ 2) (hbd : b * d + 1 = tbd ^ 2) (hcd : c * d + 1 = tcd ^ 2)
    (hM : a * b * c * d ≠ 1) (hPz : (a * b * c * d - 1) ^ 2 = 4 * (1 + a * d) * (1 + b * c))
    (he : R5 a b c d e = 0) (hf : R5 a b c d f = 0)
    (hM₁ : a * b * c * e ≠ 1) (hM₂ : b * d * e * f ≠ 1)
    (hx₁ : R5 a b c e x = 0) (hx₂ : R5 b d e f x = 0)
    (hnd : [a, b, c, d, e, f, x].Nodup) (h0 : ∀ y ∈ [a, b, c, d, e, f, x], y ≠ 0) :
    IsRationalDiophantineTuple [a, b, c, d, e, f, x].toFinset ∧
      [a, b, c, d, e, f, x].toFinset.card = 7 := by
  have Be := (bridge hab hac had hbc hbd hcd hM he).compatible
  have Bf := (bridge hab hac had hbc hbd hcd hM hf).compatible
  obtain ⟨rae, hae⟩ := Be a (by simp)
  obtain ⟨rbe, hbe⟩ := Be b (by simp)
  obtain ⟨rce, hce⟩ := Be c (by simp)
  obtain ⟨rde, hde⟩ := Be d (by simp)
  obtain ⟨raf, haf⟩ := Bf a (by simp)
  obtain ⟨rbf, hbf⟩ := Bf b (by simp)
  obtain ⟨rcf, hcf⟩ := Bf c (by simp)
  obtain ⟨rdf, hdf⟩ := Bf d (by simp)
  have hef_ne : e ≠ f := by
    intro h; simp [h] at hnd
  have hM' : a * b * c * d - 1 ≠ 0 := sub_ne_zero.mpr hM
  have hsum : (a * b * c * d - 1) ^ 2 * (e + f) - 2 * ((a + b + c + d) * (a * b * c * d + 1) +
      2 * (a * b * c + a * b * d + a * c * d + b * c * d)) = 0 := by
    have hz : (e - f) * ((a * b * c * d - 1) ^ 2 * (e + f) - 2 * ((a + b + c + d) *
        (a * b * c * d + 1) + 2 * (a * b * c + a * b * d + a * c * d + b * c * d))) = 0 := by
      unfold R5 at he hf
      linear_combination he - hf
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd (sub_eq_zero.mp h) hef_ne
    · exact h
  have hef : e * f + 1 = ((a + d - b - c) / (a * b * c * d - 1)) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hM')]
    unfold R5 at he
    linear_combination e * hsum - he + hPz
  have hae' : a * e + 1 = rae ^ 2 := by linear_combination hae
  have hbe' : b * e + 1 = rbe ^ 2 := by linear_combination hbe
  have hce' : c * e + 1 = rce ^ 2 := by linear_combination hce
  have hde' : d * e + 1 = rde ^ 2 := by linear_combination hde
  have hbf' : b * f + 1 = rbf ^ 2 := by linear_combination hbf
  have hdf' : d * f + 1 = rdf ^ 2 := by linear_combination hdf
  have Bx₁ := (bridge hab hac hae' hbc hbe' hce' hM₁ hx₁).compatible
  have Bx₂ := (bridge hbd hbe' hbf' hde' hdf' hef hM₂ hx₂).compatible
  have sx : ∀ y : ℚ, IsSquare (x * y + 1) → IsSquare (y * x + 1) := fun y h => by
    rwa [mul_comm]
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  refine ⟨⟨isSquare_of_eq_sq hab, isSquare_of_eq_sq hac, isSquare_of_eq_sq had,
      ⟨rae, by linear_combination hae⟩, ⟨raf, by linear_combination haf⟩,
      sx a (Bx₁ a (by simp))⟩,
    ⟨isSquare_of_eq_sq hbc, isSquare_of_eq_sq hbd, ⟨rbe, by linear_combination hbe⟩,
      ⟨rbf, by linear_combination hbf⟩, sx b (Bx₁ b (by simp))⟩,
    ⟨isSquare_of_eq_sq hcd, ⟨rce, by linear_combination hce⟩, ⟨rcf, by linear_combination hcf⟩,
      sx c (Bx₁ c (by simp))⟩,
    ⟨⟨rde, by linear_combination hde⟩, ⟨rdf, by linear_combination hdf⟩,
      sx d (Bx₂ d (by simp))⟩,
    ⟨isSquare_of_eq_sq hef, sx e (Bx₁ e (by simp))⟩,
    sx f (Bx₂ f (by simp))⟩

/-- **Exact Chart I boundary point** (regconf). The sextuple
`(363/680, 136/165, 600/187, 1054/165, -319/2040, 8325/1496)` is a rational Diophantine sextuple
(explicit roots), and it satisfies every hypothesis of `chartI_extension` with `x = 0` (the root
of each bond with `0` is `1`); only `x ≠ 0` fails. -/
theorem chartI_boundary :
    let a : ℚ := 363 / 680
    let b : ℚ := 136 / 165
    let c : ℚ := 600 / 187
    let d : ℚ := 1054 / 165
    let e : ℚ := -319 / 2040
    let f : ℚ := 8325 / 1496
    (a * b + 1 = (6 / 5) ^ 2 ∧ a * c + 1 = (28 / 17) ^ 2 ∧ a * d + 1 = (21 / 10) ^ 2 ∧
      b * c + 1 = (21 / 11) ^ 2 ∧ b * d + 1 = (413 / 165) ^ 2 ∧ c * d + 1 = (51 / 11) ^ 2) ∧
    a * b * c * d ≠ 1 ∧ (a * b * c * d - 1) ^ 2 = 4 * (1 + a * d) * (1 + b * c) ∧
    R5 a b c d e = 0 ∧ R5 a b c d f = 0 ∧ a * b * c * e ≠ 1 ∧ b * d * e * f ≠ 1 ∧
    R5 a b c e 0 = 0 ∧ R5 b d e f 0 = 0 ∧
    IsRationalDiophantineTuple [a, b, c, d, e, f].toFinset ∧
      [a, b, c, d, e, f].toFinset.card = 6 := by
  intro a b c d e f
  refine ⟨by norm_num [a, b, c, d], by norm_num [a, b, c, d], by norm_num [a, b, c, d],
    by norm_num [a, b, c, d, e, R5], by norm_num [a, b, c, d, f, R5], by norm_num [a, b, c, e],
    by norm_num [b, d, e, f], by norm_num [a, b, c, e, R5], by norm_num [b, d, e, f, R5], ?_⟩
  refine tuple_of_pairwise _ (by norm_num [a, b, c, d, e, f]) (by norm_num [a, b, c, d, e, f]) ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  refine ⟨⟨⟨6 / 5, by norm_num [a, b]⟩, ⟨28 / 17, by norm_num [a, c]⟩, ⟨21 / 10, by norm_num [a, d]⟩,
      ⟨651 / 680, by norm_num [a, e]⟩, ⟨271 / 136, by norm_num [a, f]⟩⟩,
    ⟨⟨21 / 11, by norm_num [b, c]⟩, ⟨413 / 165, by norm_num [b, d]⟩, ⟨14 / 15, by norm_num [b, e]⟩,
      ⟨26 / 11, by norm_num [b, f]⟩⟩,
    ⟨⟨51 / 11, by norm_num [c, d]⟩, ⟨12 / 17, by norm_num [c, e]⟩, ⟨812 / 187, by norm_num [c, f]⟩⟩,
    ⟨⟨1 / 30, by norm_num [d, e]⟩, ⟨133 / 22, by norm_num [d, f]⟩⟩, ⟨49 / 136, by norm_num [e, f]⟩⟩

end Septuple
