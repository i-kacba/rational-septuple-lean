import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-!
# Fact 5 (local shape rules): at most two 2-adic units and at most two 3-adic units

A rational `x` is a `p`-adic unit (`IsPUnit p x`) when `p` divides neither its numerator nor its
denominator; for `x ≠ 0` this is `padicValRat p x = 0` (`isPUnit_iff_padicValRat`). If `x, y` are such units for `p = 3` with the same residue mod 3, or for `p = 2`
with the same residue mod 4, then `x y + 1` is not a rational square: clearing denominators,
`(x.num y.num + x.den y.den) x.den y.den` would be an integer square `≡ 2` (mod 3, resp. mod 4).
Units mod 3 (resp. mod 4) have only two residues, so a rational Diophantine tuple contains no
three distinct 3-adic units (`no_three_units_three`) and no three distinct 2-adic units
(`no_three_units_two`).
-/

namespace Septuple

open DiophantineTuple

/-- `x` is a `p`-adic unit: `p` divides neither `x.num` nor `x.den`. -/
def IsPUnit (p : ℕ) (x : ℚ) : Prop := ¬ (p : ℤ) ∣ x.num ∧ ¬ p ∣ x.den

/-- For a prime `p` and `x ≠ 0`, `IsPUnit p x` is exactly `padicValRat p x = 0`. -/
theorem isPUnit_iff_padicValRat {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    IsPUnit p x ↔ padicValRat p x = 0 := by
  have hnum : x.num.natAbs ≠ 0 := by simpa using hx
  have hden : x.den ≠ 0 := x.den_nz
  have hcop : ¬ (p ∣ x.num.natAbs ∧ p ∣ x.den) := by
    rintro ⟨h1, h2⟩
    have h := Nat.dvd_gcd h1 h2
    rw [x.reduced.gcd_eq_one, Nat.dvd_one] at h
    exact hp.out.one_lt.ne' h
  rw [padicValRat_def, padicValInt, IsPUnit, Int.natCast_dvd]
  constructor
  · rintro ⟨h1, h2⟩
    rw [padicValNat.eq_zero_of_not_dvd h1, padicValNat.eq_zero_of_not_dvd h2]
    rfl
  · intro hv
    by_cases h1 : p ∣ x.num.natAbs
    · have h2 : ¬ p ∣ x.den := fun h2 => hcop ⟨h1, h2⟩
      have := one_le_padicValNat_of_dvd hnum h1
      rw [padicValNat.eq_zero_of_not_dvd h2] at hv
      omega
    · by_cases h2 : p ∣ x.den
      · have := one_le_padicValNat_of_dvd hden h2
        rw [padicValNat.eq_zero_of_not_dvd h1] at hv
        omega
      · exact ⟨h1, h2⟩

/-- Clearing denominators: if `x y + 1` is a rational square, then
`(x.num y.num + x.den y.den) x.den y.den` is an integer square. -/
theorem int_sq_of_sq {x y : ℚ} (h : IsSquare (x * y + 1)) :
    ∃ s : ℤ, (x.num * y.num + (x.den : ℤ) * y.den) * x.den * y.den = s * s := by
  have e : (((x.num * y.num + (x.den : ℤ) * y.den) * x.den * y.den : ℤ) : ℚ) =
      (x * y + 1) * ((x.den : ℚ) * (y.den : ℚ)) ^ 2 := by
    push_cast
    rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
    ring
  have : IsSquare ((((x.num * y.num + (x.den : ℤ) * y.den) * x.den * y.den : ℤ)) : ℚ) := by
    rw [e]
    exact h.mul (IsSquare.sq _)
  exact Rat.isSquare_intCast_iff.mp this

theorem zmod3_key : ∀ a b c d s : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a * b = c * d →
    (a * c + b * d) * b * d ≠ s * s := by
  decide

theorem zmod3_pigeon : ∀ a b c d e f : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 →
    f ≠ 0 → a * b = c * d ∨ a * b = e * f ∨ c * d = e * f := by
  decide

theorem zmod4_key : ∀ a b c d s : ZMod 4, (a = 1 ∨ a = 3) → (b = 1 ∨ b = 3) →
    (c = 1 ∨ c = 3) → (d = 1 ∨ d = 3) → a * b = c * d → (a * c + b * d) * b * d ≠ s * s := by
  decide

theorem zmod4_pigeon : ∀ a b c d e f : ZMod 4, (a = 1 ∨ a = 3) → (b = 1 ∨ b = 3) →
    (c = 1 ∨ c = 3) → (d = 1 ∨ d = 3) → (e = 1 ∨ e = 3) → (f = 1 ∨ f = 3) →
    a * b = c * d ∨ a * b = e * f ∨ c * d = e * f := by
  decide

theorem zmod3_ne_zero {n : ℤ} (h : ¬ ((3 : ℕ) : ℤ) ∣ n) : (n : ZMod 3) ≠ 0 := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem zmod4_odd {n : ℤ} (h : ¬ ((2 : ℕ) : ℤ) ∣ n) : (n : ZMod 4) = 1 ∨ (n : ZMod 4) = 3 := by
  simp only [Nat.cast_ofNat] at h
  have h4 : (4 : ZMod 4) = 0 := by decide
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 4 * k + 1 ∨ n = 4 * k + 3 := ⟨n / 4, by omega⟩
  · left
    rw [hk]
    push_cast
    rw [h4]
    ring
  · right
    rw [hk]
    push_cast
    rw [h4]
    ring

theorem den_not_dvd {p : ℕ} {x : ℚ} (h : IsPUnit p x) : ¬ ((p : ℕ) : ℤ) ∣ (x.den : ℤ) :=
  fun hd => h.2 (Int.natCast_dvd_natCast.mp hd)

/-- The integer square of `int_sq_of_sq`, read in `ZMod m`. -/
theorem zmod_sq_of_sq {m : ℕ} {x y : ℚ} (h : IsSquare (x * y + 1)) : ∃ s : ZMod m,
    ((x.num : ZMod m) * (y.num : ZMod m) + ((x.den : ℤ) : ZMod m) * ((y.den : ℤ) : ZMod m)) *
      ((x.den : ℤ) : ZMod m) * ((y.den : ℤ) : ZMod m) = s * s := by
  obtain ⟨s, hs⟩ := int_sq_of_sq h
  refine ⟨(s : ZMod m), ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod m) hs
  simpa only [Int.cast_mul, Int.cast_add] using this

/-- Two 3-adic units with the same residue mod 3 are never compatible. -/
theorem not_sq_of_units_three {x y : ℚ} (ux : IsPUnit 3 x) (uy : IsPUnit 3 y)
    (hr : (x.num : ZMod 3) * ((x.den : ℤ) : ZMod 3) = (y.num : ZMod 3) * ((y.den : ℤ) : ZMod 3)) :
    ¬ IsSquare (x * y + 1) := by
  intro h
  obtain ⟨s, hs⟩ := zmod_sq_of_sq (m := 3) h
  exact zmod3_key _ _ _ _ s (zmod3_ne_zero ux.1) (zmod3_ne_zero (den_not_dvd ux))
    (zmod3_ne_zero uy.1) (zmod3_ne_zero (den_not_dvd uy)) hr hs

/-- Two 2-adic units with the same residue mod 4 are never compatible. -/
theorem not_sq_of_units_two {x y : ℚ} (ux : IsPUnit 2 x) (uy : IsPUnit 2 y)
    (hr : (x.num : ZMod 4) * ((x.den : ℤ) : ZMod 4) = (y.num : ZMod 4) * ((y.den : ℤ) : ZMod 4)) :
    ¬ IsSquare (x * y + 1) := by
  intro h
  obtain ⟨s, hs⟩ := zmod_sq_of_sq (m := 4) h
  exact zmod4_key _ _ _ _ s (zmod4_odd ux.1) (zmod4_odd (den_not_dvd ux))
    (zmod4_odd uy.1) (zmod4_odd (den_not_dvd uy)) hr hs

/-- **Fact 5.** A rational Diophantine tuple contains no three distinct 3-adic units. -/
theorem no_three_units_three {t : Finset ℚ} (ht : IsRationalDiophantineTuple t) {x y z : ℚ}
    (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ux : IsPUnit 3 x) (uy : IsPUnit 3 y) (uz : IsPUnit 3 z) : False := by
  rcases zmod3_pigeon _ _ _ _ _ _ (zmod3_ne_zero ux.1) (zmod3_ne_zero (den_not_dvd ux))
    (zmod3_ne_zero uy.1) (zmod3_ne_zero (den_not_dvd uy))
    (zmod3_ne_zero uz.1) (zmod3_ne_zero (den_not_dvd uz)) with h | h | h
  · exact not_sq_of_units_three ux uy h (ht.2 x hx y hy hxy)
  · exact not_sq_of_units_three ux uz h (ht.2 x hx z hz hxz)
  · exact not_sq_of_units_three uy uz h (ht.2 y hy z hz hyz)

/-- **Fact 5.** A rational Diophantine tuple contains no three distinct 2-adic units. -/
theorem no_three_units_two {t : Finset ℚ} (ht : IsRationalDiophantineTuple t) {x y z : ℚ}
    (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ux : IsPUnit 2 x) (uy : IsPUnit 2 y) (uz : IsPUnit 2 z) : False := by
  rcases zmod4_pigeon _ _ _ _ _ _ (zmod4_odd ux.1) (zmod4_odd (den_not_dvd ux))
    (zmod4_odd uy.1) (zmod4_odd (den_not_dvd uy))
    (zmod4_odd uz.1) (zmod4_odd (den_not_dvd uz)) with h | h | h
  · exact not_sq_of_units_two ux uy h (ht.2 x hx y hy hxy)
  · exact not_sq_of_units_two ux uz h (ht.2 x hx z hz hxz)
  · exact not_sq_of_units_two uy uz h (ht.2 y hy z hz hyz)

end Septuple
