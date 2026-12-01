import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-!
# Fact 2: the degenerate T-form

A degenerate tuple contains a zero pair `{a, -1/a}`; put `a = -1/T`, so the pair is `{-1/T, T}`,
and `D = 1 + T²`. Every further element is written `c T t = (T²t² - 1)/(T(1 + t²))`, and

* `(-1/T) · c(t) + 1 = (1 + T²)/(T²(1 + t²))`,
* `T · c(t) + 1 = t²(1 + T²)/(1 + t²)`,
* `c(t) c(s) + 1 = (1 + T²)(1 + T²t²s²)/(T²(1 + t²)(1 + s²))`.

With `G_T = {x : D(1 + x²) is a square}` (`InG T x`), `c(t)` is compatible with the zero pair
iff `t ∈ G_T`, and `c(t), c(s)` are compatible iff `T t s ∈ G_T`. Free structures:
`c(t) + c(1/t) = a - 1/a` and `{-1/T, T, c(t), c(1/t)}` is a quadruple for every `t ∈ G_T`;
if `T t s ∈ G_T` then `r = 1/(T t s)` gives the quintuple `{-1/T, T, c(t), c(s), c(r)}`.
The main theorem `degenerate_septuple` turns `T, t₁, …, t₅` with `tᵢ ∈ G_T`,
`T tᵢ tⱼ ∈ G_T` and seven distinct nonzero entries into a septuple.
-/

namespace Septuple

open DiophantineTuple

/-- A list of distinct nonzero rationals whose pairwise products plus one are squares (checked
on the pairs in list order) is a rational Diophantine tuple with as many elements as the list. -/
private theorem tuple_of_pairwise (L : List ℚ) (hnd : L.Nodup) (h0 : ∀ x ∈ L, x ≠ 0)
    (hsq : L.Pairwise fun x y => IsSquare (x * y + 1)) :
    IsRationalDiophantineTuple L.toFinset ∧ L.toFinset.card = L.length := by
  have : Std.Symm fun x y : ℚ => IsSquare (x * y + 1) := ⟨fun a b h => by rwa [mul_comm]⟩
  refine ⟨⟨fun x hx => h0 x (List.mem_toFinset.mp hx), fun x hx y hy hxy => ?_⟩,
    List.toFinset_card_of_nodup hnd⟩
  exact hsq.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy

/-- The element with label `t` in the degenerate T-form. -/
def cT (T t : ℚ) : ℚ := (T ^ 2 * t ^ 2 - 1) / (T * (1 + t ^ 2))

/-- `x ∈ G_T`: `(1 + T²)(1 + x²)` is a rational square. -/
def InG (T x : ℚ) : Prop := IsSquare ((1 + T ^ 2) * (1 + x ^ 2))

section identities

variable {T t s : ℚ}

theorem zero_pair (hT : T ≠ 0) : (-1 / T) * T + 1 = 0 := by
  field_simp
  ring

theorem anchor_mul_cT_add_one (hT : T ≠ 0) :
    (-1 / T) * cT T t + 1 = (1 + T ^ 2) / (T ^ 2 * (1 + t ^ 2)) := by
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  unfold cT
  field_simp
  ring

theorem T_mul_cT_add_one (hT : T ≠ 0) :
    T * cT T t + 1 = t ^ 2 * (1 + T ^ 2) / (1 + t ^ 2) := by
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  unfold cT
  field_simp
  ring

theorem cT_mul_cT_add_one (hT : T ≠ 0) :
    cT T t * cT T s + 1 =
      (1 + T ^ 2) * (1 + T ^ 2 * t ^ 2 * s ^ 2) / (T ^ 2 * (1 + t ^ 2) * (1 + s ^ 2)) := by
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  unfold cT
  field_simp
  ring

/-- `c(t) + c(1/t) = a - 1/a` for `a = -1/T`: the regular quadruple. -/
theorem cT_add_cT_inv (hT : T ≠ 0) (ht : t ≠ 0) : cT T t + cT T (1 / t) = (-1 / T) - 1 / (-1 / T) := by
  have ht' : 1 + t ^ 2 ≠ 0 := by positivity
  unfold cT
  field_simp
  ring

theorem inG_neg (h : InG T t) : InG T (-t) := by
  unfold InG at *
  rwa [neg_sq]

theorem inG_inv (ht : t ≠ 0) (h : InG T t) : InG T (1 / t) := by
  unfold InG at *
  have : (1 + T ^ 2) * (1 + (1 / t) ^ 2) = (1 + T ^ 2) * (1 + t ^ 2) / t ^ 2 := by
    field_simp
    ring
  rw [this]
  exact h.div (IsSquare.sq t)

/-- `T` itself is always in `G_T`. -/
theorem inG_self : InG T T := by
  unfold InG
  exact ⟨1 + T ^ 2, by ring⟩

end identities

section squares

variable {T t s : ℚ}

theorem sq_anchor_cT (hT : T ≠ 0) (ht : InG T t) : IsSquare ((-1 / T) * cT T t + 1) := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have : (-1 / T) * cT T t + 1 = (1 + T ^ 2) * (1 + t ^ 2) / (T * (1 + t ^ 2)) ^ 2 := by
    rw [anchor_mul_cT_add_one hT]
    field_simp
  rw [this]
  exact ht.div (IsSquare.sq _)

theorem sq_T_cT (hT : T ≠ 0) (ht : InG T t) : IsSquare (T * cT T t + 1) := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have : T * cT T t + 1 = (1 + T ^ 2) * (1 + t ^ 2) * (t / (1 + t ^ 2)) ^ 2 := by
    rw [T_mul_cT_add_one hT]
    field_simp
  rw [this]
  exact ht.mul (IsSquare.sq _)

theorem sq_cT_cT (hT : T ≠ 0) (ht : InG T t) (hs : InG T s) (hts : InG T (T * t * s)) :
    IsSquare (cT T t * cT T s + 1) := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + s ^ 2 ≠ 0 := by positivity
  have h3 : 1 + T ^ 2 ≠ 0 := by positivity
  have : cT T t * cT T s + 1 =
      (1 + T ^ 2) * (1 + (T * t * s) ^ 2) * ((1 + T ^ 2) * (1 + t ^ 2)) *
        ((1 + T ^ 2) * (1 + s ^ 2)) / (T * (1 + T ^ 2) * (1 + t ^ 2) * (1 + s ^ 2)) ^ 2 := by
    rw [cT_mul_cT_add_one hT]
    field_simp
  rw [this]
  exact ((hts.mul ht).mul hs).div (IsSquare.sq _)

/- Converses: the T-form is complete, and the conditions are equivalences. -/

/-- Compatibility of `c(t)` with the anchor `-1/T` forces `t ∈ G_T`. -/
theorem inG_of_sq_anchor_cT (hT : T ≠ 0) (h : IsSquare ((-1 / T) * cT T t + 1)) : InG T t := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have : (1 + T ^ 2) * (1 + t ^ 2) = ((-1 / T) * cT T t + 1) * (T * (1 + t ^ 2)) ^ 2 := by
    rw [anchor_mul_cT_add_one hT]
    field_simp
  unfold InG
  rw [this]
  exact h.mul (IsSquare.sq _)

/-- For `t, s ∈ G_T`, compatibility of `c(t), c(s)` forces `T t s ∈ G_T`. -/
theorem inG_of_sq_cT_cT (hT : T ≠ 0) (ht : InG T t) (hs : InG T s)
    (h : IsSquare (cT T t * cT T s + 1)) : InG T (T * t * s) := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + s ^ 2 ≠ 0 := by positivity
  have h3 : 1 + T ^ 2 ≠ 0 := by positivity
  have : (1 + T ^ 2) * (1 + (T * t * s) ^ 2) =
      (cT T t * cT T s + 1) * ((1 + T ^ 2) * (1 + t ^ 2)) * ((1 + T ^ 2) * (1 + s ^ 2)) *
        (T / (1 + T ^ 2)) ^ 2 := by
    rw [cT_mul_cT_add_one hT]
    field_simp
  unfold InG
  rw [this]
  exact ((h.mul ht).mul hs).mul (IsSquare.sq _)

/-- **Completeness of the T-form.** Every `y ≠ T` compatible with both members of the zero pair
`{-1/T, T}` is `c(t)` for some label `t ∈ G_T`. -/
theorem exists_label {y : ℚ} (hT : T ≠ 0) (hyT : y ≠ T) (h1 : IsSquare (T * y + 1))
    (h2 : IsSquare ((-1 / T) * y + 1)) : ∃ t, InG T t ∧ cT T t = y := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hyT
    field_simp at hv
    linarith
  have hD : 1 + T ^ 2 ≠ 0 := by positivity
  have hTv : T ^ 2 * v ^ 2 + u ^ 2 = 1 + T ^ 2 := by
    have : T ^ 2 * (v * v) = T ^ 2 - T * y := by
      rw [← hv]
      field_simp
      ring
    linear_combination this - hu
  refine ⟨u / (T * v), ?_, ?_⟩
  · unfold InG
    refine ⟨(1 + T ^ 2) / (T * v), ?_⟩
    field_simp
    nlinarith [hTv]
  · unfold cT
    have hden : T ^ 2 * v ^ 2 + u ^ 2 ≠ 0 := by rw [hTv]; exact hD
    have hy : y * (1 + T ^ 2) = T * (u ^ 2 - v ^ 2) := by
      have : T * (v * v) = T - y := by
        rw [← hv]
        field_simp
        ring
      linear_combination T * hu + this
    field_simp
    linear_combination (-y) * hTv - hy

end squares

/-- **Fact 2, regular quadruple.** For `t ∈ G_T`, `t ≠ 0`, the four numbers
`-1/T, T, c(t), c(1/t)` have all six products plus one square. -/
theorem regular_quadruple {T t : ℚ} (hT : T ≠ 0) (ht0 : t ≠ 0) (ht : InG T t) :
    [-1 / T, T, cT T t, cT T (1 / t)].Pairwise fun x y => IsSquare (x * y + 1) := by
  have hti : InG T (1 / t) := inG_inv ht0 ht
  have htt : InG T (T * t * (1 / t)) := by
    rw [show T * t * (1 / t) = T by field_simp]
    exact inG_self
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨by rw [zero_pair hT]; exact ⟨0, by ring⟩, sq_anchor_cT hT ht, sq_anchor_cT hT hti⟩,
    ⟨sq_T_cT hT ht, sq_T_cT hT hti⟩, sq_cT_cT hT ht hti htt⟩

/-- **Fact 2, free third label.** If `t, s ∈ G_T` and `T t s ∈ G_T`, then `r = 1/(T t s)` is
compatible with both: `r ∈ G_T`, `T t r ∈ G_T`, `T s r ∈ G_T`. -/
theorem free_third {T t s : ℚ} (hT : T ≠ 0) (ht0 : t ≠ 0) (hs0 : s ≠ 0)
    (ht : InG T t) (hs : InG T s) (hts : InG T (T * t * s)) :
    InG T (1 / (T * t * s)) ∧ InG T (T * t * (1 / (T * t * s))) ∧
      InG T (T * s * (1 / (T * t * s))) := by
  refine ⟨inG_inv (mul_ne_zero (mul_ne_zero hT ht0) hs0) hts, ?_, ?_⟩
  · rw [show T * t * (1 / (T * t * s)) = 1 / s by field_simp]
    exact inG_inv hs0 hs
  · rw [show T * s * (1 / (T * t * s)) = 1 / t by field_simp]
    exact inG_inv ht0 ht

/-- **Fact 2, regular quintuple.** If `t, s, T t s ∈ G_T`, then
`{-1/T, T, c(t), c(s), c(1/(T t s))}` is a rational Diophantine quintuple whenever its five
entries are distinct and nonzero. -/
theorem regular_quintuple_cT {T t s : ℚ} (ht0 : t ≠ 0) (hs0 : s ≠ 0)
    (ht : InG T t) (hs : InG T s) (hts : InG T (T * t * s))
    (hnd : [-1 / T, T, cT T t, cT T s, cT T (1 / (T * t * s))].Nodup)
    (h0 : ∀ x ∈ [-1 / T, T, cT T t, cT T s, cT T (1 / (T * t * s))], x ≠ 0) :
    IsRationalDiophantineTuple [-1 / T, T, cT T t, cT T s, cT T (1 / (T * t * s))].toFinset ∧
      [-1 / T, T, cT T t, cT T s, cT T (1 / (T * t * s))].toFinset.card = 5 := by
  have hT : T ≠ 0 := h0 T (by simp)
  obtain ⟨hr, htr, hsr⟩ := free_third hT ht0 hs0 ht hs hts
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨by rw [zero_pair hT]; exact ⟨0, by ring⟩, sq_anchor_cT hT ht, sq_anchor_cT hT hs,
      sq_anchor_cT hT hr⟩,
    ⟨sq_T_cT hT ht, sq_T_cT hT hs, sq_T_cT hT hr⟩,
    ⟨sq_cT_cT hT ht hs hts, sq_cT_cT hT ht hr htr⟩, sq_cT_cT hT hs hr hsr⟩

section septuple

variable {T t₁ t₂ t₃ t₄ t₅ : ℚ}
  (g₁ : InG T t₁) (g₂ : InG T t₂) (g₃ : InG T t₃) (g₄ : InG T t₄) (g₅ : InG T t₅)
  (g₁₂ : InG T (T * t₁ * t₂)) (g₁₃ : InG T (T * t₁ * t₃)) (g₁₄ : InG T (T * t₁ * t₄))
  (g₁₅ : InG T (T * t₁ * t₅)) (g₂₃ : InG T (T * t₂ * t₃)) (g₂₄ : InG T (T * t₂ * t₄))
  (g₂₅ : InG T (T * t₂ * t₅)) (g₃₄ : InG T (T * t₃ * t₄)) (g₃₅ : InG T (T * t₃ * t₅))
  (g₄₅ : InG T (T * t₄ * t₅))
  (hnd : [-1 / T, T, cT T t₁, cT T t₂, cT T t₃, cT T t₄, cT T t₅].Nodup)
  (h0 : ∀ x ∈ [-1 / T, T, cT T t₁, cT T t₂, cT T t₃, cT T t₄, cT T t₅], x ≠ 0)
include g₁ g₂ g₃ g₄ g₅ g₁₂ g₁₃ g₁₄ g₁₅ g₂₃ g₂₄ g₂₅ g₃₄ g₃₅ g₄₅ hnd h0

/-- **Fact 2.** Labels `t₁, …, t₅ ∈ G_T` with every `T tᵢ tⱼ ∈ G_T` give the degenerate septuple
`{-1/T, T, c(t₁), …, c(t₅)}` as soon as its seven entries are distinct and nonzero. -/
theorem degenerate_septuple :
    IsRationalDiophantineTuple
        [-1 / T, T, cT T t₁, cT T t₂, cT T t₃, cT T t₄, cT T t₅].toFinset ∧
      [-1 / T, T, cT T t₁, cT T t₂, cT T t₃, cT T t₄, cT T t₅].toFinset.card = 7 := by
  have hT : T ≠ 0 := h0 T (by simp)
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  exact ⟨⟨by rw [zero_pair hT]; exact ⟨0, by ring⟩, sq_anchor_cT hT g₁, sq_anchor_cT hT g₂,
      sq_anchor_cT hT g₃, sq_anchor_cT hT g₄, sq_anchor_cT hT g₅⟩,
    ⟨sq_T_cT hT g₁, sq_T_cT hT g₂, sq_T_cT hT g₃, sq_T_cT hT g₄, sq_T_cT hT g₅⟩,
    ⟨sq_cT_cT hT g₁ g₂ g₁₂, sq_cT_cT hT g₁ g₃ g₁₃, sq_cT_cT hT g₁ g₄ g₁₄, sq_cT_cT hT g₁ g₅ g₁₅⟩,
    ⟨sq_cT_cT hT g₂ g₃ g₂₃, sq_cT_cT hT g₂ g₄ g₂₄, sq_cT_cT hT g₂ g₅ g₂₅⟩,
    ⟨sq_cT_cT hT g₃ g₄ g₃₄, sq_cT_cT hT g₃ g₅ g₃₅⟩, sq_cT_cT hT g₄ g₅ g₄₅⟩

/-- **Fact 2**, existential form. -/
theorem degenerate_septuple_exists : ∃ t, IsRationalDiophantineTuple t ∧ t.card = 7 :=
  ⟨_, degenerate_septuple g₁ g₂ g₃ g₄ g₅ g₁₂ g₁₃ g₁₄ g₁₅ g₂₃ g₂₄ g₂₅ g₃₄ g₃₅ g₄₅ hnd h0⟩

end septuple

/-- **Fact 2, converse (tuple level).** In any rational Diophantine tuple containing the zero
pair `{-1/T, T}`, every other entry is `c(s)` for a label `s ∈ G_T`, and any two such entries
with labels `s, s'` have `T s s' ∈ G_T`. With `degenerate_septuple` this makes the T-form an
exact description of degenerate septuples. -/
theorem degenerate_labels {t : Finset ℚ} (ht : IsRationalDiophantineTuple t) {T : ℚ}
    (hT : T ∈ t) (hT' : -1 / T ∈ t) :
    (∀ y ∈ t, y ≠ T → y ≠ -1 / T → ∃ s, InG T s ∧ cT T s = y) ∧
      ∀ s s', cT T s ∈ t → cT T s' ∈ t → cT T s ≠ cT T s' → InG T s → InG T s' →
        InG T (T * s * s') := by
  have hT0 : T ≠ 0 := by
    intro h0
    apply ht.1 _ hT'
    rw [h0, div_zero]
  refine ⟨fun y hy hyT hya => exists_label hT0 hyT (ht.2 T hT y hy (Ne.symm hyT))
    (ht.2 _ hT' y hy (Ne.symm hya)), fun s s' hs hs' hne gs gs' => ?_⟩
  exact inG_of_sq_cT_cT hT0 gs gs' (ht.2 _ hs _ hs' hne)

end Septuple
