import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-!
# Fact 9: the zero orbit of the reflection, and the "seven square means"

Angle coordinates (refl agent). Take `(s, k)` on the unit circle (`s² + k² = 1`, `k ≠ 0`),
`τ = s/k`, and `ι τ x = (τ - x)/(1 + τ x)` (fact 6). The zero pair `{(s+1)/k, (s-1)/k}` is a
`ι`-orbit, and a point `x = (s + c)/k` has `ι x = -c k/(1 + s c)`. In these coordinates

* `τ x + 1 = (1 + s c)/k²`, `(s±1)/k · x + 1 = (1 ± s)(1 ± c)/k²`,
* `τ ι x + 1 = 1/(1 + s c)`, `(s±1)/k · ι x + 1 = (1 ∓ c)/(1 + s c)`,
  `x ι x + 1 = (1 - c)(1 + c)/(1 + s c)`,
* `x₁ x₂ + 1 = (1 + s(c₁ + c₂) + c₁c₂)/k²`, `x₁ ι x₂ + 1 = (1 - c₁c₂)/(1 + s c₂)`,
  `ι x₁ ι x₂ + 1 = (1 + s(c₁ + c₂) + c₁c₂)/((1 + s c₁)(1 + s c₂))`.

Results:
* `zero_orbit_quintuple`: `1 ± s, 1 ± c, 1 + s c` squares give the quintuple
  `{τ, (s+1)/k, (s-1)/k, x, ι x}` (the "P ∈ P₀ + 2E gives a free quintuple" statement of fact 9,
  without the elliptic-curve language);
* `zero_orbit_septuple`: two such points `c₁, c₂` give a septuple iff additionally
  `1 + s(c₁ + c₂) + c₁c₂` and `1 - c₁c₂` are squares (the two residual squares);
* `seven_square_means_septuple`: with `s = C z`, `k = 2z/(1 + z²)`, `cᵢ = C(uᵢ)`,
  `C w = (w² - 1)/(w² + 1)`, the septuple `{τ, z, -1/z, x(u), x(v), ι x(u), ι x(v)}` exists as
  soon as `z, u, v, zu, zv, u/v, zuv ∈ G = {q : 2(1 + q²) is a square}` (seven entries distinct
  and nonzero);
* the four `z`-parametrised square-class identities of `refl/general_check.py`.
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

/-- The reflection `x ↦ (τ - x)/(1 + τ x)` attached to the slope `τ` (as in fact 6). -/
def ι (τ x : ℚ) : ℚ := (τ - x) / (1 + τ * x)

theorem one_add_mul_ne_zero_of_ι_ne_zero {τ x : ℚ} (h : ι τ x ≠ 0) : 1 + τ * x ≠ 0 := by
  intro h0
  exact h (by simp [ι, h0])

theorem sq_of_eq {r e : ℚ} (h : r = e) (he : IsSquare e) : IsSquare r := h ▸ he

/- Angle coordinates on the unit circle. -/

section circle

variable {s k c c₁ c₂ : ℚ}

theorem one_add_tau_x (hk : s ^ 2 + k ^ 2 = 1) (hk0 : k ≠ 0) :
    1 + s / k * ((s + c) / k) = (1 + s * c) / k ^ 2 := by
  field_simp
  linear_combination hk

/-- The point `x = (s + c)/k` reflects to `-c k/(1 + s c)`. -/
theorem ι_angle (hk : s ^ 2 + k ^ 2 = 1) (hk0 : k ≠ 0) (h : 1 + s * c ≠ 0) :
    ι (s / k) ((s + c) / k) = -(c * k) / (1 + s * c) := by
  unfold ι
  rw [one_add_tau_x hk hk0]
  field_simp
  ring

/-- The zero pair `{(s+1)/k, (s-1)/k}` is a `ι`-orbit. -/
theorem ι_zero_pair (hk : s ^ 2 + k ^ 2 = 1) (hk0 : k ≠ 0) (hs : 1 + s ≠ 0) :
    ι (s / k) ((s + 1) / k) = (s - 1) / k := by
  rw [ι_angle hk hk0 (by simpa using hs)]
  field_simp
  linear_combination (-1 : ℚ) * hk

theorem tau_mul_p (hk : s ^ 2 + k ^ 2 = 1) (hk0 : k ≠ 0) :
    s / k * ((s + 1) / k) + 1 = (1 + s) / k ^ 2 := by
  field_simp
  linear_combination hk

theorem tau_mul_q (hk : s ^ 2 + k ^ 2 = 1) (hk0 : k ≠ 0) :
    s / k * ((s - 1) / k) + 1 = (1 - s) / k ^ 2 := by
  field_simp
  linear_combination hk

theorem p_mul_q (hk : s ^ 2 + k ^ 2 = 1) (hk0 : k ≠ 0) : (s + 1) / k * ((s - 1) / k) + 1 = 0 := by
  field_simp
  linear_combination hk

theorem tau_mul_x (hk : s ^ 2 + k ^ 2 = 1) (hk0 : k ≠ 0) :
    s / k * ((s + c) / k) + 1 = (1 + s * c) / k ^ 2 := by
  field_simp
  linear_combination hk

theorem p_mul_x (hk : s ^ 2 + k ^ 2 = 1) (hk0 : k ≠ 0) :
    (s + 1) / k * ((s + c) / k) + 1 = (1 + s) * (1 + c) / k ^ 2 := by
  field_simp
  linear_combination hk

theorem q_mul_x (hk : s ^ 2 + k ^ 2 = 1) (hk0 : k ≠ 0) :
    (s - 1) / k * ((s + c) / k) + 1 = (1 - s) * (1 - c) / k ^ 2 := by
  field_simp
  linear_combination hk

theorem x_mul_x (hk : s ^ 2 + k ^ 2 = 1) (hk0 : k ≠ 0) :
    (s + c₁) / k * ((s + c₂) / k) + 1 = (1 + s * (c₁ + c₂) + c₁ * c₂) / k ^ 2 := by
  field_simp
  linear_combination hk

theorem tau_mul_ιx (hk0 : k ≠ 0) (h : 1 + s * c ≠ 0) :
    s / k * (-(c * k) / (1 + s * c)) + 1 = 1 / (1 + s * c) := by
  field_simp
  ring

theorem p_mul_ιx (hk0 : k ≠ 0) (h : 1 + s * c ≠ 0) :
    (s + 1) / k * (-(c * k) / (1 + s * c)) + 1 = (1 - c) / (1 + s * c) := by
  field_simp
  ring

theorem q_mul_ιx (hk0 : k ≠ 0) (h : 1 + s * c ≠ 0) :
    (s - 1) / k * (-(c * k) / (1 + s * c)) + 1 = (1 + c) / (1 + s * c) := by
  field_simp
  ring

theorem x_mul_ιx (hk0 : k ≠ 0) (h : 1 + s * c₂ ≠ 0) :
    (s + c₁) / k * (-(c₂ * k) / (1 + s * c₂)) + 1 = (1 - c₁ * c₂) / (1 + s * c₂) := by
  field_simp
  ring

theorem ιx_mul_ιx (hk : s ^ 2 + k ^ 2 = 1) (h₁ : 1 + s * c₁ ≠ 0) (h₂ : 1 + s * c₂ ≠ 0) :
    -(c₁ * k) / (1 + s * c₁) * (-(c₂ * k) / (1 + s * c₂)) + 1 =
      (1 + s * (c₁ + c₂) + c₁ * c₂) / ((1 + s * c₁) * (1 + s * c₂)) := by
  have h₁' : 1 + c₁ * s ≠ 0 := by rwa [mul_comm]
  have h₂' : 1 + c₂ * s ≠ 0 := by rwa [mul_comm]
  field_simp
  linear_combination (c₁ * c₂) * hk

/-- `1 + s c ≠ 0` follows from `ι x ≠ 0` for `x = (s + c)/k`. -/
theorem one_add_sc_ne_zero (hk : s ^ 2 + k ^ 2 = 1) (hk0 : k ≠ 0)
    (h : ι (s / k) ((s + c) / k) ≠ 0) : 1 + s * c ≠ 0 := by
  have := one_add_mul_ne_zero_of_ι_ne_zero h
  rw [one_add_tau_x hk hk0] at this
  intro h'
  rw [h', zero_div] at this
  exact this rfl

end circle

/- The quintuple and the septuple in angle coordinates. -/

/-- **Fact 9, free quintuple.** On the unit circle (`s² + k² = 1`), if `1 + s`, `1 - s`,
`1 + c`, `1 - c` and `1 + s c` are squares, then `{τ, (s+1)/k, (s-1)/k, x, ι x}` with
`τ = s/k`, `x = (s + c)/k` is a rational Diophantine quintuple whenever its five entries are
distinct and nonzero. -/
theorem zero_orbit_quintuple {s k c : ℚ} (hk : s ^ 2 + k ^ 2 = 1)
    (Sp : IsSquare (1 + s)) (Sm : IsSquare (1 - s)) (P : IsSquare (1 + c)) (M : IsSquare (1 - c))
    (E : IsSquare (1 + s * c))
    (hnd : [s / k, (s + 1) / k, (s - 1) / k, (s + c) / k, ι (s / k) ((s + c) / k)].Nodup)
    (h0 : ∀ x ∈ [s / k, (s + 1) / k, (s - 1) / k, (s + c) / k, ι (s / k) ((s + c) / k)], x ≠ 0) :
    IsRationalDiophantineTuple
        [s / k, (s + 1) / k, (s - 1) / k, (s + c) / k, ι (s / k) ((s + c) / k)].toFinset ∧
      [s / k, (s + 1) / k, (s - 1) / k, (s + c) / k, ι (s / k) ((s + c) / k)].toFinset.card = 5 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact h0 ((s + 1) / 0) (by simp) (by simp)
  have e : 1 + s * c ≠ 0 := one_add_sc_ne_zero hk hk0 (h0 _ (by simp))
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  rw [ι_angle hk hk0 e]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact sq_of_eq (tau_mul_p hk hk0) (Sp.div (IsSquare.sq k))
  · exact sq_of_eq (tau_mul_q hk hk0) (Sm.div (IsSquare.sq k))
  · exact sq_of_eq (tau_mul_x hk hk0) (E.div (IsSquare.sq k))
  · exact sq_of_eq (tau_mul_ιx hk0 e) (IsSquare.one.div E)
  · exact sq_of_eq (p_mul_q hk hk0) ⟨0, by ring⟩
  · exact sq_of_eq (p_mul_x hk hk0) ((Sp.mul P).div (IsSquare.sq k))
  · exact sq_of_eq (p_mul_ιx hk0 e) (M.div E)
  · exact sq_of_eq (q_mul_x hk hk0) ((Sm.mul M).div (IsSquare.sq k))
  · exact sq_of_eq (q_mul_ιx hk0 e) (P.div E)
  · exact sq_of_eq (x_mul_ιx hk0 e) (sq_of_eq (by ring) ((M.mul P).div E))

section septuple

variable {s k c₁ c₂ : ℚ} (hk : s ^ 2 + k ^ 2 = 1)
  (Sp : IsSquare (1 + s)) (Sm : IsSquare (1 - s))
  (P₁ : IsSquare (1 + c₁)) (M₁ : IsSquare (1 - c₁)) (P₂ : IsSquare (1 + c₂))
  (M₂ : IsSquare (1 - c₂)) (E₁ : IsSquare (1 + s * c₁)) (E₂ : IsSquare (1 + s * c₂))
  (F : IsSquare (1 + s * (c₁ + c₂) + c₁ * c₂)) (H : IsSquare (1 - c₁ * c₂))
  (hnd : [s / k, (s + 1) / k, (s - 1) / k, (s + c₁) / k, (s + c₂) / k,
    ι (s / k) ((s + c₁) / k), ι (s / k) ((s + c₂) / k)].Nodup)
  (h0 : ∀ x ∈ [s / k, (s + 1) / k, (s - 1) / k, (s + c₁) / k, (s + c₂) / k,
    ι (s / k) ((s + c₁) / k), ι (s / k) ((s + c₂) / k)], x ≠ 0)
include hk Sp Sm P₁ M₁ P₂ M₂ E₁ E₂ F H hnd h0

/-- **Fact 9, septuple in angle coordinates.** Two free quintuples over the same zero orbit
(`1 ± s, 1 ± cᵢ, 1 + s cᵢ` squares) close to a septuple
`{τ, (s+1)/k, (s-1)/k, x₁, x₂, ι x₁, ι x₂}` as soon as the two residual numbers
`1 + s(c₁ + c₂) + c₁c₂` and `1 - c₁c₂` are squares (seven entries distinct and nonzero). -/
theorem zero_orbit_septuple :
    IsRationalDiophantineTuple [s / k, (s + 1) / k, (s - 1) / k, (s + c₁) / k, (s + c₂) / k,
        ι (s / k) ((s + c₁) / k), ι (s / k) ((s + c₂) / k)].toFinset ∧
      [s / k, (s + 1) / k, (s - 1) / k, (s + c₁) / k, (s + c₂) / k,
        ι (s / k) ((s + c₁) / k), ι (s / k) ((s + c₂) / k)].toFinset.card = 7 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact h0 ((s + 1) / 0) (by simp) (by simp)
  have e₁ : 1 + s * c₁ ≠ 0 := one_add_sc_ne_zero hk hk0 (h0 _ (by simp))
  have e₂ : 1 + s * c₂ ≠ 0 := one_add_sc_ne_zero hk hk0 (h0 _ (by simp))
  refine tuple_of_pairwise _ hnd h0 ?_
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  rw [ι_angle hk hk0 e₁, ι_angle hk hk0 e₂]
  have H' : IsSquare (1 - c₂ * c₁) := by rwa [mul_comm]
  have xx : ∀ {c : ℚ}, IsSquare (1 - c) → IsSquare (1 + c) → IsSquare (1 + s * c) →
      1 + s * c ≠ 0 → IsSquare ((s + c) / k * (-(c * k) / (1 + s * c)) + 1) :=
    fun hm hp hE he => sq_of_eq (x_mul_ιx hk0 he) (sq_of_eq (by ring) ((hm.mul hp).div hE))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  -- τ with (s+1)/k, (s-1)/k, x₁, x₂, ι x₁, ι x₂
  · exact sq_of_eq (tau_mul_p hk hk0) (Sp.div (IsSquare.sq k))
  · exact sq_of_eq (tau_mul_q hk hk0) (Sm.div (IsSquare.sq k))
  · exact sq_of_eq (tau_mul_x hk hk0) (E₁.div (IsSquare.sq k))
  · exact sq_of_eq (tau_mul_x hk hk0) (E₂.div (IsSquare.sq k))
  · exact sq_of_eq (tau_mul_ιx hk0 e₁) (IsSquare.one.div E₁)
  · exact sq_of_eq (tau_mul_ιx hk0 e₂) (IsSquare.one.div E₂)
  -- (s+1)/k with (s-1)/k, x₁, x₂, ι x₁, ι x₂
  · exact sq_of_eq (p_mul_q hk hk0) ⟨0, by ring⟩
  · exact sq_of_eq (p_mul_x hk hk0) ((Sp.mul P₁).div (IsSquare.sq k))
  · exact sq_of_eq (p_mul_x hk hk0) ((Sp.mul P₂).div (IsSquare.sq k))
  · exact sq_of_eq (p_mul_ιx hk0 e₁) (M₁.div E₁)
  · exact sq_of_eq (p_mul_ιx hk0 e₂) (M₂.div E₂)
  -- (s-1)/k with x₁, x₂, ι x₁, ι x₂
  · exact sq_of_eq (q_mul_x hk hk0) ((Sm.mul M₁).div (IsSquare.sq k))
  · exact sq_of_eq (q_mul_x hk hk0) ((Sm.mul M₂).div (IsSquare.sq k))
  · exact sq_of_eq (q_mul_ιx hk0 e₁) (P₁.div E₁)
  · exact sq_of_eq (q_mul_ιx hk0 e₂) (P₂.div E₂)
  -- x₁ with x₂, ι x₁, ι x₂
  · exact sq_of_eq (x_mul_x hk hk0) (F.div (IsSquare.sq k))
  · exact xx M₁ P₁ E₁ e₁
  · exact sq_of_eq (x_mul_ιx hk0 e₂) (H.div E₂)
  -- x₂ with ι x₁, ι x₂
  · exact sq_of_eq (x_mul_ιx hk0 e₁) (H'.div E₁)
  · exact xx M₂ P₂ E₂ e₂
  -- ι x₁ with ι x₂
  · exact sq_of_eq (ιx_mul_ιx hk e₁ e₂) (F.div (E₁.mul E₂))

/-- **Fact 9, septuple in angle coordinates**, existential form. -/
theorem zero_orbit_septuple_exists : ∃ t, IsRationalDiophantineTuple t ∧ t.card = 7 :=
  ⟨_, zero_orbit_septuple hk Sp Sm P₁ M₁ P₂ M₂ E₁ E₂ F H hnd h0⟩

end septuple

/- The z-parametrisation (refl/general_check.py) and the seven square means. -/

/-- `C w = (w² - 1)/(w² + 1)`. -/
def C (w : ℚ) : ℚ := (w ^ 2 - 1) / (w ^ 2 + 1)

/-- `κ z = 2z/(z² + 1)`, so that `(C z, κ z)` lies on the unit circle. -/
def κ (z : ℚ) : ℚ := 2 * z / (z ^ 2 + 1)

/-- The point with angle label `w` over the zero orbit `{z, -1/z}`: `x(w) = (C z + C w)/κ z`. -/
def xz (z w : ℚ) : ℚ := (C z + C w) / κ z

/-- `q ∈ G`: `2(1 + q²)` is a rational square (equivalently `(1 + q²)/2` is). -/
def InG2 (q : ℚ) : Prop := IsSquare (2 * (1 + q ^ 2))

section zparam

variable {z u v : ℚ}

theorem circle_C_κ : C z ^ 2 + κ z ^ 2 = 1 := by
  have : z ^ 2 + 1 ≠ 0 := by positivity
  unfold C κ
  field_simp
  ring

theorem C_div_κ (hz : z ≠ 0) : C z / κ z = (z ^ 2 - 1) / (2 * z) := by
  have : z ^ 2 + 1 ≠ 0 := by positivity
  unfold C κ
  field_simp

theorem C_add_one_div_κ (hz : z ≠ 0) : (C z + 1) / κ z = z := by
  have : z ^ 2 + 1 ≠ 0 := by positivity
  unfold C κ
  field_simp
  ring

theorem C_sub_one_div_κ (hz : z ≠ 0) : (C z - 1) / κ z = -1 / z := by
  have : z ^ 2 + 1 ≠ 0 := by positivity
  unfold C κ
  field_simp
  ring

theorem xz_zero (hz : z ≠ 0) : xz z 0 = -1 / z := by
  have : C 0 = -1 := by norm_num [C]
  rw [← C_sub_one_div_κ hz]
  unfold xz
  rw [this, ← sub_eq_add_neg]

theorem sq_one_add_C (h : InG2 z) : IsSquare (1 + C z) := by
  have : z ^ 2 + 1 ≠ 0 := by positivity
  refine sq_of_eq ?_ (h.mul (IsSquare.sq (z / (z ^ 2 + 1))))
  unfold C
  field_simp
  ring

theorem sq_one_sub_C (h : InG2 z) : IsSquare (1 - C z) := by
  have : z ^ 2 + 1 ≠ 0 := by positivity
  refine sq_of_eq ?_ (h.div (IsSquare.sq (z ^ 2 + 1)))
  unfold C
  field_simp
  ring

theorem sq_one_add_C_mul_C (hz : InG2 z) (hu : InG2 u) (hzu : InG2 (z * u)) :
    IsSquare (1 + C z * C u) := by
  have h1 : z ^ 2 + 1 ≠ 0 := by positivity
  have h2 : u ^ 2 + 1 ≠ 0 := by positivity
  refine sq_of_eq ?_ (((hzu.mul hz).mul hu).div (IsSquare.sq (2 * (z ^ 2 + 1) * (u ^ 2 + 1))))
  unfold C
  field_simp
  ring

theorem sq_one_add_C_mul_C_add_C (hz : InG2 z) (hu : InG2 u) (hv : InG2 v)
    (hzuv : InG2 (z * u * v)) : IsSquare (1 + C z * (C u + C v) + C u * C v) := by
  have h1 : z ^ 2 + 1 ≠ 0 := by positivity
  have h2 : u ^ 2 + 1 ≠ 0 := by positivity
  have h3 : v ^ 2 + 1 ≠ 0 := by positivity
  refine sq_of_eq ?_ ((((hzuv.mul hz).mul hu).mul hv).div
    (IsSquare.sq (2 * (z ^ 2 + 1) * (u ^ 2 + 1) * (v ^ 2 + 1))))
  unfold C
  field_simp
  ring

theorem sq_one_sub_C_mul_C (hv0 : v ≠ 0) (hu : InG2 u) (hv : InG2 v) (huv : InG2 (u / v)) :
    IsSquare (1 - C u * C v) := by
  have h2 : u ^ 2 + 1 ≠ 0 := by positivity
  have h3 : v ^ 2 + 1 ≠ 0 := by positivity
  refine sq_of_eq ?_ (((huv.mul hu).mul hv).mul
    (IsSquare.sq (v / (2 * (u ^ 2 + 1) * (v ^ 2 + 1)))))
  unfold C
  field_simp
  ring

/-- `refl/general_check.py`, identity 1: `1 + τ x(u)`. -/
theorem one_add_tau_xz (hz : z ≠ 0) :
    1 + (z ^ 2 - 1) / (2 * z) * xz z u =
      2 * (1 + z ^ 2 * u ^ 2) * (1 + z ^ 2) / ((1 + u ^ 2) * (2 * z) ^ 2) := by
  have h1 : z ^ 2 + 1 ≠ 0 := by positivity
  have h2 : u ^ 2 + 1 ≠ 0 := by positivity
  unfold xz C κ
  field_simp
  ring

/-- `refl/general_check.py`, identity 2: `1 + x(u) ι(x(u))`. -/
theorem one_add_xz_mul_ι_self (hz : z ≠ 0) :
    1 + xz z u * ι ((z ^ 2 - 1) / (2 * z)) (xz z u) =
      2 * u ^ 2 * (z ^ 2 + 1) / ((u ^ 2 + 1) * (u ^ 2 * z ^ 2 + 1)) := by
  have h1 : z ^ 2 + 1 ≠ 0 := by positivity
  have h2 : u ^ 2 + 1 ≠ 0 := by positivity
  have h3 : 1 + z ^ 2 * u ^ 2 ≠ 0 := by positivity
  have h4 : u ^ 2 * z ^ 2 + 1 ≠ 0 := by positivity
  unfold ι
  rw [one_add_tau_xz hz]
  unfold xz C κ
  field_simp
  ring

/-- `refl/general_check.py`, identity 3: `1 + x(u) x(v)`. -/
theorem one_add_xz_mul_xz (hz : z ≠ 0) :
    1 + xz z u * xz z v =
      4 * (1 + z ^ 2 * u ^ 2 * v ^ 2) * (1 + z ^ 2) / ((1 + u ^ 2) * (1 + v ^ 2) * (2 * z) ^ 2) := by
  have h1 : z ^ 2 + 1 ≠ 0 := by positivity
  have h2 : u ^ 2 + 1 ≠ 0 := by positivity
  have h3 : v ^ 2 + 1 ≠ 0 := by positivity
  unfold xz C κ
  field_simp
  ring

/-- `refl/general_check.py`, identity 4: `(1 + x(u) ι(x(v)))(1 + τ x(v))`. -/
theorem one_add_xz_mul_ι_xz (hz : z ≠ 0) :
    (1 + xz z u * ι ((z ^ 2 - 1) / (2 * z)) (xz z v)) * (1 + (z ^ 2 - 1) / (2 * z) * xz z v) =
      (u ^ 2 + v ^ 2) * (z ^ 2 + 1) ^ 2 / (2 * z ^ 2 * (u ^ 2 + 1) * (v ^ 2 + 1)) := by
  have h1 : z ^ 2 + 1 ≠ 0 := by positivity
  have h2 : u ^ 2 + 1 ≠ 0 := by positivity
  have h3 : v ^ 2 + 1 ≠ 0 := by positivity
  have h4 : 1 + z ^ 2 * v ^ 2 ≠ 0 := by positivity
  unfold ι
  rw [one_add_tau_xz hz]
  unfold xz C κ
  field_simp
  ring

end zparam

section sevenmeans

variable {z u v : ℚ}
  (gz : InG2 z) (gu : InG2 u) (gv : InG2 v) (gzu : InG2 (z * u)) (gzv : InG2 (z * v))
  (guv : InG2 (u / v)) (gzuv : InG2 (z * u * v))
  (hnd : [(z ^ 2 - 1) / (2 * z), z, -1 / z, xz z u, xz z v,
    ι ((z ^ 2 - 1) / (2 * z)) (xz z u), ι ((z ^ 2 - 1) / (2 * z)) (xz z v)].Nodup)
  (h0 : ∀ x ∈ [(z ^ 2 - 1) / (2 * z), z, -1 / z, xz z u, xz z v,
    ι ((z ^ 2 - 1) / (2 * z)) (xz z u), ι ((z ^ 2 - 1) / (2 * z)) (xz z v)], x ≠ 0)
include gz gu gv gzu gzv guv gzuv hnd h0

/-- **Fact 9, seven square means.** If `z, u, v, zu, zv, u/v, zuv ∈ G` (`2(1 + q²)` square), then
`{τ, z, -1/z, x(u), x(v), ι x(u), ι x(v)}` with `τ = (z² - 1)/(2z)` and
`x(w) = (C z + C w)/κ z` is a rational Diophantine septuple whenever its seven entries are
distinct and nonzero. -/
theorem seven_square_means_septuple :
    IsRationalDiophantineTuple [(z ^ 2 - 1) / (2 * z), z, -1 / z, xz z u, xz z v,
        ι ((z ^ 2 - 1) / (2 * z)) (xz z u), ι ((z ^ 2 - 1) / (2 * z)) (xz z v)].toFinset ∧
      [(z ^ 2 - 1) / (2 * z), z, -1 / z, xz z u, xz z v,
        ι ((z ^ 2 - 1) / (2 * z)) (xz z u), ι ((z ^ 2 - 1) / (2 * z)) (xz z v)].toFinset.card
        = 7 := by
  have hz : z ≠ 0 := h0 z (by simp)
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp [xz_zero hz] at hnd
  have e1 := C_div_κ hz
  have e2 := C_add_one_div_κ hz
  have e3 := C_sub_one_div_κ hz
  have key := zero_orbit_septuple (s := C z) (k := κ z) (c₁ := C u) (c₂ := C v) circle_C_κ
    (sq_one_add_C gz) (sq_one_sub_C gz) (sq_one_add_C gu) (sq_one_sub_C gu) (sq_one_add_C gv)
    (sq_one_sub_C gv) (sq_one_add_C_mul_C gz gu gzu) (sq_one_add_C_mul_C gz gv gzv)
    (sq_one_add_C_mul_C_add_C gz gu gv gzuv) (sq_one_sub_C_mul_C hv0 gu gv guv)
    (by rw [e1, e2, e3]; exact hnd) (by rw [e1, e2, e3]; exact h0)
  rw [e1, e2, e3] at key
  exact key

/-- **Fact 9, seven square means**, existential form. -/
theorem seven_square_means_septuple_exists : ∃ t, IsRationalDiophantineTuple t ∧ t.card = 7 :=
  ⟨_, seven_square_means_septuple gz gu gv gzu gzv guv gzuv hnd h0⟩

end sevenmeans

end Septuple
