import Septuple.TorsionSpec

namespace TorsionSpec

open DiophantineTuple

/- Label-coordinate targets (paper 75 norm identities, midpoint projection). -/

private theorem sq_of_eq {r e : ℚ} (h : r = e) (he : IsSquare e) : IsSquare r := h ▸ he

theorem midpointProjection : MidpointProjection := by
  intro a u v ha hu hv hall
  dsimp only
  have h1 := hall 1 (by simp)
  have h2 := hall a (by simp)
  have h3 := hall u (by simp)
  have h4 := hall (a / u) (by simp)
  unfold sqMean at h1 h2 h3 h4
  refine ⟨⟨v - a / v, by field_simp; ring⟩, ⟨v + a / v, by field_simp; ring⟩, ?_, ?_⟩
  · refine sq_of_eq ?_ ((h1.mul h2).mul (IsSquare.sq (2 / v)))
    field_simp
    ring
  · refine sq_of_eq ?_ ((h3.mul h4).mul (IsSquare.sq (2 / v)))
    field_simp
    ring

theorem paper75Norm : Paper75Norm := by
  intro z x y u v hz hxu
  dsimp only
  intro hE1 hE2
  simp only [onE, curve, pt] at hE1 hE2
  have hd : x - u ≠ 0 := sub_ne_zero.mpr hxu
  have e1 : (x - u) ^ 2 * (((y - v) / (x - u)) ^ 2 - (z + 1 / z) - x - u) *
      (((y + v) / (x - u)) ^ 2 - (z + 1 / z) - x - u) = (u * x - 1) ^ 2 := by
    linear_combination (norm := skip)
      (-(2 * v ^ 2 * z - y ^ 2 * z + 2 * u ^ 3 * z - 2 * u ^ 2 * x * z + 2 * u ^ 2 * z ^ 2 +
        2 * u ^ 2 - 2 * u * x ^ 2 * z - 4 * u * x * z ^ 2 - 4 * u * x + x ^ 3 * z + x ^ 2 * z ^ 2 +
        x ^ 2 - x * z) / (z * (x - u) ^ 2)) * hE1 +
      (-(-v ^ 2 * z + u ^ 3 * z - 2 * u ^ 2 * x * z + u ^ 2 * z ^ 2 + u ^ 2 - 2 * u * x ^ 2 * z -
        4 * u * x * z ^ 2 - 4 * u * x - u * z + 4 * x ^ 3 * z + 4 * x ^ 2 * z ^ 2 + 4 * x ^ 2 +
        2 * x * z) / (z * (x - u) ^ 2)) * hE2
    field_simp
    ring
  have e2 : (x - u) ^ 2 * ((((y - v) / (x - u)) ^ 2 - (z + 1 / z) - x - u) +
      (((y + v) / (x - u)) ^ 2 - (z + 1 / z) - x - u)) =
      2 * (u * x ^ 2 + u ^ 2 * x + 2 * (z + 1 / z) * u * x + x + u) := by
    linear_combination (norm := skip) (2 : ℚ) * hE1 + (2 : ℚ) * hE2
    field_simp
    ring
  refine ⟨e1, e2, ?_, ?_, ?_⟩
  · linear_combination e1 + (z * x) * e2
  · linear_combination e1 + z ^ 3 * e2
  · linear_combination x ^ 2 * e1 + (z * x) * e2

private theorem tuple_of_pairwise (L : List ℚ) (hnd : L.Nodup) (h0 : ∀ x ∈ L, x ≠ 0)
    (hsq : L.Pairwise fun x y => IsSquare (x * y + 1)) :
    IsRationalDiophantineTuple L.toFinset ∧ L.toFinset.card = L.length := by
  have : Std.Symm fun x y : ℚ => IsSquare (x * y + 1) := ⟨fun a b h => by rwa [mul_comm]⟩
  refine ⟨⟨fun x hx => h0 x (List.mem_toFinset.mp hx), fun x hx y hy hxy => ?_⟩,
    List.toFinset_card_of_nodup hnd⟩
  exact hsq.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy

private theorem pairwise_of_tuple {L : List ℚ} (ht : IsRationalDiophantineTuple L.toFinset)
    (hnd : L.Nodup) : L.Pairwise fun x y => IsSquare (x * y + 1) :=
  hnd.imp_of_mem fun ha hb hne =>
    ht.2 _ (List.mem_toFinset.mpr ha) _ (List.mem_toFinset.mpr hb) hne

section labelpairs

variable {a D : ℚ} (ha : a ≠ 0) (hD : D ≠ 0) (hK : IsSquare ((1 + a ^ 2) * D))
include ha hD hK

theorem sq_a_lab {t : ℚ} (ht : IsSquare (D * (1 + t ^ 2))) : IsSquare (a * label a t + 1) := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  refine sq_of_eq ?_ (hK.div ht)
  unfold label
  field_simp
  ring

theorem sq_m_lab {t : ℚ} (ht : IsSquare (D * (1 + t ^ 2))) :
    IsSquare ((-1 / a) * label a t + 1) := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  refine sq_of_eq ?_ (((IsSquare.sq (t / a)).mul hK).div ht)
  unfold label
  field_simp
  ring

theorem sq_ll {t t' : ℚ} (ht : IsSquare (D * (1 + t ^ 2))) (ht' : IsSquare (D * (1 + t' ^ 2)))
    (hx : IsSquare (D * (1 + (t * t' / a) ^ 2))) : IsSquare (label a t * label a t' + 1) := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t' ^ 2 ≠ 0 := by positivity
  refine sq_of_eq ?_ ((hK.mul hx).div (ht.mul ht'))
  unfold label
  field_simp
  ring

theorem sq_ll_conv {t t' : ℚ} (ht : IsSquare (D * (1 + t ^ 2)))
    (ht' : IsSquare (D * (1 + t' ^ 2))) (h : IsSquare (label a t * label a t' + 1)) :
    IsSquare (D * (1 + (t * t' / a) ^ 2)) := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t' ^ 2 ≠ 0 := by positivity
  have h3 : 1 + a ^ 2 ≠ 0 := by positivity
  refine sq_of_eq ?_ ((h.mul (ht.mul ht')).div hK)
  unfold label
  field_simp
  ring

end labelpairs

theorem paper75 : Paper75 := by
  intro q p w hq hp hw hq1
  dsimp only
  intro c1 c2 c3 c4 c5 hord
  unfold LabelClass at c1 c2 c3 c4
  unfold six75 at hord ⊢
  dsimp only at hord ⊢
  set a := w / (p * q) with ha_def
  have ha : a ≠ 0 := div_ne_zero hw (mul_ne_zero hp hq)
  have hD : 1 + q ^ 2 ≠ 0 := by positivity
  have hK : IsSquare ((1 + a ^ 2) * (1 + q ^ 2)) := by
    refine sq_of_eq ?_ (c5.div (IsSquare.sq (p * q)))
    rw [ha_def]
    field_simp
    ring
  have hDD : IsSquare ((1 + q ^ 2) * (1 + q ^ 2)) := ⟨1 + q ^ 2, rfl⟩
  -- classes of the labels
  have C1 : IsSquare ((1 + q ^ 2) * (1 + (a * p) ^ 2)) := by
    refine sq_of_eq ?_ (c4.mul (IsSquare.sq (w / q)))
    rw [ha_def]; field_simp; ring
  have C2 : IsSquare ((1 + q ^ 2) * (1 + q ^ 2)) := hDD
  have C3 : IsSquare ((1 + q ^ 2) * (1 + (1 / (p * q)) ^ 2)) := by
    refine sq_of_eq ?_ (c1.div (IsSquare.sq (q * p)))
    field_simp; ring
  have C4 : IsSquare ((1 + q ^ 2) * (1 + (1 / q) ^ 2)) := by
    refine sq_of_eq ?_ (hDD.div (IsSquare.sq q))
    field_simp
    ring
  have C5 : IsSquare ((1 + q ^ 2) * (1 + (q / p) ^ 2)) := c2
  -- classes of the pair quantities `tᵢ tⱼ / a`
  have P12 : IsSquare ((1 + q ^ 2) * (1 + (a * p * q / a) ^ 2)) := by
    refine sq_of_eq ?_ c1
    field_simp
  have P13 : IsSquare ((1 + q ^ 2) * (1 + (a * p * (1 / (p * q)) / a) ^ 2)) := by
    refine sq_of_eq ?_ C4
    field_simp
  have P14 : IsSquare ((1 + q ^ 2) * (1 + (a * p * (1 / q) / a) ^ 2)) := by
    refine sq_of_eq ?_ (c2.mul (IsSquare.sq (p / q)))
    field_simp; ring
  have P15 : IsSquare ((1 + q ^ 2) * (1 + (a * p * (q / p) / a) ^ 2)) := by
    refine sq_of_eq ?_ hDD
    field_simp
  have P23 : IsSquare ((1 + q ^ 2) * (1 + (q * (1 / (p * q)) / a) ^ 2)) := by
    refine sq_of_eq ?_ c4
    rw [ha_def]; field_simp
  have P24 : IsSquare ((1 + q ^ 2) * (1 + (q * (1 / q) / a) ^ 2)) := by
    refine sq_of_eq ?_ (hK.div (IsSquare.sq a))
    field_simp; ring
  have P34 : IsSquare ((1 + q ^ 2) * (1 + (1 / (p * q) * (1 / q) / a) ^ 2)) := by
    refine sq_of_eq ?_ (c3.div (IsSquare.sq (q * w)))
    rw [ha_def]; field_simp; ring
  have P45 : IsSquare ((1 + q ^ 2) * (1 + (1 / q * (q / p) / a) ^ 2)) := by
    refine sq_of_eq ?_ c4
    rw [ha_def]; field_simp
  have z0 : IsSquare (a * (-1 / a) + 1) := ⟨0, by field_simp; ring⟩
  have six : [a, -1 / a, label a (a * p), label a q, label a (1 / (p * q)), label a (1 / q)].Pairwise
      fun x y => IsSquare (x * y + 1) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨z0, sq_a_lab ha hD hK C1, sq_a_lab ha hD hK C2, sq_a_lab ha hD hK C3,
        sq_a_lab ha hD hK C4⟩,
      ⟨sq_m_lab ha hD hK C1, sq_m_lab ha hD hK C2, sq_m_lab ha hD hK C3, sq_m_lab ha hD hK C4⟩,
      ⟨sq_ll ha hD hK C1 C2 P12, sq_ll ha hD hK C1 C3 P13, sq_ll ha hD hK C1 C4 P14⟩,
      ⟨sq_ll ha hD hK C2 C3 P23, sq_ll ha hD hK C2 C4 P24⟩, sq_ll ha hD hK C3 C4 P34⟩
  refine ⟨tuple_of_pairwise _ hord.1 hord.2 six, fun hord7 => ?_⟩
  constructor
  · intro ht
    have hp7 := pairwise_of_tuple ht.1 hord7.1
    simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      IsEmpty.forall_iff, implies_true] at hp7
    obtain ⟨-, -, -, ⟨-, -, l25⟩, ⟨-, l35⟩, -⟩ := hp7
    have Q25 := sq_ll_conv ha hD hK C2 C5 l25
    have Q35 := sq_ll_conv ha hD hK C3 C5 l35
    refine ⟨?_, ?_⟩
    · refine sq_of_eq ?_ (Q25.mul (IsSquare.sq w))
      rw [ha_def]; field_simp
    · refine sq_of_eq ?_ (Q35.mul (IsSquare.sq (p * w)))
      rw [ha_def]; field_simp; ring
  · rintro ⟨c7, c8⟩
    have P25 : IsSquare ((1 + q ^ 2) * (1 + (q * (q / p) / a) ^ 2)) := by
      refine sq_of_eq ?_ (c7.div (IsSquare.sq w))
      rw [ha_def]; field_simp
    have P35 : IsSquare ((1 + q ^ 2) * (1 + (1 / (p * q) * (q / p) / a) ^ 2)) := by
      refine sq_of_eq ?_ (c8.div (IsSquare.sq (p * w)))
      rw [ha_def]; field_simp; ring
    refine tuple_of_pairwise _ hord7.1 hord7.2 ?_
    simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      IsEmpty.forall_iff, implies_true]
    exact ⟨⟨z0, sq_a_lab ha hD hK C1, sq_a_lab ha hD hK C2, sq_a_lab ha hD hK C3,
        sq_a_lab ha hD hK C4, sq_a_lab ha hD hK C5⟩,
      ⟨sq_m_lab ha hD hK C1, sq_m_lab ha hD hK C2, sq_m_lab ha hD hK C3, sq_m_lab ha hD hK C4,
        sq_m_lab ha hD hK C5⟩,
      ⟨sq_ll ha hD hK C1 C2 P12, sq_ll ha hD hK C1 C3 P13, sq_ll ha hD hK C1 C4 P14,
        sq_ll ha hD hK C1 C5 P15⟩,
      ⟨sq_ll ha hD hK C2 C3 P23, sq_ll ha hD hK C2 C4 P24, sq_ll ha hD hK C2 C5 P25⟩,
      ⟨sq_ll ha hD hK C3 C4 P34, sq_ll ha hD hK C3 C5 P35⟩, sq_ll ha hD hK C4 C5 P45⟩

end TorsionSpec
