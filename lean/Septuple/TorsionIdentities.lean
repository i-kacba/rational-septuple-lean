import Septuple.TorsionSpec

namespace TorsionSpec

open DiophantineTuple

/- Proofs (torsion agent's targets that are identities or direct constructions). -/

private theorem pt_eq {a b c d : ℚ} : pt a b = pt c d ↔ a = c ∧ b = d := by
  simp [pt]

theorem strongParam : StrongParam := by
  intro m hm
  dsimp only
  have h1 : 1 + m ^ 2 ≠ 0 := by positivity
  have hf : 1 + (2 * m / (1 - m ^ 2)) ^ 2 = ((1 + m ^ 2) / (1 - m ^ 2)) ^ 2 := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf]
    unfold sm
    field_simp
    ring
  · rw [hf]
    unfold km
    field_simp
    ring
  · rw [hf]
    exact IsSquare.sq _
  · unfold sm km
    field_simp
    ring
  · refine ⟨(1 + 2 * m - m ^ 2) / (1 + m ^ 2), ?_⟩
    unfold sm
    field_simp
    ring
  · refine ⟨(1 - 2 * m - m ^ 2) / (1 + m ^ 2), ?_⟩
    unfold sm
    field_simp
    ring

theorem strongParamCovers : StrongParamCovers := by
  intro f
  constructor
  · rintro ⟨r, hr⟩
    -- take `r ≥ 0` and `m = f/(1 + r)`
    have hr' : 1 + f ^ 2 = |r| ^ 2 := by rw [sq_abs, hr]; ring
    have hpos : 0 < 1 + |r| := by positivity
    refine ⟨f / (1 + |r|), ?_, ?_⟩
    · have : 1 - (f / (1 + |r|)) ^ 2 = 2 / (1 + |r|) := by
        field_simp
        nlinarith [hr']
      rw [this]
      positivity
    · have h2 : (1 + |r|) ^ 2 - f ^ 2 = 2 * (1 + |r|) := by nlinarith [hr']
      have h3 : (1 + |r|) ^ 2 - f ^ 2 ≠ 0 := by rw [h2]; positivity
      field_simp
      rw [h2]
      ring
  · rintro ⟨m, hm, rfl⟩
    refine ⟨(1 + m ^ 2) / (1 - m ^ 2), ?_⟩
    field_simp
    ring

theorem rankZeroMaps : RankZeroMaps := by
  intro k y
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · linear_combination k ^ 2 * h
  · linear_combination k ^ 2 * h
  · linear_combination (-8 * k ^ 2) * h

theorem directProduct : DirectProduct := by
  intro L x hL
  induction L with
  | nil => exact ⟨1, by simp⟩
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    have ha : IsSquare (1 + a * x) := by
      have := hL a (by simp)
      unfold Edge at this
      rwa [add_comm] at this
    exact ha.mul (ih fun b hb => hL b (by simp [hb]))

theorem complementaryQuotient : ComplementaryQuotient := by
  intro K d e f z y hK hd he hf hz hy
  dsimp only
  have e1 : d * e * f / z ^ 2 - K * (d * e * f) / d = e * f * (d - K * z ^ 2) / z ^ 2 := by
    field_simp
  have e2 : d * e * f / z ^ 2 - K * (d * e * f) / e = d * f * (e - K * z ^ 2) / z ^ 2 := by
    field_simp
  have e3 : d * e * f / z ^ 2 - K * (d * e * f) / f = d * e * (f - K * z ^ 2) / z ^ 2 := by
    field_simp
  rw [e1, e2, e3, show (d * e * f * y / z ^ 3) ^ 2 = (d * e * f) ^ 2 * y ^ 2 / z ^ 6 by ring, hy]
  field_simp

theorem paper75Elliptic : Paper75Elliptic := by
  intro q p y₁ y₂ hq
  dsimp only
  intro h1 h2
  have hD : 1 + q ^ 2 ≠ 0 := by positivity
  simp only [div_pow, mul_pow]
  rw [h1, h2]
  field_simp
  ring

theorem companionIdentities : CompanionIdentities := by
  intro a c d ha hcd
  dsimp only
  have hcd' : 1 + d * c ≠ 0 := by rwa [mul_comm]
  refine ⟨?_, ?_, fun hce => ?_⟩
  · unfold companion
    field_simp
    ring
  · field_simp
    ring
  · unfold companion at hce ⊢
    rw [div_eq_iff hce]
    field_simp
    ring

theorem labelIdentities : LabelIdentities := by
  intro a t u ha ht hu
  dsimp only
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + u ^ 2 ≠ 0 := by positivity
  refine ⟨?_, fun hcd => ?_⟩
  · unfold label
    field_simp
    ring
  · unfold companion
    rw [div_eq_iff hcd]
    unfold label
    have h3 : 1 + (a / (t * u)) ^ 2 ≠ 0 := by positivity
    field_simp
    ring

theorem chordEdge : ChordEdge := by
  intro A B h j n u v w hh hpoly
  have h0 := hpoly 0
  simp only [curve] at h0
  have huvw : u * v * w = n ^ 2 - h ^ 2 := by linear_combination h0
  refine ⟨huvw, fun hw => ?_, fun hw => ?_⟩
  · rw [eq_div_iff hw]
    linear_combination huvw
  · subst hw
    unfold Edge
    refine ⟨n / h, ?_⟩
    field_simp
    linear_combination huvw

end TorsionSpec
