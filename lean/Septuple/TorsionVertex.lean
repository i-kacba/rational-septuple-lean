import Septuple.TorsionSpec

namespace TorsionSpec

open DiophantineTuple

/- TwoVertexConversion. With a = (2 - w²)/(2w), s = (2 + w²)/(2w) (a rational parametrization of
s² = a² + 2), K = -(w²-1)(w²-4)/(4w²) and L = (4t²w² - w⁴ + w² - 4)/(4w²); the key identities are
F₊ = (S + 2P)L² and F₋ = (S - 2P)L² with S = 2 - (m² - A - 1)/K, P = g/K (checked with sympy,
`ROOT/lean/torsion_work/sym11.py`). -/

theorem twoVertexConversion : TwoVertexConversion := by
  intro a s t ha hs
  obtain ⟨w, hw, ha', hs'⟩ : ∃ w : ℚ, w ≠ 0 ∧ a = (2 - w ^ 2) / (2 * w) ∧
      s = (2 + w ^ 2) / (2 * w) := by
    have hw : s - a ≠ 0 := by
      intro h0
      have : s = a := by linarith
      rw [this] at hs
      linarith
    refine ⟨s - a, hw, ?_, ?_⟩
    · rw [eq_div_iff (mul_ne_zero two_ne_zero hw)]
      linear_combination hs
    · rw [eq_div_iff (mul_ne_zero two_ne_zero hw)]
      linear_combination hs
  subst ha' hs'
  intro b c K A h m₀ s₀ β L m g hK hL
  have h2w : 2 - w ^ 2 ≠ 0 := fun h0 => ha (by rw [h0, zero_div])
  have h2w' : w ^ 2 - 2 ≠ 0 := fun h0 => h2w (by linarith)
  have hb : b = 2 * (w ^ 2 - 1) / (w * (w ^ 2 - 2)) := by
    simp only [b]
    field_simp
    ring
  have hc : c = -w * (w ^ 2 - 4) / (2 * (w ^ 2 - 2)) := by
    simp only [c]
    field_simp
    ring
  have hKe : K = -(w ^ 2 - 1) * (w ^ 2 - 4) / (4 * w ^ 2) := by
    simp only [K]
    rw [hb, hc]
    field_simp
    ring
  have hw1 : w ^ 2 - 1 ≠ 0 := fun h0 => hK (by rw [hKe, h0]; ring)
  have hw4 : w ^ 2 - 4 ≠ 0 := fun h0 => hK (by rw [hKe, h0]; ring)
  have hAe : A = (w ^ 4 - 2 * w ^ 3 - 6 * w ^ 2 + 4 * w + 4) * (w ^ 4 + 2 * w ^ 3 - 6 * w ^ 2 - 4 * w + 4) /
      (4 * w ^ 2 * (w ^ 2 - 2) ^ 2) := by
    simp only [A, a2]
    rw [hb, hc]
    field_simp
    ring
  have hhe : h = (w ^ 2 - 1) * (w ^ 2 - 4) / (2 * w * (w ^ 2 - 2)) := by
    simp only [h]
    rw [hb, hc]
    field_simp
    ring
  have hm₀ : m₀ = (2 - w ^ 2) / (2 * w) - 1 / (2 * ((2 - w ^ 2) / (2 * w))) := rfl
  have hs₀ : s₀ = -1 / (4 * ((2 - w ^ 2) / (2 * w))) := rfl
  have hβ : β = 1 - K := rfl
  have hLdef : L = t ^ 2 - β := rfl
  have hmdef : m = m₀ + (2 * β * m₀ - 2 * s₀ - 2 * K * t) / L := rfl
  have hgdef : g = K + t * (m - m₀) := rfl
  clear_value b c K A h m₀ s₀ β L m g
  have I1 : g ^ 2 = K ^ 2 - K * (m ^ 2 - A - 1) + (s₀ - m) ^ 2 - h ^ 2 := by
    subst hgdef hmdef hKe hβ hAe hhe hm₀ hs₀
    linear_combination (norm := skip)
      (-((w ^ 2 - 1) * (w ^ 2 - 4)) ^ 2 * (2 * t * w ^ 3 - 4 * t * w - w ^ 4 + 2 * w ^ 2 - 4) ^ 2 /
        (16 * L ^ 2 * w ^ 6 * (w ^ 2 - 2) ^ 2)) * hLdef
    field_simp
    ring
  have kp : Fplus ((2 - w ^ 2) / (2 * w)) t = (2 - (m ^ 2 - A - 1) / K + 2 * (g / K)) * L ^ 2 := by
    subst hgdef hmdef hKe hβ hAe hhe hm₀ hs₀
    unfold Fplus
    linear_combination (norm := skip)
      (-(4 * L * w ^ 4 - 16 * L * w ^ 2 + 16 * L + 8 * t * w ^ 3 - 16 * t * w - 3 * w ^ 4 +
        8 * w ^ 2 - 12) / (w ^ 2 - 2) ^ 2) * hLdef
    field_simp
    ring
  have km : Fminus ((2 - w ^ 2) / (2 * w)) t = (2 - (m ^ 2 - A - 1) / K - 2 * (g / K)) * L ^ 2 := by
    subst hgdef hmdef hKe hβ hAe hhe hm₀ hs₀
    unfold Fminus
    linear_combination (norm := skip)
      (-(2 * t * w ^ 3 - 4 * t * w - w ^ 4 + 2 * w ^ 2 - 4) *
        (2 * t * w ^ 3 - 4 * t * w - w ^ 4 + 6 * w ^ 2 - 4) / (w ^ 2 * (w ^ 2 - 2) ^ 2)) * hLdef
    field_simp
    ring
  refine ⟨I1, ?_⟩
  · constructor
    · rintro ⟨⟨f1, hf1⟩, ⟨f2, hf2⟩⟩
      refine ⟨(f1 + f2) / (2 * L), (f1 - f2) / (2 * L), ?_, ?_⟩
      · linear_combination (norm := skip) (-1 / (2 * L ^ 2)) * hf1 + (-1 / (2 * L ^ 2)) * hf2 +
          (1 / (2 * L ^ 2)) * kp + (1 / (2 * L ^ 2)) * km
        field_simp
        ring
      · linear_combination (norm := skip) (-1 / (4 * L ^ 2)) * hf1 + (1 / (4 * L ^ 2)) * hf2 +
          (1 / (4 * L ^ 2)) * kp + (-1 / (4 * L ^ 2)) * km
        field_simp
        ring
    · rintro ⟨x, y, hx, hy⟩
      refine ⟨⟨(x + y) * L, ?_⟩, ⟨(x - y) * L, ?_⟩⟩
      · rw [kp, ← hx, ← hy]
        ring
      · rw [km, ← hx, ← hy]
        ring

end TorsionSpec
