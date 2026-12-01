import Septuple.TorsionSpec

namespace TorsionSpec

open DiophantineTuple

/- Explicit group-law computations on `addE` (chord, tangent and vertical cases). -/

private theorem pt_eq {a b c d : ℚ} : pt a b = pt c d ↔ a = c ∧ b = d := by
  simp [pt]

private theorem addE_tangent (A B x y : ℚ) (hy : y ≠ 0) :
    addE A B (pt x y) (pt x y) =
      pt (((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - x - x)
        ((3 * x ^ 2 + 2 * A * x + B) / (2 * y) *
          (x - (((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - x - x)) - y) := by
  have hc : ¬ (y + y = 0) := fun h => hy (by linarith)
  simp only [addE, pt, true_and, ite_true, ite_false, hc]

private theorem addE_chord (A B x y u v : ℚ) (hxu : x ≠ u) :
    addE A B (pt x y) (pt u v) =
      pt (((v - y) / (u - x)) ^ 2 - A - x - u)
        ((v - y) / (u - x) * (x - (((v - y) / (u - x)) ^ 2 - A - x - u)) - y) := by
  have hc : ¬ (x = u ∧ y + v = 0) := fun h => hxu h.1
  simp only [addE, pt, if_neg hc, if_neg hxu]

private theorem addE_chord_slope (A B x y u v j : ℚ) (hxu : x ≠ u) (hj : j * (u - x) = v - y) :
    addE A B (pt x y) (pt u v) = pt (j ^ 2 - A - x - u) (j * (x - (j ^ 2 - A - x - u)) - y) := by
  have hj' : (v - y) / (u - x) = j := by
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm hxu))]
    exact hj.symm
  rw [addE_chord _ _ _ _ _ _ hxu, hj']

private theorem addE_tangent_slope (A B x y j : ℚ) (hy : y ≠ 0)
    (hj : j * (2 * y) = 3 * x ^ 2 + 2 * A * x + B) :
    addE A B (pt x y) (pt x y) = pt (j ^ 2 - A - x - x) (j * (x - (j ^ 2 - A - x - x)) - y) := by
  have hj' : (3 * x ^ 2 + 2 * A * x + B) / (2 * y) = j := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hy)]
    exact hj.symm
  rw [addE_tangent _ _ _ _ hy, hj']

private theorem addE_vertical (A B x y : ℚ) : addE A B (pt x y) (pt x (-y)) = none := by
  simp [addE, pt]

theorem mulE_succ (A B : ℚ) (P : Pt) (n : ℕ) : mulE A B P (n + 1) = addE A B (mulE A B P n) P :=
  rfl

theorem mulE_one (A B : ℚ) (P : Pt) : mulE A B P 1 = P := by
  cases P <;> rfl

private theorem mulE_two (A B : ℚ) (P : Pt) : mulE A B P 2 = addE A B P P := by
  rw [mulE_succ, mulE_one]

theorem reflectionTranslation : ReflectionTranslation := by
  intro s k u y hb hu hE
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have hu1' : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hy2 : y ^ 2 = (u - 1) * (u ^ 2 - s ^ 2) := by
    simp only [onE, curve, pt] at hE
    linear_combination hE
  rw [addE_chord _ _ _ _ _ _ hu]
  have hj : ((0 - y) / (1 - u)) ^ 2 = (u ^ 2 - s ^ 2) / (u - 1) := by
    rw [div_pow, show (0 - y) ^ 2 = y ^ 2 by ring, hy2]
    field_simp
    ring
  have hx : ((0 - y) / (1 - u)) ^ 2 - -1 - u - 1 = (u - s ^ 2) / (u - 1) := by
    rw [hj]
    field_simp
    ring
  rw [hx, pt_eq]
  refine ⟨rfl, ?_⟩
  field_simp
  ring

theorem smallMultiples : SmallMultiples := by
  intro s k hb
  obtain ⟨hs, hk, hsk, -, -⟩ := hb
  dsimp only
  have h4 : s ^ 2 + 4 ≠ 0 := by positivity
  have hm : s ^ 2 - 4 ≠ 0 := by nlinarith [sq_nonneg k]
  have e2 : mulE (-1) (-s ^ 2) (pt 0 s) 2 = pt ((s ^ 2 + 4) / 4) (s * (s ^ 2 - 4) / 8) := by
    rw [mulE_two, addE_tangent_slope _ _ _ _ (-s / 2) hs (by field_simp; ring), pt_eq]
    constructor <;> ring
  have x2ne : (s ^ 2 + 4) / 4 ≠ 0 := by positivity
  have e3 : mulE (-1) (-s ^ 2) (pt 0 s) 3 =
      pt (ThreeX (s ^ 2))
        (s * (3 * s ^ 2 - 4) * (s ^ 2 - 4 * s - 4) * (s ^ 2 + 4 * s - 4) / (s ^ 2 + 4) ^ 3) := by
    rw [mulE_succ, e2, addE_chord_slope _ _ _ _ _ _ (s * (s ^ 2 - 12) / (2 * (s ^ 2 + 4))) x2ne
      (by field_simp; ring), pt_eq]
    unfold ThreeX
    constructor
    · field_simp
      ring
    · field_simp
      ring
  have x3ne : ThreeX (s ^ 2) ≠ 0 := by
    unfold ThreeX
    have : 4 - s ^ 2 ≠ 0 := fun h => hm (by linarith)
    positivity
  refine ⟨⟨_, e3⟩, ?_, fun hQ => ?_⟩
  · unfold ThreeX
    field_simp
    ring
  · have hQ' : s ^ 6 + 44 * s ^ 4 - 80 * s ^ 2 + 64 ≠ 0 := by
      intro h0
      apply hQ
      linear_combination h0
    have hQh : s ^ 2 * (s ^ 2 * (s ^ 2 + 44) - 80) + 64 ≠ 0 := by
      intro h0
      apply hQ'
      linear_combination h0
    have e4 : mulE (-1) (-s ^ 2) (pt 0 s) 4 =
        pt ((s ^ 2 + 4) * (s ^ 6 + 44 * s ^ 4 - 80 * s ^ 2 + 64) / (16 * s ^ 2 * (s ^ 2 - 4) ^ 2))
          ((s ^ 4 + 16 * s ^ 2 - 16) * (s ^ 4 - 8 * s ^ 3 - 8 * s ^ 2 + 16) *
            (s ^ 4 + 8 * s ^ 3 - 8 * s ^ 2 + 16) / (64 * s ^ 3 * (s ^ 2 - 4) ^ 3)) := by
      rw [mulE_succ, e3, addE_chord_slope _ _ _ _ _ _
        (-(s ^ 6 - 44 * s ^ 4 + 48 * s ^ 2 - 64) / (4 * s * (s ^ 2 - 4) * (s ^ 2 + 4))) x3ne
        (by unfold ThreeX; field_simp; ring), pt_eq]
      unfold ThreeX
      constructor
      · field_simp
        ring
      · field_simp
        ring
    have x4ne : (s ^ 2 + 4) * (s ^ 6 + 44 * s ^ 4 - 80 * s ^ 2 + 64) /
        (16 * s ^ 2 * (s ^ 2 - 4) ^ 2) ≠ 0 := by
      have : (16 : ℚ) * s ^ 2 * (s ^ 2 - 4) ^ 2 ≠ 0 := by positivity
      exact div_ne_zero (mul_ne_zero h4 hQ') this
    unfold multX
    rw [mulE_succ, e4, addE_chord_slope _ _ _ _ _ _
      ((s ^ 10 - 132 * s ^ 8 + 96 * s ^ 6 - 896 * s ^ 4 + 2304 * s ^ 2 - 1024) /
        (4 * s * (s ^ 2 - 4) * (s ^ 6 + 44 * s ^ 4 - 80 * s ^ 2 + 64))) x4ne
      (by field_simp; ring)]
    exact ⟨_, pt_eq.mpr ⟨by unfold FiveX; field_simp; ring, rfl⟩⟩

/-- A list of distinct nonzero rationals whose pairwise products plus one are squares is a tuple. -/
private theorem tuple_of_pairwise (L : List ℚ) (hnd : L.Nodup) (h0 : ∀ x ∈ L, x ≠ 0)
    (hsq : L.Pairwise fun x y => IsSquare (x * y + 1)) :
    IsRationalDiophantineTuple L.toFinset ∧ L.toFinset.card = L.length := by
  have : Std.Symm fun x y : ℚ => IsSquare (x * y + 1) := ⟨fun a b h => by rwa [mul_comm]⟩
  refine ⟨⟨fun x hx => h0 x (List.mem_toFinset.mp hx), fun x hx y hy hxy => ?_⟩,
    List.toFinset_card_of_nodup hnd⟩
  exact hsq.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy

theorem regularFamily : RegularFamily := by
  intro a s ha hs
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
  intro b c h A B P S hord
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
  have hb0 : b ≠ 0 := hord.2 b (by simp)
  have hc0 : c ≠ 0 := hord.2 c (by simp)
  have hw1 : w ^ 2 - 1 ≠ 0 := fun h0 => hb0 (by rw [hb, h0]; ring)
  have hw4 : w ^ 2 - 4 ≠ 0 := fun h0 => hc0 (by rw [hc, h0]; ring)
  have hh : h = (w ^ 2 - 1) * (w ^ 2 - 4) / (2 * w * (w ^ 2 - 2)) := by
    simp only [h]
    rw [hb, hc]
    field_simp
    ring
  have hh0 : h ≠ 0 := by
    rw [hh]
    exact div_ne_zero (mul_ne_zero hw1 hw4) (mul_ne_zero (mul_ne_zero two_ne_zero hw) h2w')
  have hA : A = (2 - w ^ 2) / (2 * w) * b + (2 - w ^ 2) / (2 * w) * c + b * c := rfl
  have hB : B = (2 - w ^ 2) / (2 * w) * b * c * ((2 - w ^ 2) / (2 * w) + b + c) := rfl
  -- the six pair identities
  have e_ab : 1 + (2 - w ^ 2) / (2 * w) * b = ((2 - w ^ 2) / (2 * w) + (2 + w ^ 2) / (2 * w)) ^ 2 / 4 := by
    rw [hb]
    field_simp
    ring
  have e_ac : 1 + (2 - w ^ 2) / (2 * w) * c = ((2 - w ^ 2) / (2 * w) - (2 + w ^ 2) / (2 * w)) ^ 2 / 4 := by
    rw [hc]
    field_simp
    ring
  have e_bc : 1 + b * c = 1 / (4 * ((2 - w ^ 2) / (2 * w)) ^ 2) := by
    rw [hb, hc]
    field_simp
    ring
  have hy2 : (-1 : ℚ) / (4 * ((2 - w ^ 2) / (2 * w))) ≠ 0 := by
    have : (4 : ℚ) * ((2 - w ^ 2) / (2 * w)) ≠ 0 := mul_ne_zero four_ne_zero ha
    exact div_ne_zero (by norm_num) this
  have eP2 : mulE A B P 2 = pt 1 (1 / (4 * ((2 - w ^ 2) / (2 * w)))) := by
    rw [mulE_two, addE_tangent _ _ _ _ hh0, pt_eq, hA, hB, hb, hc, hh]
    constructor
    · field_simp
      ring
    · field_simp
      ring
  refine ⟨?_, e_bc, e_ab, e_ac, ?_, ?_, eP2, ?_⟩
  · -- Tuple 4
    refine tuple_of_pairwise _ hord.1 hord.2 ?_
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    refine ⟨⟨⟨0, by field_simp; ring⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨((2 - w ^ 2) / (2 * w) + (2 + w ^ 2) / (2 * w)) / 2, ?_⟩
      rw [add_comm]
      rw [e_ab]
      ring
    · refine ⟨((2 - w ^ 2) / (2 * w) - (2 + w ^ 2) / (2 * w)) / 2, ?_⟩
      rw [add_comm, e_ac]
      ring
    · refine ⟨w ^ 2 / (w ^ 2 - 2), ?_⟩
      rw [hb]
      field_simp
      ring
    · refine ⟨2 / (w ^ 2 - 2), ?_⟩
      rw [hc]
      field_simp
      ring
    · refine ⟨1 / (2 * ((2 - w ^ 2) / (2 * w))), ?_⟩
      rw [add_comm, e_bc]
      field_simp
      norm_num
  · -- S on the curve
    simp only [onE, S, pt, curve]
    rw [hA, hB, hh, hb, hc]
    field_simp
    ring
  · -- 3S = O
    have eS2 : addE A B S S = pt 1 (1 / (4 * ((2 - w ^ 2) / (2 * w)))) := by
      simp only [S]
      rw [addE_tangent _ _ _ _ hy2, pt_eq, hA, hB, hb, hc]
      constructor
      · field_simp
        ring
      · field_simp
        ring
    rw [mulE_succ, mulE_two, eS2]
    simp only [S]
    rw [show (-1 : ℚ) / (4 * ((2 - w ^ 2) / (2 * w))) = -(1 / (4 * ((2 - w ^ 2) / (2 * w)))) by ring]
    exact addE_vertical _ _ _ _
  · -- 3P = (-bc, 0)
    rw [mulE_succ, eP2]
    simp only [P]
    rw [addE_chord _ _ _ _ _ _ one_ne_zero, pt_eq, hA, hb, hc, hh]
    constructor
    · field_simp
      ring
    · field_simp
      ring

theorem reflectionCoordinates : ReflectionCoordinates := by
  intro s k u v hb hu
  obtain ⟨hs, hk, hsk, -, -⟩ := hb
  dsimp only
  have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  unfold entry ra rb refl
  have h1 : 1 + s / k * ((s ^ 2 - u) / (s * k)) = (1 - u) / k ^ 2 := by
    linear_combination (norm := skip) (1 / k ^ 2) * hsk
    field_simp
    ring
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := skip) (1 / k ^ 2) * hsk
    field_simp
    ring
  · linear_combination (norm := skip) (1 / k ^ 2) * hsk
    field_simp
    ring
  · linear_combination (norm := skip) (1 / k ^ 2) * hsk
    field_simp
    ring
  · rw [h1]
    exact div_ne_zero hu1 (pow_ne_zero 2 hk)
  · rw [h1]
    linear_combination (norm := skip) (u / (s * k * (1 - u))) * hsk
    field_simp
    ring

theorem rationalChange : RationalChange := by
  intro t ht m w s x y
  have hm2 : 1 + m ^ 2 ≠ 0 := by positivity
  have hw : w ^ 2 = m ^ 2 - 5 := by
    simp only [w, m]
    field_simp
    ring
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · simp only [onE, curve, pt, s, x, y, sm]
    linear_combination (norm := skip) ((m ^ 2 - 1) ^ 2 * (m ^ 2 - 4) ^ 2 / (1 + m ^ 2) ^ 6) * hw
    field_simp
    ring
  · simp only [x]
    field_simp
    ring
  · simp only [x, s, sm]
    field_simp
    ring
  · simp only [x, s, sm]
    field_simp
    ring

theorem conjugateIdentity : ConjugateIdentity := by
  intro s k h y hb hh hE
  obtain ⟨hs, hk, hsk, -, -⟩ := hb
  simp only [onE, curve, pt] at hE
  dsimp only
  unfold conjugateX ra rb
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (norm := skip) (2 / h ^ 2) * hE
    field_simp
    ring
  · linear_combination (norm := skip) ((y ^ 2 - h ^ 3 + h ^ 2 - h * s ^ 2 - s ^ 2) / h ^ 4) * hE
    field_simp
    ring
  · linear_combination (norm := skip)
      ((y ^ 2 - h ^ 3 - 2 * h ^ 2 * s ^ 2 + h ^ 2 - h * s ^ 2 - s ^ 2) / (h ^ 2 * s ^ 2)) * hE +
        (2 * h - 3) * hsk
    field_simp
    ring
  · linear_combination (norm := skip)
      ((-y ^ 2 + h ^ 3 - h ^ 2 + h * s ^ 2 + s ^ 2) / (h ^ 2 * s ^ 2)) * hE + (-1 : ℚ) * hsk
    field_simp
    ring

theorem ellipticChange : EllipticChange := by
  intro s k c d hb hc hc1 hcm hd hd2
  obtain ⟨hs, hk, hsk, -, -⟩ := hb
  dsimp only
  have hD4 : 4 * c * (2 * c + (1 + c ^ 2) * k) = 4 * d ^ 2 := by linear_combination (-4) * hd2
  rw [hD4]
  have hkd : k * d ≠ 0 := mul_ne_zero hk hd
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · simp only [onE, curve, pt]
    linear_combination k ^ 2 * hd2 + c * k * hsk
  · rw [addE_tangent_slope _ _ _ _ ((4 * c + (3 * c ^ 2 + 1) * k) / (2 * d)) hkd
      (by linear_combination (norm := skip) hsk; field_simp; ring)]
    exact ⟨_, pt_eq.mpr ⟨by
      linear_combination (norm := skip) (-(2 + 2 * c * k) / d ^ 2) * hd2
      field_simp
      ring, rfl⟩⟩
  · field_simp
    ring
  · field_simp
    ring

theorem fourCycle : FourCycle := by
  intro a u y uPos yPos uNeg yNeg ha
  dsimp only
  intro hc hu hE hP hN
  have hu2 : u - 2 ≠ 0 := sub_ne_zero.mpr hu
  have hu2' : 2 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have ha1 : a ^ 2 - 1 ≠ 0 := by
    intro h0
    apply hc
    rw [show a - 1 / a = (a ^ 2 - 1) / a by field_simp, h0, zero_div]
  rw [addE_chord _ _ _ _ _ _ hu, pt_eq] at hP hN
  simp only [onE, curve, pt] at hE
  have key : ((a - 1 / a) ^ 2) ^ 2 * (u - 2) ^ 2 * (1 + u * uPos / (a - 1 / a) ^ 2) *
      (1 + u * uNeg / (a - 1 / a) ^ 2) = fourNorm ((a - 1 / a) ^ 2) u := by
    rw [← hP.1, ← hN.1]
    unfold fourNorm
    linear_combination (norm := skip)
      (-u * (-y ^ 2 * a ^ 2 * u + a ^ 4 * u ^ 3 - 8 * a ^ 4 * u ^ 2 + 17 * a ^ 4 * u - 8 * a ^ 4 +
        a ^ 2 * u ^ 4 - 7 * a ^ 2 * u ^ 3 + 16 * a ^ 2 * u ^ 2 - 18 * a ^ 2 * u + 16 * a ^ 2 + u ^ 3 -
        8 * u ^ 2 + 17 * u - 8) / (a ^ 2 * (u - 2) ^ 2)) * hE
    field_simp
    ring
  refine ⟨key, fun h1 h2 => ?_⟩
  rw [← key]
  have hsq : IsSquare (((a - 1 / a) ^ 2) ^ 2 * (u - 2) ^ 2) := by
    rw [show ((a - 1 / a) ^ 2) ^ 2 * (u - 2) ^ 2 = ((a - 1 / a) ^ 2 * (u - 2)) ^ 2 by ring]
    exact IsSquare.sq _
  exact (hsq.mul h1).mul h2

end TorsionSpec
