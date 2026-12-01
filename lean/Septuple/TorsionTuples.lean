import Septuple.TorsionSpec

namespace TorsionSpec

open DiophantineTuple

/- Tuple-level targets: the reflected quintuple/septuple (fact 9), frozen labels, the
zero-pair septuple criterion and the published witnesses. -/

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

private theorem sq_of_eq {r e : ℚ} (h : r = e) (he : IsSquare e) : IsSquare r := h ▸ he

theorem sq_of_eq_div {u v w : ℚ} (hw : w ≠ 0) (e : u = v / w) (hu : IsSquare u)
    (hw' : IsSquare w) : IsSquare v := by
  have : v = u * w := by rw [e, div_mul_cancel₀ _ hw]
  rw [this]
  exact hu.mul hw'

section reflected

variable {s k : ℚ} (hs : s ≠ 0) (hk : k ≠ 0) (hsk : s ^ 2 + k ^ 2 = 1)
include hs hk hsk

theorem L_tp : s / k * ((s + 1) / k) + 1 = (1 + s) / k ^ 2 := by
  linear_combination (norm := skip) (1 / k ^ 2) * hsk
  field_simp
  ring

theorem L_tq : s / k * ((s - 1) / k) + 1 = (1 - s) / k ^ 2 := by
  linear_combination (norm := skip) (1 / k ^ 2) * hsk
  field_simp
  ring

theorem L_pq : (s + 1) / k * ((s - 1) / k) + 1 = 0 := by
  linear_combination (norm := skip) (1 / k ^ 2) * hsk
  field_simp
  ring

theorem L_tx (w : ℚ) : s / k * entry s k w + 1 = (1 - w) / k ^ 2 := by
  unfold entry
  linear_combination (norm := skip) (1 / k ^ 2) * hsk
  field_simp
  ring

theorem L_px (w : ℚ) : (s + 1) / k * entry s k w + 1 = (1 + s) * (1 - w / s) / k ^ 2 := by
  unfold entry
  linear_combination (norm := skip) (1 / k ^ 2) * hsk
  field_simp
  ring

theorem L_qx (w : ℚ) : (s - 1) / k * entry s k w + 1 = (1 - s) * (1 + w / s) / k ^ 2 := by
  unfold entry
  linear_combination (norm := skip) (1 / k ^ 2) * hsk
  field_simp
  ring

theorem L_xx (u v : ℚ) : entry s k u * entry s k v + 1 = ra (s ^ 2) u v / k ^ 2 := by
  unfold entry ra
  linear_combination (norm := skip) (1 / k ^ 2) * hsk
  field_simp
  ring

theorem L_refl {w : ℚ} (hw : 1 - w ≠ 0) :
    refl (s / k) (entry s k w) = w * k / (s * (1 - w)) := by
  have h1 : 1 + s / k * entry s k w = (1 - w) / k ^ 2 := by
    rw [add_comm]
    exact L_tx hs hk hsk w
  unfold refl
  rw [h1]
  unfold entry
  field_simp
  ring

theorem L_ιι {u v : ℚ} (hu : 1 - u ≠ 0) (hv : 1 - v ≠ 0) :
    u * k / (s * (1 - u)) * (v * k / (s * (1 - v))) + 1 = ra (s ^ 2) u v / ((1 - u) * (1 - v)) := by
  unfold ra
  linear_combination (norm := skip) (u * v / (s ^ 2 * (1 - u) * (1 - v))) * hsk
  field_simp
  ring

end reflected

theorem L_tι {s k w : ℚ} (hs : s ≠ 0) (hk : k ≠ 0) (hw : 1 - w ≠ 0) :
    s / k * (w * k / (s * (1 - w))) + 1 = 1 / (1 - w) := by
  field_simp
  ring

theorem L_pι {s k w : ℚ} (hs : s ≠ 0) (hk : k ≠ 0) (hw : 1 - w ≠ 0) :
    (s + 1) / k * (w * k / (s * (1 - w))) + 1 = (1 + w / s) / (1 - w) := by
  field_simp
  ring

theorem L_qι {s k w : ℚ} (hs : s ≠ 0) (hk : k ≠ 0) (hw : 1 - w ≠ 0) :
    (s - 1) / k * (w * k / (s * (1 - w))) + 1 = (1 - w / s) / (1 - w) := by
  field_simp
  ring

theorem L_xι {s k u v : ℚ} (hs : s ≠ 0) (hk : k ≠ 0) (hv : 1 - v ≠ 0) :
    entry s k u * (v * k / (s * (1 - v))) + 1 = rb (s ^ 2) u v / (1 - v) := by
  unfold entry rb
  field_simp
  ring

theorem L_ιx {s k u v : ℚ} (hs : s ≠ 0) (hk : k ≠ 0) (hu : 1 - u ≠ 0) :
    u * k / (s * (1 - u)) * entry s k v + 1 = rb (s ^ 2) u v / (1 - u) := by
  unfold entry rb
  field_simp
  ring

theorem L_xιself {s k w : ℚ} (hs : s ≠ 0) (hk : k ≠ 0) (hw : 1 - w ≠ 0) :
    entry s k w * (w * k / (s * (1 - w))) + 1 = (1 - w / s) * (1 + w / s) / (1 - w) := by
  unfold entry
  field_simp
  ring

theorem reflectionFive : ReflectionFive := by
  intro s k u hb hu hm hord
  obtain ⟨hs, hk, hsk, Sp, Sm⟩ := hb
  obtain ⟨M1, M2, M3⟩ := hm
  have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  refine tuple_of_pairwise _ hord.1 hord.2 ?_
  simp only [five, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  rw [L_refl hs hk hsk hu1]
  have hk2 := IsSquare.sq k
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact sq_of_eq (L_tp hs hk hsk) (Sp.div hk2)
  · exact sq_of_eq (L_tq hs hk hsk) (Sm.div hk2)
  · exact sq_of_eq (L_tx hs hk hsk u) (M1.div hk2)
  · exact sq_of_eq (L_tι hs hk hu1) (IsSquare.one.div M1)
  · exact sq_of_eq (L_pq hs hk hsk) ⟨0, by ring⟩
  · exact sq_of_eq (L_px hs hk hsk u) ((Sp.mul M2).div hk2)
  · exact sq_of_eq (L_pι hs hk hu1) (M3.div M1)
  · exact sq_of_eq (L_qx hs hk hsk u) ((Sm.mul M3).div hk2)
  · exact sq_of_eq (L_qι hs hk hu1) (M2.div M1)
  · exact sq_of_eq (L_xιself hs hk hu1) ((M2.mul M3).div M1)

theorem reflectionSeven : ReflectionSeven := by
  intro s k u v hb hu hv hmu hmv hord
  obtain ⟨hs, hk, hsk, Sp, Sm⟩ := hb
  obtain ⟨U1, U2, U3⟩ := hmu
  obtain ⟨V1, V2, V3⟩ := hmv
  have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hv1 : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  have hk2 := IsSquare.sq k
  have hk0 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  constructor
  · intro ht
    have hp := pairwise_of_tuple ht.1 hord.1
    simp only [seven, five, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      IsEmpty.forall_iff, implies_true] at hp
    rw [L_refl hs hk hsk hu1, L_refl hs hk hsk hv1] at hp
    obtain ⟨-, -, -, ⟨-, hxx, hxι⟩, -, -⟩ := hp
    exact ⟨sq_of_eq_div hk0 (L_xx hs hk hsk u v) hxx hk2,
      sq_of_eq_div hv1 (L_xι hs hk hv1) hxι V1⟩
  · rintro ⟨F, H⟩
    refine tuple_of_pairwise _ hord.1 hord.2 ?_
    simp only [seven, five, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      IsEmpty.forall_iff, implies_true]
    rw [L_refl hs hk hsk hu1, L_refl hs hk hsk hv1]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
      ⟨?_, ?_⟩, ?_⟩
    -- τ
    · exact sq_of_eq (L_tp hs hk hsk) (Sp.div hk2)
    · exact sq_of_eq (L_tq hs hk hsk) (Sm.div hk2)
    · exact sq_of_eq (L_tx hs hk hsk u) (U1.div hk2)
    · exact sq_of_eq (L_tι hs hk hu1) (IsSquare.one.div U1)
    · exact sq_of_eq (L_tx hs hk hsk v) (V1.div hk2)
    · exact sq_of_eq (L_tι hs hk hv1) (IsSquare.one.div V1)
    -- (s+1)/k
    · exact sq_of_eq (L_pq hs hk hsk) ⟨0, by ring⟩
    · exact sq_of_eq (L_px hs hk hsk u) ((Sp.mul U2).div hk2)
    · exact sq_of_eq (L_pι hs hk hu1) (U3.div U1)
    · exact sq_of_eq (L_px hs hk hsk v) ((Sp.mul V2).div hk2)
    · exact sq_of_eq (L_pι hs hk hv1) (V3.div V1)
    -- (s-1)/k
    · exact sq_of_eq (L_qx hs hk hsk u) ((Sm.mul U3).div hk2)
    · exact sq_of_eq (L_qι hs hk hu1) (U2.div U1)
    · exact sq_of_eq (L_qx hs hk hsk v) ((Sm.mul V3).div hk2)
    · exact sq_of_eq (L_qι hs hk hv1) (V2.div V1)
    -- x_u
    · exact sq_of_eq (L_xιself hs hk hu1) ((U2.mul U3).div U1)
    · exact sq_of_eq (L_xx hs hk hsk u v) (F.div hk2)
    · exact sq_of_eq (L_xι hs hk hv1) (H.div V1)
    -- ι x_u
    · exact sq_of_eq (L_ιx hs hk hu1) (H.div U1)
    · exact sq_of_eq (L_ιι hs hk hsk hu1 hv1) (F.div (U1.mul V1))
    -- x_v
    · exact sq_of_eq (L_xιself hs hk hv1) ((V2.mul V3).div V1)

theorem frozenLabels : FrozenLabels := by
  intro s k p q hb hp1 hp2 hq1 hq2 hpq hsp hsq hsp0 hsq0 hord
  have hs : s ≠ 0 := hb.1
  have hu : s * p ≠ 1 := fun h => hsp0 (by rw [h]; ring)
  have hv : s * q ≠ 1 := fun h => hsq0 (by rw [h]; ring)
  have markp : mark s (s * p) := ⟨hsp, by rwa [mul_div_cancel_left₀ _ hs],
    by rwa [mul_div_cancel_left₀ _ hs]⟩
  have markq : mark s (s * q) := ⟨hsq, by rwa [mul_div_cancel_left₀ _ hs],
    by rwa [mul_div_cancel_left₀ _ hs]⟩
  have hra : ra (s ^ 2) (s * p) (s * q) = 1 + p * q - s * (p + q) := by
    unfold ra
    field_simp
    ring
  have hrb : rb (s ^ 2) (s * p) (s * q) = 1 - p * q := by
    unfold rb
    field_simp
  rw [reflectionSeven s k (s * p) (s * q) hb hu hv markp markq hord, hra, hrb]
  exact ⟨fun h => h.1, fun h => ⟨h, hpq⟩⟩

theorem tripleSeven : TripleSeven := by
  intro a b c d e f hord
  have ha : a ≠ 0 := hord.2 a (by simp)
  have ez : ∀ x : ℚ, (-1 / a) * x + 1 = 1 - x / a := fun x => by ring
  have z0 : IsSquare (a * (-1 / a) + 1) := ⟨0, by field_simp; ring⟩
  constructor
  · intro ht
    have hp := pairwise_of_tuple ht.1 hord.1
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true, ez] at hp
    obtain ⟨⟨-, ab, ac, ad, ae, af⟩, ⟨qb, qc, qd, qe, qf⟩, ⟨bc, bd, be, bf⟩, ⟨cd, ce, cf⟩,
      ⟨de, df⟩, ef⟩ := hp
    exact ⟨ab, ac, bc, qb, qc, ⟨ad, bd, cd⟩, ⟨ae, be, ce⟩, ⟨af, bf, cf⟩, qd, qe, qf, de, df, ef⟩
  · rintro ⟨ab, ac, bc, qb, qc, ⟨ad, bd, cd⟩, ⟨ae, be, ce⟩, ⟨af, bf, cf⟩, qd, qe, qf, de, df, ef⟩
    have := tuple_of_pairwise [a, -1 / a, b, c, d, e, f] hord.1 hord.2 (by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true, ez]
      exact ⟨⟨z0, ab, ac, ad, ae, af⟩, ⟨qb, qc, qd, qe, qf⟩, ⟨bc, bd, be, bf⟩, ⟨cd, ce, cf⟩,
        ⟨de, df⟩, ef⟩)
    exact this

theorem publishedWitnesses : PublishedWitnesses := by
  refine ⟨?_, ?_, ?_⟩
  · refine tuple_of_pairwise _ (by norm_num) (by norm_num) ?_
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    norm_num
  · refine tuple_of_pairwise _ (by norm_num) (by norm_num) ?_
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    norm_num
  · refine tuple_of_pairwise _ (by norm_num) (by norm_num) ?_
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    norm_num


/- Coset → mark (the doubling half of ReflectionCoset) and FromCoset. -/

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

private theorem addE_same_x (A B x y v : ℚ) (hyv : y + v ≠ 0) :
    addE A B (pt x y) (pt x v) =
      pt (((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - x - x)
        ((3 * x ^ 2 + 2 * A * x + B) / (2 * y) *
          (x - (((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - x - x)) - y) := by
  simp only [addE, pt, true_and, ite_true, ite_false, hyv]

private theorem curve_roots {A B C e1 e2 e3 x : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hC : C = -(e1 * e2 * e3)) :
    curve A B C x = (x - e1) * (x - e2) * (x - e3) := by
  subst hA hB hC
  unfold curve
  ring

/-- Doubling: `x(2Q) - e₁ = (((x - e₁)² - (e₁ - e₂)(e₁ - e₃))/(2y))²`. -/
private theorem double_sub_root {A B e1 e2 e3 x y : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hy : y ≠ 0)
    (hE : y ^ 2 = (x - e1) * (x - e2) * (x - e3)) :
    ((3 * x ^ 2 + 2 * A * x + B) / (2 * y)) ^ 2 - A - x - x - e1 =
      (((x - e1) ^ 2 - (e1 - e2) * (e1 - e3)) / (2 * y)) ^ 2 := by
  subst hA hB
  linear_combination (norm := skip) (-(-(e1 + e2 + e3) + 2 * x + e1) / y ^ 2) * hE
  field_simp
  ring

/-- If `2Q = (X, Y)` on `y² = (x - e₁)(x - e₂)(x - e₃)`, then `X - e₁` is a square. -/
private theorem double_isSquare {A B C e1 e2 e3 : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hC : C = -(e1 * e2 * e3)) {Q : Pt} {X Y : ℚ}
    (hQ : onE A B C Q) (h2 : addE A B Q Q = pt X Y) : IsSquare (X - e1) := by
  rcases Q with _ | ⟨x, y⟩
  · simp [addE, pt] at h2
  · by_cases hy : y = 0
    · subst hy
      simp [addE, pt] at h2
    · have hE : y ^ 2 = (x - e1) * (x - e2) * (x - e3) := by
        simp only [onE] at hQ
        rw [hQ, curve_roots hA hB hC]
      rw [show (some (x, y) : Pt) = pt x y from rfl, addE_tangent _ _ _ _ hy, pt_eq] at h2
      rw [← h2.1, double_sub_root hA hB hy hE]
      exact IsSquare.sq _

private theorem double_on_curve {A B C : ℚ} {Q : Pt} {x2 y2 : ℚ} (hQ : onE A B C Q)
    (h : addE A B Q Q = pt x2 y2) : y2 ^ 2 = curve A B C x2 := by
  rcases Q with _ | ⟨x, y⟩
  · simp [addE, pt] at h
  · by_cases hy : y = 0
    · subst hy
      simp [addE, pt] at h
    · rw [show (some (x, y) : Pt) = pt x y from rfl, addE_tangent _ _ _ _ hy, pt_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [onE] at hQ
      unfold curve at hQ ⊢
      linear_combination (norm := skip) hQ
      field_simp
      ring

/-- Chord identity: `(p - e)(x₂ - e)(x₃ - e) = (λ(e - p) + q)²` for a root `e` of the cubic. -/
private theorem chord_root {A B C p q x2 y2 e : ℚ} (hpx : p ≠ x2)
    (hP : q ^ 2 = curve A B C p) (hX : y2 ^ 2 = curve A B C x2) (he : curve A B C e = 0) :
    (p - e) * (x2 - e) * (((y2 - q) / (x2 - p)) ^ 2 - A - p - x2 - e) =
      ((y2 - q) / (x2 - p) * (e - p) + q) ^ 2 := by
  have hd : x2 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpx)
  unfold curve at hP hX he
  linear_combination (norm := skip) (-(e - p) / (x2 - p)) * hX + ((e - x2) / (x2 - p)) * hP - he
  field_simp
  ring

private theorem not_isSquare_neg {x : ℚ} (hx : x < 0) : ¬ IsSquare x := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

/-- **Coset → mark.** A point of `P₀ + 2E(ℚ)` on the reflection curve has a marked abscissa. -/
theorem mark_of_coset {s k u y : ℚ} (hb : base s k)
    (hcos : coset2 (-1) (-s ^ 2) (s ^ 2) (pt 0 s) (pt u y)) : mark s u := by
  obtain ⟨hs, hk, hsk, Sp, Sm⟩ := hb
  have hk2 : 0 < k ^ 2 := by positivity
  have hs1 : s < 1 := by nlinarith
  have hs1' : -1 < s := by nlinarith
  obtain ⟨Q, hQ, hR⟩ := hcos
  have hA1 : (-1 : ℚ) = -(1 + s + -s) := by ring
  have hB1 : -s ^ 2 = 1 * s + 1 * -s + s * -s := by ring
  have hC1 : s ^ 2 = -(1 * s * -s) := by ring
  rcases hX : addE (-1) (-s ^ 2) Q Q with _ | ⟨x2, y2⟩
  · rw [hX] at hR
    simp only [addE, pt, Option.some.injEq, Prod.mk.injEq] at hR
    obtain ⟨rfl, -⟩ := hR
    exact ⟨⟨1, by ring⟩, ⟨1, by simp⟩, ⟨1, by simp⟩⟩
  · have hX' : addE (-1) (-s ^ 2) Q Q = pt x2 y2 := hX
    rw [hX] at hR
    have d1 := double_isSquare hA1 hB1 hC1 hQ hX'
    have d2 := double_isSquare (e1 := s) (e2 := 1) (e3 := -s) (by ring) (by ring) (by ring) hQ hX'
    have d3 := double_isSquare (e1 := -s) (e2 := 1) (e3 := s) (by ring) (by ring) (by ring) hQ hX'
    have hXon := double_on_curve hQ hX'
    have hx20 : (0 : ℚ) ≠ x2 := by
      rintro rfl
      exact not_isSquare_neg (by norm_num) d1
    have hP0 : s ^ 2 = curve (-1) (-s ^ 2) (s ^ 2) 0 := by unfold curve; ring
    rw [show (some (x2, y2) : Pt) = pt x2 y2 from rfl, addE_chord _ _ _ _ _ _ hx20, pt_eq] at hR
    obtain ⟨hu, -⟩ := hR
    have k1 := chord_root (e := 1) hx20 hP0 hXon (by unfold curve; ring)
    have k2 := chord_root (e := s) hx20 hP0 hXon (by unfold curve; ring)
    have k3 := chord_root (e := -s) hx20 hP0 hXon (by unfold curve; ring)
    rw [hu] at k1 k2 k3
    have hx2s : x2 - s ≠ 0 := by
      intro h0
      apply not_isSquare_neg (show x2 - 1 < 0 by linarith) d1
    have hx2s' : x2 - -s ≠ 0 := by
      intro h0
      apply not_isSquare_neg (show x2 - 1 < 0 by linarith) d1
    refine ⟨?_, ?_, ?_⟩
    · by_cases hx21 : x2 - 1 = 0
      · -- `X = (1, 0)`: then `u = s²` and `1 - u = k²`
        have hx2 : x2 = 1 := by linarith
        subst hx2
        have hy2 : y2 = 0 := by
          have : y2 ^ 2 = 0 := by rw [hXon]; unfold curve; ring
          exact pow_eq_zero_iff (by norm_num) |>.mp this
        subst hy2
        refine ⟨k, ?_⟩
        rw [← hu]
        field_simp
        linear_combination (-1 : ℚ) * hsk
      · refine sq_of_eq ?_ ((IsSquare.sq ((y2 - s) / (x2 - 0) * (1 - 0) + s)).div d1)
        rw [← k1]
        field_simp
        ring
    · refine sq_of_eq ?_ ((IsSquare.sq ((y2 - s) / (x2 - 0) * (s - 0) + s)).div
        ((IsSquare.sq s).mul d2))
      rw [← k2]
      field_simp
      ring
    · refine sq_of_eq ?_ ((IsSquare.sq ((y2 - s) / (x2 - 0) * (-s - 0) + s)).div
        ((IsSquare.sq s).mul d3))
      rw [← k3]
      field_simp
      ring

theorem fromCoset : FromCoset := by
  intro s k u y u' y' hb
  dsimp only
  intro hE hE' hc hc' hu hu' hord
  exact reflectionSeven s k u u' hb hu hu' (mark_of_coset hb hc) (mark_of_coset hb hc') hord


/- The construction half of ReflectionCoset (marks ⇒ coset). -/

/-- Halving: if `x₀ - eᵢ = rᵢ²` (distinct roots), the point
`(x₀ + r₁r₂ + r₁r₃ + r₂r₃, (r₁+r₂)(r₁+r₃)(r₂+r₃))` lies on the curve and doubles to
`(x₀, r₁r₂r₃)`. -/
private theorem halving {A B C e1 e2 e3 r1 r2 r3 : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hC : C = -(e1 * e2 * e3))
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hr2 : e1 + r1 ^ 2 - e2 = r2 ^ 2) (hr3 : e1 + r1 ^ 2 - e3 = r3 ^ 2) :
    ∃ Q : Pt, onE A B C Q ∧ addE A B Q Q = pt (e1 + r1 ^ 2) (r1 * r2 * r3) := by
  obtain rfl : e2 = e1 + r1 ^ 2 - r2 ^ 2 := by linarith
  obtain rfl : e3 = e1 + r1 ^ 2 - r3 ^ 2 := by linarith
  subst hA hB hC
  have hyq : (r1 + r2) * (r1 + r3) * (r2 + r3) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h0
    · apply h12
      rw [show r2 = -r1 by linarith]
      ring
    · apply h13
      rw [show r3 = -r1 by linarith]
      ring
    · apply h23
      rw [show r3 = -r2 by linarith]
      ring
  refine ⟨pt (e1 + r1 ^ 2 + r1 * r2 + r1 * r3 + r2 * r3) ((r1 + r2) * (r1 + r3) * (r2 + r3)),
    ?_, ?_⟩
  · simp only [onE, curve, pt]
    ring
  · rw [addE_tangent_slope _ _ _ _ (r1 + r2 + r3) hyq (by ring), pt_eq]
    constructor <;> ring

/-- Halving with the prescribed ordinate. -/
private theorem halving_signed {A B C e1 e2 e3 x0 y0 r1 r2 r3 : ℚ} (hA : A = -(e1 + e2 + e3))
    (hB : B = e1 * e2 + e1 * e3 + e2 * e3) (hC : C = -(e1 * e2 * e3))
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hr1 : x0 - e1 = r1 ^ 2) (hr2 : x0 - e2 = r2 ^ 2) (hr3 : x0 - e3 = r3 ^ 2)
    (hy : y0 ^ 2 = (x0 - e1) * (x0 - e2) * (x0 - e3)) :
    ∃ Q : Pt, onE A B C Q ∧ addE A B Q Q = pt x0 y0 := by
  have hx0 : x0 = e1 + r1 ^ 2 := by linarith
  have hsq : (r1 * r2 * r3) ^ 2 = y0 ^ 2 := by rw [hy, hr1, hr2, hr3]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · obtain ⟨Q, hQ, h2⟩ := halving (r1 := r1) (r2 := r2) (r3 := r3) hA hB hC h12 h13 h23
      (by linarith) (by linarith)
    exact ⟨Q, hQ, by rw [h2, ← hx0, h]⟩
  · obtain ⟨Q, hQ, h2⟩ := halving (r1 := -r1) (r2 := r2) (r3 := r3) hA hB hC h12 h13 h23
      (by rw [neg_sq]; linarith) (by rw [neg_sq]; linarith)
    refine ⟨Q, hQ, ?_⟩
    rw [h2, neg_sq, ← hx0, pt_eq]
    exact ⟨rfl, by linear_combination -h⟩

/-- The third point of a chord lies on the curve. -/
private theorem chord_on_curve {A B C p q x2 y2 : ℚ} (hpx : p ≠ x2)
    (hP : q ^ 2 = curve A B C p) (hX : y2 ^ 2 = curve A B C x2) :
    ((y2 - q) / (x2 - p) * (p - (((y2 - q) / (x2 - p)) ^ 2 - A - p - x2)) - q) ^ 2 =
      curve A B C (((y2 - q) / (x2 - p)) ^ 2 - A - p - x2) := by
  have hd : x2 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpx)
  unfold curve at hP hX ⊢
  linear_combination (norm := skip)
    ((((y2 - q) / (x2 - p)) ^ 2 - A - p - x2 - p) / (x2 - p)) * hX +
      (-(((y2 - q) / (x2 - p)) ^ 2 - A - p - x2 - x2) / (x2 - p)) * hP
  field_simp
  ring

/-- `P + (R - P) = R`, with `R - P` computed by the chord through `R` and `-P`. -/
private theorem addE_sub_add {A B p q u y : ℚ} (hup : u ≠ p)
    (hx3 : ((-q - y) / (p - u)) ^ 2 - A - u - p ≠ p) :
    addE A B (pt p q) (pt (((-q - y) / (p - u)) ^ 2 - A - u - p)
      ((-q - y) / (p - u) * (u - (((-q - y) / (p - u)) ^ 2 - A - u - p)) - y)) = pt u y := by
  have hd : p - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hup)
  rw [addE_chord_slope _ _ _ _ _ _ (-((-q - y) / (p - u))) (Ne.symm hx3) (by field_simp; ring),
    pt_eq]
  constructor
  · ring
  · field_simp
    ring

/-- `2` is not a rational square. -/
theorem not_isSquare_two : ¬ IsSquare (2 : ℚ) := by
  intro h
  have h' : IsSquare ((2 : ℤ) : ℚ) := by exact_mod_cast h
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp h'
  have h1 : r ≤ 1 := by nlinarith
  have h2 : -1 ≤ r := by nlinarith
  interval_cases r <;> omega

theorem reflectionCoset : ReflectionCoset := by
  intro s k u y hb hE
  refine ⟨fun hm => ?_, fun hc => mark_of_coset hb hc⟩
  obtain ⟨hs, hk, hsk, Sp, Sm⟩ := hb
  obtain ⟨m1, m2, m3⟩ := hm
  have hk2 : 0 < k ^ 2 := by positivity
  have hs1 : s < 1 := by nlinarith
  have hs1' : -1 < s := by nlinarith
  have hA1 : (-1 : ℚ) = -(1 + s + -s) := by ring
  have hB1 : -s ^ 2 = 1 * s + 1 * -s + s * -s := by ring
  have hC1 : s ^ 2 = -(1 * s * -s) := by ring
  have hEc : y ^ 2 = curve (-1) (-s ^ 2) (s ^ 2) u := hE
  have hP0 : (-s) ^ 2 = curve (-1) (-s ^ 2) (s ^ 2) 0 := by unfold curve; ring
  by_cases hu0 : u = 0
  · subst hu0
    have hy : y ^ 2 = s ^ 2 := by rw [hEc]; unfold curve; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl | rfl
    · exact ⟨none, trivial, rfl⟩
    · refine ⟨pt 0 (-s), by simp only [onE, curve, pt]; ring, ?_⟩
      have hy0 : -s ≠ 0 := neg_ne_zero.mpr hs
      rw [addE_tangent_slope _ _ _ _ (s / 2) hy0 (by ring)]
      have hx2 : (0 : ℚ) ≠ (s / 2) ^ 2 - -1 - 0 - 0 := by
        have : 0 < (s / 2) ^ 2 - -1 - 0 - 0 := by
          have := sq_nonneg (s / 2)
          linarith
        exact ne_of_lt this
      rw [addE_chord_slope _ _ _ _ _ _ (-s / 2) hx2 (by ring), pt_eq]
      constructor <;> ring
  · -- the marks exclude the two-torsion abscissas
    have hu1 : u ≠ 1 := by
      rintro rfl
      rcases lt_or_gt_of_ne hs with hneg | hpos
      · apply not_isSquare_neg (x := 1 + 1 / s) _ m3
        have : 1 / s < -1 := by rw [div_lt_iff_of_neg hneg]; linarith
        linarith
      · apply not_isSquare_neg (x := 1 - 1 / s) _ m2
        have : 1 < 1 / s := by rw [lt_div_iff₀ hpos]; linarith
        linarith
    have hus : u ≠ s := by
      rintro rfl
      exact not_isSquare_two (by rwa [div_self hs, show (1 : ℚ) + 1 = 2 by norm_num] at m3)
    have hus' : u ≠ -s := by
      rintro rfl
      exact not_isSquare_two (by
        rwa [neg_div, div_self hs, sub_neg_eq_add, show (1 : ℚ) + 1 = 2 by norm_num] at m2)
    have hu0' : (0 : ℚ) ≠ u := Ne.symm hu0
    -- descent identities on the chord through `R` and `-P₀`
    have k1 := chord_root (e := 1) (Ne.symm hu0') hEc hP0 (by unfold curve; ring)
    have k2 := chord_root (e := s) (Ne.symm hu0') hEc hP0 (by unfold curve; ring)
    have k3 := chord_root (e := -s) (Ne.symm hu0') hEc hP0 (by unfold curve; ring)
    have hon := chord_on_curve (Ne.symm hu0') hEc hP0
    have hu1' : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    have hsu : s - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hus)
    have hsu' : s + u ≠ 0 := fun h0 => hus' (by linarith)
    have s1 : IsSquare ((( -s - y) / (0 - u)) ^ 2 - -1 - u - 0 - 1) := by
      refine sq_of_eq ?_ ((IsSquare.sq ((-s - y) / (0 - u) * (1 - u) + y)).div m1)
      rw [← k1]
      field_simp
      ring
    have s2 : IsSquare (((-s - y) / (0 - u)) ^ 2 - -1 - u - 0 - s) := by
      refine sq_of_eq ?_ ((IsSquare.sq ((-s - y) / (0 - u) * (s - u) + y)).div
        ((IsSquare.sq s).mul m2))
      rw [← k2]
      field_simp
      ring
    have s3 : IsSquare (((-s - y) / (0 - u)) ^ 2 - -1 - u - 0 - -s) := by
      refine sq_of_eq ?_ ((IsSquare.sq ((-s - y) / (0 - u) * (-s - u) + y)).div
        ((IsSquare.sq s).mul m3))
      rw [← k3]
      field_simp
      ring
    have hx3 : ((-s - y) / (0 - u)) ^ 2 - -1 - u - 0 ≠ 0 := by
      intro h0
      rw [h0] at s1
      exact not_isSquare_neg (by norm_num) s1
    obtain ⟨r1, hr1⟩ := s1
    obtain ⟨r2, hr2⟩ := s2
    obtain ⟨r3, hr3⟩ := s3
    obtain ⟨Q, hQ, h2⟩ := halving_signed (y0 := (-s - y) / (0 - u) * (u -
      (((-s - y) / (0 - u)) ^ 2 - -1 - u - 0)) - y) hA1 hB1 hC1
      (by intro h; linarith) (by intro h; linarith) (fun h => hs (by linarith))
      (by rw [hr1]; ring) (by rw [hr2]; ring) (by rw [hr3]; ring)
      (by rw [hon]; unfold curve; ring)
    refine ⟨Q, hQ, ?_⟩
    rw [h2]
    exact addE_sub_add (Ne.symm hu0') hx3

end TorsionSpec
