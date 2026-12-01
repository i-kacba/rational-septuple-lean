import Septuple.TorsionSpec

namespace TorsionSpec

open DiophantineTuple

/- Midpoint and seven-square-means targets (problem R in label coordinates). Includes a copy of
the Fermat right-triangle descent (Septuple/Fermat.lean), needed for Euler's `x⁴ + y⁴ = 2z²`. -/

/-- If `a b = c²`, `gcd(a, b) = 1` and `a ≥ 0`, then `a` is a square. -/
theorem eq_sq_of_coprime_nonneg {a b c : ℤ} (h : Int.gcd a b = 1) (heq : a * b = c ^ 2)
    (ha : 0 ≤ a) : ∃ d, a = d ^ 2 := by
  obtain ⟨d, hd | hd⟩ := Int.sq_of_gcd_eq_one h heq
  · exact ⟨d, hd⟩
  · exact ⟨0, by nlinarith [sq_nonneg d]⟩

theorem isCoprime_sq_two_of_odd {P : ℤ} (hP : P % 2 = 1) : IsCoprime (P ^ 2) 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, P = 2 * k + 1 := ⟨P / 2, by omega⟩
  exact ⟨1, -(2 * k ^ 2 + 2 * k), by ring⟩

theorem sq_mod_two_of_odd {P : ℤ} (hP : P % 2 = 1) : P ^ 2 % 2 = 1 := by
  rw [sq, Int.mul_emod, hP]
  decide

theorem odd_of_sq_odd {q n : ℤ} (hq : n = q ^ 2) (hn : n % 2 = 1) : q % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one q with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j := ⟨q / 2, by omega⟩
    have : n = 2 * (2 * j ^ 2) := by rw [hq]; ring
    omega
  · exact h

/-- Inner descent step: `(P²)² + (2Q²)² = X²` with `P` odd, `P, Q` coprime and `Q ≠ 0` yields
`u⁴ - v⁴ = P²` with `v ≠ 0` and `u² < X²`. -/
theorem step_odd {P Q X : ℤ} (hX : X ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q) (hP : P % 2 = 1)
    (h : (P ^ 2) ^ 2 + (2 * Q ^ 2) ^ 2 = X ^ 2) :
    ∃ u v : ℤ, v ≠ 0 ∧ u ^ 4 - v ^ 4 = P ^ 2 ∧ u ^ 2 < X ^ 2 := by
  have ht : PythagoreanTriple (P ^ 2) (2 * Q ^ 2) |X| := by
    delta PythagoreanTriple
    have : |X| * |X| = X ^ 2 := by rw [← sq, sq_abs]
    rw [this]
    linear_combination h
  have hg : Int.gcd (P ^ 2) (2 * Q ^ 2) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ((isCoprime_sq_two_of_odd hP).mul_right hcop.pow)
  obtain ⟨r, s, h1, h2, h3, h4, -, h6⟩ :=
    ht.coprime_classification' hg (sq_mod_two_of_odd hP) (abs_pos.mpr hX)
  have hrs : r * s = Q ^ 2 := by linarith
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hr : 0 < r := by
    rcases h6.lt_or_eq with h6 | h6
    · exact h6
    · rw [← h6, zero_mul] at hrs
      linarith
  have hs : 0 < s := by
    by_contra hs
    push Not at hs
    nlinarith
  obtain ⟨u, hu⟩ := eq_sq_of_coprime_nonneg h4 hrs hr.le
  obtain ⟨v, hv⟩ :=
    eq_sq_of_coprime_nonneg (by rwa [Int.gcd_comm]) (by rw [mul_comm]; exact hrs) hs.le
  refine ⟨u, v, ?_, ?_, ?_⟩
  · rintro rfl
    simp at hv
    linarith
  · rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, show v ^ 4 = (v ^ 2) ^ 2 by ring, ← hu, ← hv]
    linarith
  · have hX2 : X ^ 2 = (r ^ 2 + s ^ 2) ^ 2 := by rw [← h3, sq_abs]
    rw [← hu, hX2]
    have e1 : r ≤ r ^ 2 := by nlinarith
    have e2 : 1 ≤ s ^ 2 := by nlinarith
    have e3 : r ^ 2 + s ^ 2 ≤ (r ^ 2 + s ^ 2) ^ 2 := by nlinarith
    linarith

/-- Descent: a nontrivial coprime solution of `x⁴ - y⁴ = z²` yields a nontrivial solution with
smaller `|x|`. -/
theorem descent {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2)
    (hco : IsCoprime x y) :
    ∃ x' y' z' : ℤ, y' ≠ 0 ∧ z' ≠ 0 ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 ∧ x'.natAbs < x.natAbs := by
  have hx : x ≠ 0 := by
    rintro rfl
    have : 0 < y ^ 4 := by positivity
    nlinarith [sq_nonneg z]
  have hx2 : 0 < x ^ 2 := by positivity
  have hcop : IsCoprime (y ^ 2) z := by
    have h1 : IsCoprime (y ^ 2) (x ^ 4 + y ^ 2 * -y ^ 2) :=
      (hco.symm.pow (m := 2) (n := 4)).add_mul_left_right (-y ^ 2)
    rw [show x ^ 4 + y ^ 2 * -y ^ 2 = z ^ 2 by linear_combination h] at h1
    exact (IsCoprime.pow_right_iff (by norm_num)).mp h1
  rcases Int.emod_two_eq_zero_or_one y with hy2 | hy2
  · -- `y` even: use the triple `(z, y², x²)` with `z` odd.
    have hz2 : z % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one z with hz2 | hz2
      · exfalso
        have hu := hcop.isUnit_of_dvd' (x := 2)
          (dvd_pow (Int.dvd_of_emod_eq_zero hy2) (by norm_num)) (Int.dvd_of_emod_eq_zero hz2)
        rcases Int.isUnit_iff.mp hu with h2 | h2 <;> norm_num at h2
      · exact hz2
    have ht : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
      delta PythagoreanTriple
      linear_combination (-1 : ℤ) * h
    obtain ⟨m, n, h1, h2, h3, h4, h5, h6⟩ :=
      ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hcop.symm) hz2 hx2
    obtain ⟨w, rfl⟩ : ∃ w, y = 2 * w := ⟨y / 2, by omega⟩
    have hw : w ≠ 0 := by
      rintro rfl
      simp at hy
    have hw2 : 0 < w ^ 2 := by positivity
    have hmn : m * n = 2 * w ^ 2 := by linarith
    have hcmn : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr h4
    rcases h5 with ⟨hm, hn⟩ | ⟨hm, hn⟩
    · -- `m = 2k` even, `n` odd: `k = p²`, `n = q²`, `x² = 4p⁴ + q⁴`.
      obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hkn : k * n = w ^ 2 := by linarith
      have hck : IsCoprime k n := hcmn.of_mul_left_right
      have hk0 : 0 ≤ k := by omega
      obtain ⟨p, hp⟩ := eq_sq_of_coprime_nonneg (Int.isCoprime_iff_gcd_eq_one.mp hck) hkn hk0
      have hkpos : 0 < k := by
        rcases hk0.lt_or_eq with hk | hk
        · exact hk
        · rw [← hk, zero_mul] at hkn
          linarith
      have hn0 : 0 ≤ n := by nlinarith
      obtain ⟨q, hq⟩ := eq_sq_of_coprime_nonneg
        (Int.isCoprime_iff_gcd_eq_one.mp hck.symm) (by rw [mul_comm]; exact hkn) hn0
      have hq2 : q % 2 = 1 := odd_of_sq_odd hq hn
      have hcpq : IsCoprime q p := by
        have : IsCoprime (p ^ 2) (q ^ 2) := by rw [← hp, ← hq]; exact hck
        exact ((IsCoprime.pow_iff (by norm_num) (by norm_num)).mp this).symm
      have hp0 : p ≠ 0 := by
        rintro rfl
        simp at hp
        linarith
      obtain ⟨u, v, hv, huv, hux⟩ := step_odd hx hp0 hcpq hq2 (by rw [h3, hp, hq]; ring)
      have hq0 : q ≠ 0 := by
        rintro rfl
        simp at hq2
      exact ⟨u, v, q, hv, hq0, huv, Int.natAbs_lt_iff_sq_lt.mpr hux⟩
    · -- `m` odd, `n = 2k` even: `m = p²`, `k = q²`, `x² = p⁴ + 4q⁴`.
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      have hmk : m * k = w ^ 2 := by linarith
      have hcm : IsCoprime m k := hcmn.of_mul_right_right
      obtain ⟨p, hp⟩ := eq_sq_of_coprime_nonneg (Int.isCoprime_iff_gcd_eq_one.mp hcm) hmk h6
      have hmpos : 0 < m := by omega
      have hk0 : 0 ≤ k := by nlinarith
      obtain ⟨q, hq⟩ := eq_sq_of_coprime_nonneg
        (Int.isCoprime_iff_gcd_eq_one.mp hcm.symm) (by rw [mul_comm]; exact hmk) hk0
      have hp2 : p % 2 = 1 := odd_of_sq_odd hp hm
      have hcpq : IsCoprime p q := by
        have : IsCoprime (p ^ 2) (q ^ 2) := by rw [← hp, ← hq]; exact hcm
        exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp this
      have hq0 : q ≠ 0 := by
        rintro rfl
        simp at hq
        rw [hq, mul_zero] at hmk
        linarith
      obtain ⟨u, v, hv, huv, hux⟩ := step_odd hx hq0 hcpq hp2 (by rw [h3, hp, hq])
      have hp0 : p ≠ 0 := by
        rintro rfl
        simp at hp2
      exact ⟨u, v, p, hv, hp0, huv, Int.natAbs_lt_iff_sq_lt.mpr hux⟩
  · -- `y` odd: use the triple `(y², z, x²)`; `(m, n, x y)` is a smaller solution.
    have ht : PythagoreanTriple (y ^ 2) z (x ^ 2) := by
      delta PythagoreanTriple
      linear_combination (-1 : ℤ) * h
    obtain ⟨m, n, h1, h2, h3, -, -, -⟩ :=
      ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hcop) (sq_mod_two_of_odd hy2)
        hx2
    have hn : n ≠ 0 := by
      rintro rfl
      apply hz
      rw [h2]
      ring
    refine ⟨m, n, x * y, hn, mul_ne_zero hx hy, ?_, ?_⟩
    · have : m ^ 4 - n ^ 4 = (m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) := by ring
      rw [this, ← h1, ← h3]
      ring
    · apply Int.natAbs_lt_iff_sq_lt.mpr
      rw [h3]
      have : 0 < n ^ 2 := by positivity
      linarith

/-- Dividing by `gcd(x, y)` gives a coprime nontrivial solution with `|x'| ≤ |x|`. -/
theorem coprime_reduce {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ x' y' z' : ℤ, y' ≠ 0 ∧ z' ≠ 0 ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 ∧ IsCoprime x' y' ∧
      x'.natAbs ≤ x.natAbs := by
  have hg : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_right x hy
  obtain ⟨g, x', y', hg0, hg1, rfl, rfl⟩ := Int.exists_gcd_one' hg
  have hgz : ((g : ℤ) ^ 2) ^ 2 ∣ z ^ 2 := ⟨x' ^ 4 - y' ^ 4, by rw [← h]; ring⟩
  obtain ⟨z', rfl⟩ := (Int.pow_dvd_pow_iff (by norm_num)).mp hgz
  have hg4 : (g : ℤ) ^ 4 ≠ 0 := by positivity
  refine ⟨x', y', z', ?_, ?_, ?_, Int.isCoprime_iff_gcd_eq_one.mpr hg1, ?_⟩
  · rintro rfl
    simp at hy
  · rintro rfl
    simp at hz
  · have : (g : ℤ) ^ 4 * (x' ^ 4 - y' ^ 4) = (g : ℤ) ^ 4 * z' ^ 2 := by linear_combination h
    exact mul_left_cancel₀ hg4 this
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ hg0

/-- **Fermat's right-triangle theorem.** `x⁴ - y⁴ = z²` forces `y = 0` or `z = 0`. -/
theorem fermat_right_triangle {x y z : ℤ} (h : x ^ 4 - y ^ 4 = z ^ 2) : y = 0 ∨ z = 0 := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hy, hz⟩ := hne
  have key : ∀ n : ℕ, ∀ x y z : ℤ, x.natAbs = n → y ≠ 0 → z ≠ 0 →
      x ^ 4 - y ^ 4 = z ^ 2 → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y z hn hy hz h
      obtain ⟨x', y', z', hy', hz', h', hco, hle⟩ := coprime_reduce hy hz h
      obtain ⟨x'', y'', z'', hy'', hz'', h'', hlt⟩ := descent hy' hz' h' hco
      exact ih _ (by omega) x'' y'' z'' rfl hy'' hz'' h''
  exact key _ x y z rfl hy hz h

/-- Euler: `(1 + v⁴)/2` is a rational square only for `v² = 1`. -/
theorem twice_sq_quartic {v : ℚ} (hv : v ≠ 0) (h : IsSquare ((1 + v ^ 4) / 2)) : v ^ 2 = 1 := by
  obtain ⟨p, q, hq, rfl⟩ : ∃ p q : ℤ, (q : ℚ) ≠ 0 ∧ v = p / q :=
    ⟨v.num, v.den, by positivity, by rw [Int.cast_natCast]; exact (Rat.num_div_den v).symm⟩
  obtain ⟨w, hw⟩ := h
  have hN : IsSquare ((2 * (p ^ 4 + q ^ 4) : ℤ) : ℚ) := by
    refine ⟨2 * w * (q : ℚ) ^ 2, ?_⟩
    have e : (1 + ((p : ℚ) / q) ^ 4) / 2 * (2 * (q : ℚ) ^ 2) ^ 2 = 2 * ((p : ℚ) ^ 4 + (q : ℚ) ^ 4) := by
      field_simp
      ring
    push_cast
    rw [← e, hw]
    ring
  obtain ⟨m, hm⟩ := Rat.isSquare_intCast_iff.mp hN
  have hq' : q ≠ 0 := by exact_mod_cast hq
  rcases fermat_right_triangle (x := m) (y := 2 * p * q) (z := 2 * (p ^ 4 - q ^ 4))
    (by linear_combination (-(m * m + 2 * (p ^ 4 + q ^ 4))) * hm) with h0 | h0
  · exfalso
    apply hv
    have hp : p = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · norm_num at h2
        · exact h2
      · exact absurd h1 hq'
    rw [hp]
    simp
  · have h4 : (p : ℚ) ^ 4 = (q : ℚ) ^ 4 := by
      have : (p ^ 4 : ℤ) = q ^ 4 := by linarith
      exact_mod_cast this
    have hv4 : ((p : ℚ) / q) ^ 4 = 1 := by rw [div_pow, h4, div_self (pow_ne_zero 4 hq)]
    have : (((p : ℚ) / q) ^ 2 - 1) * (((p : ℚ) / q) ^ 2 + 1) = 0 := by linear_combination hv4
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 (by positivity)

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

/-- `Y` is a square if `X` and `X / Y` are (and `X ≠ 0`). -/
theorem sq_cancel {X Y : ℚ} (hXY : IsSquare (X / Y)) (hX : IsSquare X) (hX0 : X ≠ 0) :
    IsSquare Y := by
  by_cases hY : Y = 0
  · exact ⟨0, by rw [hY]; ring⟩
  · have : Y = X / (X / Y) := by field_simp
    rw [this]
    exact hX.div hXY

section labels

variable {a : ℚ} (ha : a ≠ 0)
include ha

theorem label_div {t : ℚ} (ht : t ≠ 0) : label a (a / t) = a * (t ^ 2 - 1) / (a ^ 2 + t ^ 2) := by
  have h1 : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  unfold label
  field_simp
  ring

theorem label_sq_eq {t t' : ℚ} (h : label a t = label a t') : t ^ 2 = t' ^ 2 := by
  unfold label at h
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t' ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff (mul_ne_zero ha h1) (mul_ne_zero ha h2)] at h
  have : (a ^ 2 + 1) * a * (t' ^ 2 - t ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 (by positivity)
    · exact absurd h4 ha
  · linarith

theorem g01 : a * (-1 / a) + 1 = 0 := by
  field_simp
  ring

theorem g02 : a * ((a - 1 / a) / 2) + 1 = (1 + a ^ 2) / 2 := by
  field_simp
  ring

theorem g12 : (-1 / a) * ((a - 1 / a) / 2) + 1 = ((1 + a ^ 2) / 2) / a ^ 2 := by
  field_simp
  ring

theorem g_a_x (t : ℚ) : a * label a t + 1 = ((1 + a ^ 2) / 2) / ((1 + t ^ 2) / 2) := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  unfold label
  field_simp
  ring

theorem g_m_x (t : ℚ) :
    (-1 / a) * label a t + 1 = (t / a) ^ 2 * ((1 + a ^ 2) / 2) / ((1 + t ^ 2) / 2) := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  unfold label
  field_simp
  ring

theorem g_h_x (t : ℚ) : (a - 1 / a) / 2 * label a t + 1 =
    ((1 + a ^ 2) / 2) * ((a ^ 2 + t ^ 2) / 2) / (a ^ 2 * ((1 + t ^ 2) / 2)) := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  unfold label
  field_simp
  ring

theorem g_x_x (s t : ℚ) : label a s * label a t + 1 =
    ((1 + a ^ 2) / 2) * ((a ^ 2 + s ^ 2 * t ^ 2) / 2) /
      (a ^ 2 * ((1 + s ^ 2) / 2) * ((1 + t ^ 2) / 2)) := by
  have h1 : 1 + s ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t ^ 2 ≠ 0 := by positivity
  unfold label
  field_simp
  ring

variable {t : ℚ} (ht : t ≠ 0)
include ht

theorem g_a_xd : a * label a (a / t) + 1 = t ^ 2 * ((1 + a ^ 2) / 2) / ((a ^ 2 + t ^ 2) / 2) := by
  have h1 : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  rw [label_div ha ht]
  field_simp
  ring

theorem g_m_xd : (-1 / a) * label a (a / t) + 1 = ((1 + a ^ 2) / 2) / ((a ^ 2 + t ^ 2) / 2) := by
  have h1 : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  rw [label_div ha ht]
  field_simp
  ring

theorem g_h_xd : (a - 1 / a) / 2 * label a (a / t) + 1 =
    ((1 + a ^ 2) / 2) * ((1 + t ^ 2) / 2) / ((a ^ 2 + t ^ 2) / 2) := by
  have h1 : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  rw [label_div ha ht]
  field_simp
  ring

theorem g_x_xd_self : label a t * label a (a / t) + 1 =
    t ^ 2 * ((1 + a ^ 2) / 2) / (((a ^ 2 + t ^ 2) / 2) * ((1 + t ^ 2) / 2)) := by
  have h1 : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t ^ 2 ≠ 0 := by positivity
  rw [label_div ha ht]
  unfold label
  field_simp
  ring

theorem g_x_xd (s : ℚ) : label a s * label a (a / t) + 1 =
    ((1 + a ^ 2) / 2) * ((s ^ 2 + t ^ 2) / 2) / (((a ^ 2 + t ^ 2) / 2) * ((1 + s ^ 2) / 2)) := by
  have h1 : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + s ^ 2 ≠ 0 := by positivity
  rw [label_div ha ht]
  unfold label
  field_simp
  ring

theorem g_xd_x (s : ℚ) : label a (a / t) * label a s + 1 =
    ((1 + a ^ 2) / 2) * ((t ^ 2 + s ^ 2) / 2) / (((a ^ 2 + t ^ 2) / 2) * ((1 + s ^ 2) / 2)) := by
  rw [mul_comm, g_x_xd ha ht s]
  ring

theorem g_xd_xd {s : ℚ} (hs : s ≠ 0) : label a (a / s) * label a (a / t) + 1 =
    ((1 + a ^ 2) / 2) * ((a ^ 2 + s ^ 2 * t ^ 2) / 2) /
      (((a ^ 2 + s ^ 2) / 2) * ((a ^ 2 + t ^ 2) / 2)) := by
  have h1 : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  have h2 : a ^ 2 + s ^ 2 ≠ 0 := by positivity
  rw [label_div ha ht, label_div ha hs]
  field_simp
  ring

end labels

/-- The 21 pair conditions of `[a, -1/a, h, x(u), x(a/u), x(v), x(a/v)]` from the seven means. -/
theorem seven_pairwise {a u v : ℚ} (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (A : IsSquare ((1 + a ^ 2) / 2)) (Bu : IsSquare ((1 + u ^ 2) / 2))
    (Bv : IsSquare ((1 + v ^ 2) / 2)) (Cu : IsSquare ((a ^ 2 + u ^ 2) / 2))
    (Cv : IsSquare ((a ^ 2 + v ^ 2) / 2)) (D : IsSquare ((u ^ 2 + v ^ 2) / 2))
    (M : IsSquare ((a ^ 2 + u ^ 2 * v ^ 2) / 2)) :
    [a, -1 / a, (a - 1 / a) / 2, label a u, label a (a / u), label a v, label a (a / v)].Pairwise
      fun x y => IsSquare (x * y + 1) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  have M' : IsSquare ((a ^ 2 + v ^ 2 * u ^ 2) / 2) := by rwa [mul_comm (v ^ 2)]
  have D' : IsSquare ((v ^ 2 + u ^ 2) / 2) := by rwa [add_comm (v ^ 2)]
  refine ⟨⟨by rw [g01 ha]; exact ⟨0, by ring⟩, by rw [g02 ha]; exact A, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [g_a_x ha]; exact A.div Bu
  · rw [g_a_xd ha hu]; exact ((IsSquare.sq u).mul A).div Cu
  · rw [g_a_x ha]; exact A.div Bv
  · rw [g_a_xd ha hv]; exact ((IsSquare.sq v).mul A).div Cv
  · rw [g12 ha]; exact A.div (IsSquare.sq a)
  · rw [g_m_x ha]; exact ((IsSquare.sq _).mul A).div Bu
  · rw [g_m_xd ha hu]; exact A.div Cu
  · rw [g_m_x ha]; exact ((IsSquare.sq _).mul A).div Bv
  · rw [g_m_xd ha hv]; exact A.div Cv
  · rw [g_h_x ha]; exact (A.mul Cu).div ((IsSquare.sq a).mul Bu)
  · rw [g_h_xd ha hu]; exact (A.mul Bu).div Cu
  · rw [g_h_x ha]; exact (A.mul Cv).div ((IsSquare.sq a).mul Bv)
  · rw [g_h_xd ha hv]; exact (A.mul Bv).div Cv
  · rw [g_x_xd_self ha hu]; exact ((IsSquare.sq u).mul A).div (Cu.mul Bu)
  · rw [g_x_x ha]; exact (A.mul M).div (((IsSquare.sq a).mul Bu).mul Bv)
  · rw [g_x_xd ha hv]; exact (A.mul D).div (Cv.mul Bu)
  · rw [g_xd_x ha hu]; exact (A.mul D).div (Cu.mul Bv)
  · rw [g_xd_xd ha hv hu]; exact (A.mul M).div (Cu.mul Cv)
  · rw [g_x_xd_self ha hv]; exact ((IsSquare.sq v).mul A).div (Cv.mul Bv)

theorem sevenMeans : SevenMeans := by
  intro a u v ha hu hv
  dsimp only
  intro hord
  have ha0 : a ≠ 0 := ha.ne'
  have hu0 : u ≠ 0 := hu.ne'
  have hv0 : v ≠ 0 := hv.ne'
  have hA0 : (1 + a ^ 2) / 2 ≠ 0 := by positivity
  simp only [sqMean, one_pow]
  constructor
  · intro ht
    have hp := pairwise_of_tuple ht.1 hord.1
    simp only [midFive, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      IsEmpty.forall_iff, implies_true] at hp
    obtain ⟨⟨-, p02, p03, -, p05, -⟩, ⟨-, -, p14, -, p16⟩, -, ⟨-, p35, -⟩, ⟨p45, -⟩, -⟩ := hp
    rw [g02 ha0] at p02
    rw [g_a_x ha0] at p03
    rw [g_a_x ha0] at p05
    rw [g_m_xd ha0 hu0] at p14
    rw [g_m_xd ha0 hv0] at p16
    rw [g_x_x ha0] at p35
    rw [g_xd_x ha0 hu0] at p45
    have Bu := sq_cancel p03 p02 hA0
    have Bv := sq_cancel p05 p02 hA0
    have Cu := sq_cancel p14 p02 hA0
    have Cv := sq_cancel p16 p02 hA0
    have hCu0 : (a ^ 2 + u ^ 2) / 2 ≠ 0 := by positivity
    have hBu0 : (1 + u ^ 2) / 2 ≠ 0 := by positivity
    have hBv0 : (1 + v ^ 2) / 2 ≠ 0 := by positivity
    refine ⟨p02, Bu, Bv, Cu, Cv, ?_, ?_⟩
    · refine sq_of_eq ?_ ((p45.mul (Cu.mul Bv)).div p02)
      field_simp
    · refine sq_of_eq ?_ ((p35.mul (((IsSquare.sq a).mul Bu).mul Bv)).div p02)
      field_simp
  · rintro ⟨A, Bu, Bv, Cu, Cv, D, M⟩
    exact tuple_of_pairwise _ hord.1 hord.2 (seven_pairwise ha0 hu0 hv0 A Bu Bv Cu Cv D M)

theorem midpoint : Midpoint := by
  intro a u v ha hu hv ha1 hA hBu hCu'
  dsimp only
  intro hord5
  have ha0 : a ≠ 0 := ha.ne'
  have hu0 : u ≠ 0 := hu.ne'
  have hv0 : v ≠ 0 := hv.ne'
  have hA0 : (1 + a ^ 2) / 2 ≠ 0 := by positivity
  simp only [sqMean, one_pow] at hA hBu hCu' ⊢
  have hCu : IsSquare ((a ^ 2 + u ^ 2) / 2) :=
    sq_of_eq (by field_simp; ring) (hCu'.mul (IsSquare.sq u))
  -- the five
  have p5 : [a, -1 / a, (a - 1 / a) / 2, label a u, label a (a / u)].Pairwise
      fun x y => IsSquare (x * y + 1) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    refine ⟨⟨by rw [g01 ha0]; exact ⟨0, by ring⟩, by rw [g02 ha0]; exact hA, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [g_a_x ha0]; exact hA.div hBu
    · rw [g_a_xd ha0 hu0]; exact ((IsSquare.sq u).mul hA).div hCu
    · rw [g12 ha0]; exact hA.div (IsSquare.sq a)
    · rw [g_m_x ha0]; exact ((IsSquare.sq _).mul hA).div hBu
    · rw [g_m_xd ha0 hu0]; exact hA.div hCu
    · rw [g_h_x ha0]; exact (hA.mul hCu).div ((IsSquare.sq a).mul hBu)
    · rw [g_h_xd ha0 hu0]; exact (hA.mul hBu).div hCu
    · rw [g_x_xd_self ha0 hu0]; exact ((IsSquare.sq u).mul hA).div (hCu.mul hBu)
  refine ⟨tuple_of_pairwise _ hord5.1 hord5.2 p5, fun hord6 => ?_⟩
  -- the sixth entry: Tuple 6 ↔ the four means with `v`
  have six_iff : Tuple 6 (midFive a u ++ [label a v]) ↔
      IsSquare ((v ^ 2 + 1) / 2) ∧ IsSquare ((v ^ 2 + a ^ 2) / 2) ∧ IsSquare ((v ^ 2 + u ^ 2) / 2) ∧
        IsSquare ((v ^ 2 + (a / u) ^ 2) / 2) := by
    constructor
    · intro ht
      have hp := pairwise_of_tuple ht.1 hord6.1
      simp only [midFive, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
        IsEmpty.forall_iff, implies_true] at hp
      obtain ⟨⟨-, -, -, -, p05⟩, ⟨-, -, -, -⟩, ⟨-, -, p25⟩, ⟨-, p35⟩, p45⟩ := hp
      rw [g_a_x ha0] at p05
      rw [g_h_x ha0] at p25
      rw [g_x_x ha0] at p35
      rw [g_xd_x ha0 hu0] at p45
      have Bv := sq_cancel p05 hA hA0
      have hBu0 : (1 + u ^ 2) / 2 ≠ 0 := by positivity
      have hBv0 : (1 + v ^ 2) / 2 ≠ 0 := by positivity
      have hCu0 : (a ^ 2 + u ^ 2) / 2 ≠ 0 := by positivity
      refine ⟨by rwa [add_comm], ?_, ?_, ?_⟩
      · refine sq_of_eq ?_ ((p25.mul ((IsSquare.sq a).mul Bv)).div hA)
        field_simp
        ring
      · refine sq_of_eq ?_ ((p45.mul (hCu.mul Bv)).div hA)
        field_simp
        ring
      · refine sq_of_eq ?_ (((p35.mul (((IsSquare.sq a).mul hBu).mul Bv)).div hA).div
          (IsSquare.sq u))
        field_simp
        ring
    · rintro ⟨Bv, Cv, D, M⟩
      have Bv' : IsSquare ((1 + v ^ 2) / 2) := by rwa [add_comm]
      have Cv' : IsSquare ((a ^ 2 + v ^ 2) / 2) := by rwa [add_comm]
      have D' : IsSquare ((u ^ 2 + v ^ 2) / 2) := by rwa [add_comm]
      have M' : IsSquare ((a ^ 2 + u ^ 2 * v ^ 2) / 2) :=
        sq_of_eq (by field_simp; ring) (M.mul (IsSquare.sq u))
      have p7 := seven_pairwise ha0 hu0 hv0 hA hBu Bv' hCu Cv' D' M'
      refine tuple_of_pairwise _ hord6.1 hord6.2 ?_
      have : midFive a u ++ [label a v] =
          [a, -1 / a, (a - 1 / a) / 2, label a u, label a (a / u), label a v] := rfl
      rw [this]
      exact p7.sublist (List.sublist_append_left
        [a, -1 / a, (a - 1 / a) / 2, label a u, label a (a / u), label a v] [label a (a / v)])
  refine ⟨?_, fun ht6 => ?_⟩
  · rw [six_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, one_pow,
      sqMean]
  · obtain ⟨Bv, Cv, D, M⟩ := six_iff.mp ht6
    have Bv' : IsSquare ((1 + v ^ 2) / 2) := by rwa [add_comm]
    have Cv' : IsSquare ((a ^ 2 + v ^ 2) / 2) := by rwa [add_comm]
    have D' : IsSquare ((u ^ 2 + v ^ 2) / 2) := by rwa [add_comm]
    have M' : IsSquare ((a ^ 2 + u ^ 2 * v ^ 2) / 2) :=
      sq_of_eq (by field_simp; ring) (M.mul (IsSquare.sq u))
    have p7 := seven_pairwise ha0 hu0 hv0 hA hBu Bv' hCu Cv' D' M'
    -- distinctness of the seventh entry
    have hnd6 := hord6.1
    have h06 := hord6.2
    simp only [midFive, List.cons_append, List.nil_append] at hnd6 h06
    have e7 : midFive a u ++ [label a v] ++ [label a (a / v)] =
        [a, -1 / a, (a - 1 / a) / 2, label a u, label a (a / u), label a v, label a (a / v)] := rfl
    rw [e7]
    have hy : label a (a / v) = a * (v ^ 2 - 1) / (a ^ 2 + v ^ 2) := label_div ha0 hv0
    have hav : a ^ 2 + v ^ 2 ≠ 0 := by positivity
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hnd6
    obtain ⟨⟨n01, n02, n03, n04, n05⟩, ⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45⟩ :=
      hnd6
    have hlv0 : label a v ≠ 0 := h06 _ (by simp)
    -- the seventh entry differs from all six and is nonzero
    have d0 : label a (a / v) ≠ a := by
      rw [hy]
      intro h
      rw [div_eq_iff hav] at h
      nlinarith [sq_nonneg a, sq_nonneg v, sq_pos_of_pos ha]
    have d1 : label a (a / v) ≠ -1 / a := by
      rw [hy]
      intro h
      rw [div_eq_div_iff hav ha0] at h
      have : v ^ 2 * (a ^ 2 + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact hv0 (pow_eq_zero_iff (by norm_num) |>.mp h')
      · exact absurd h' (by positivity)
    have d2 : label a (a / v) ≠ (a - 1 / a) / 2 := by
      intro h
      have hva : v = a := by
        rw [hy] at h
        field_simp at h
        have : (v - a) * ((v + a) * (a ^ 2 + 1)) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · exfalso
          have : 0 < (v + a) * (a ^ 2 + 1) := by positivity
          linarith
      apply hlv0
      rw [hva]
      unfold label
      simp
    have d3 : label a (a / v) ≠ label a u := by
      intro h
      have h2 := label_sq_eq ha0 h
      have huv : a / v = u := by
        have hpos : 0 < a / v := by positivity
        nlinarith [h2, sq_nonneg (a / v - u), sq_nonneg (a / v + u)]
      apply n45
      rw [← huv]
      congr 1
      field_simp
    have d4 : label a (a / v) ≠ label a (a / u) := by
      intro h
      have h2 := label_sq_eq ha0 h
      have huv : a / v = a / u := by
        have hpos : 0 < a / v := by positivity
        have hpos' : 0 < a / u := by positivity
        nlinarith [h2, sq_nonneg (a / v - a / u)]
      apply n35
      have : v = u := by
        field_simp at huv
        nlinarith [huv]
      rw [this]
    have d5 : label a (a / v) ≠ label a v := by
      intro h
      have h2 := label_sq_eq ha0 h
      have hav2 : a = v ^ 2 := by
        field_simp at h2
        have : (a - v ^ 2) * (a + v ^ 2) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · exfalso
          have : 0 < a + v ^ 2 := by positivity
          linarith
      apply ha1
      have := twice_sq_quartic hv0 (by rw [show v ^ 4 = a ^ 2 by rw [hav2]; ring]; exact hA)
      rw [hav2, this]
    have d6 : label a (a / v) ≠ 0 := by
      intro h
      apply n25
      have hv1 : v = 1 := by
        rw [hy] at h
        rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hav) with h' | h'
        · exact absurd h' ha0
        · nlinarith [h', hv]
      rw [hv1]
      unfold label
      field_simp
      ring
    refine tuple_of_pairwise _ ?_ ?_ p7
    · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨n01, n02, n03, n04, n05, Ne.symm d0⟩, ⟨n12, n13, n14, n15, Ne.symm d1⟩,
        ⟨n23, n24, n25, Ne.symm d2⟩, ⟨n34, n35, Ne.symm d3⟩, ⟨n45, Ne.symm d4⟩, Ne.symm d5⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact d6 | exact h06 _ (by simp)

end TorsionSpec
