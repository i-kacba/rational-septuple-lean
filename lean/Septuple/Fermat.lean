import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-!
# Fermat's right-triangle theorem and the fixed point of a strong reflection

* `fermat_right_triangle`: `x⁴ - y⁴ = z²` in integers forces `y = 0` or `z = 0` (Fermat: no
  right triangle with square area). Mathlib only has `not_fermat_42` (`a⁴ + b⁴ ≠ c²`, a
  different, non-isogenous curve), so the descent is done here with Mathlib's classification of
  primitive Pythagorean triples.
* `no_rat_one_add_one_sub_sq`: no nonzero rational `f` has both `1 + f²` and `1 - f²` square.
* `fixed_point_not_strong_anchor` (refl agent, "any sixth extension of the midpoint family
  closes to seven"): for `τ = 2f/(1 - f²)` with `1 + f²` square, the fixed point `f` of the
  reflection `ι_τ` is compatible with `τ` (`τ f + 1` square) only when `f = 0`.
-/

namespace Septuple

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

/-- `2` is not a rational square. -/
theorem not_isSquare_two : ¬ IsSquare (2 : ℚ) := by
  intro h
  have h' : IsSquare ((2 : ℤ) : ℚ) := by exact_mod_cast h
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp h'
  have h1 : r ≤ 1 := by nlinarith
  have h2 : -1 ≤ r := by nlinarith
  interval_cases r <;> omega

/-- No nonzero rational `f` has both `1 + f²` and `1 - f²` square. -/
theorem no_rat_one_add_one_sub_sq {f : ℚ} (h1 : IsSquare (1 + f ^ 2))
    (h2 : IsSquare (1 - f ^ 2)) : f = 0 := by
  obtain ⟨p, q, hq, rfl⟩ : ∃ p q : ℤ, (q : ℚ) ≠ 0 ∧ f = p / q :=
    ⟨f.num, f.den, by positivity, by rw [Int.cast_natCast]; exact (Rat.num_div_den f).symm⟩
  have h3 : IsSquare (1 - ((p : ℚ) / q) ^ 4) := by
    have := h1.mul h2
    rwa [show (1 + ((p : ℚ) / q) ^ 2) * (1 - ((p : ℚ) / q) ^ 2) = 1 - ((p : ℚ) / q) ^ 4 by ring]
      at this
  have h4 : IsSquare ((q ^ 4 - p ^ 4 : ℤ) : ℚ) := by
    have : ((q ^ 4 - p ^ 4 : ℤ) : ℚ) = (1 - ((p : ℚ) / q) ^ 4) * ((q : ℚ) ^ 2) ^ 2 := by
      push_cast
      field_simp
    rw [this]
    exact h3.mul (IsSquare.sq _)
  obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp h4
  rcases fermat_right_triangle (x := q) (y := p) (z := z) (by rw [hz]; ring) with hp | hz0
  · rw [hp]
    simp
  · exfalso
    have h5 : (q : ℚ) ^ 4 = (p : ℚ) ^ 4 := by
      have : (q ^ 4 - p ^ 4 : ℤ) = 0 := by rw [hz, hz0]; ring
      have h6 : ((q ^ 4 - p ^ 4 : ℤ) : ℚ) = 0 := by rw [this]; simp
      push_cast at h6
      linarith
    have hf4 : ((p : ℚ) / q) ^ 4 = 1 := by
      rw [div_pow, ← h5, div_self (pow_ne_zero 4 hq)]
    have hf2 : ((p : ℚ) / q) ^ 2 = 1 := by
      nlinarith [sq_nonneg (((p : ℚ) / q) ^ 2 - 1), sq_nonneg ((p : ℚ) / q)]
    rw [hf2, show (1 : ℚ) + 1 = 2 by norm_num] at h1
    exact not_isSquare_two h1

/-- **Fixed point of a strong reflection** (refl agent). For `τ = 2f/(1 - f²)` with `1 + f²` a
square, the fixed point `f` of `ι_τ` is compatible with `τ` only if `f = 0`. -/
theorem fixed_point_not_strong_anchor {f : ℚ} (hf1 : f ^ 2 ≠ 1) (hstrong : IsSquare (1 + f ^ 2))
    (h : IsSquare (2 * f / (1 - f ^ 2) * f + 1)) : f = 0 := by
  have hd : 1 - f ^ 2 ≠ 0 := by
    intro h0
    apply hf1
    linarith
  have hn : 1 + f ^ 2 ≠ 0 := by positivity
  have e0 : 2 * f / (1 - f ^ 2) * f + 1 = (1 + f ^ 2) / (1 - f ^ 2) := by
    field_simp
    ring
  have e : 1 - f ^ 2 = (1 + f ^ 2) / (2 * f / (1 - f ^ 2) * f + 1) := by
    rw [e0, div_div_eq_mul_div, mul_div_cancel_left₀ _ hn]
  exact no_rat_one_add_one_sub_sq hstrong (by rw [e]; exact hstrong.div h)

end Septuple
