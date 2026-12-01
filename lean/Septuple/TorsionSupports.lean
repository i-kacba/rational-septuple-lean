import Septuple.TorsionSpec

namespace TorsionSpec

open DiophantineTuple

/- DisjointSupports by p-adic valuations. Put z = s² and 1 - z = k². A prime p dividing both
squarefree parts makes v_p(4 - 3z) and v_p(4 + z) odd. If v_p(s) < 0 then v_p(4 + z) = v_p(z) is
even. Otherwise: p = 3 gives v_3(4 - 3z) = v_3(4) = 0; p = 2 gives v_2(4 - 3z) = v_2(1 + 3k²), which
is even (num/den parities: m² + 3n² is odd or 4·odd); p ≥ 5 gives v_p(16) ≥ 1 from
16 = 3(4 + z) + (4 - 3z). -/

theorem sfRep_odd_val {x : ℚ} {d p : ℕ} [hp : Fact p.Prime] (h : sfRep x d) (hpd : p ∣ d) :
    x ≠ 0 ∧ ∃ j : ℤ, padicValRat p x = 2 * j + 1 := by
  obtain ⟨hd0, hsf, r, hr, rfl⟩ := h
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  refine ⟨mul_ne_zero hd (pow_ne_zero 2 hr), padicValRat p r, ?_⟩
  rw [padicValRat.mul hd (pow_ne_zero 2 hr), padicValRat.pow, padicValRat.of_nat,
    ← Nat.factorization_def d hp.out, Nat.factorization_eq_one_of_squarefree hsf hp.out hpd]
  push_cast
  ring

theorem not_two_dvd_of_odd {x w : ℤ} (h : x = 2 * w + 1) : ¬ ((2 : ℕ) : ℤ) ∣ x := by
  rintro ⟨c, hc⟩
  push_cast at hc
  omega

theorem val2_even (n : ℤ) (m : ℕ) (hcop : n.natAbs.Coprime m) :
    ∃ u : ℕ, padicValInt 2 ((m : ℤ) ^ 2 + 3 * n ^ 2) = 2 * u := by
  rcases Int.even_or_odd (m : ℤ) with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Int.even_or_odd n with ⟨b, hb⟩ | ⟨b, hb⟩
  · exfalso
    have h1 : 2 ∣ n.natAbs := Int.ofNat_dvd_left.mp ⟨b, by rw [hb]; push_cast; ring⟩
    have h2 : 2 ∣ m := Int.natCast_dvd_natCast.mp ⟨a, by rw [ha]; push_cast; ring⟩
    have := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one] at this
    omega
  · exact ⟨0, padicValInt.eq_zero_of_not_dvd
      (not_two_dvd_of_odd (w := 2 * a ^ 2 + 6 * b ^ 2 + 6 * b + 1) (by rw [ha, hb]; ring))⟩
  · exact ⟨0, padicValInt.eq_zero_of_not_dvd
      (not_two_dvd_of_odd (w := 2 * a ^ 2 + 2 * a + 6 * b ^ 2) (by rw [ha, hb]; ring))⟩
  · obtain ⟨i, hi⟩ := Int.even_mul_succ_self a
    obtain ⟨j, hj⟩ := Int.even_mul_succ_self b
    have hq : (m : ℤ) ^ 2 + 3 * n ^ 2 = 4 * (2 * (i + 3 * j) + 1) := by
      rw [ha, hb]; linear_combination 4 * hi + 12 * hj
    have h4 : padicValInt 2 4 = 2 := by
      rw [show (4 : ℤ) = ((2 ^ 2 : ℕ) : ℤ) by norm_num, padicValInt.of_nat, padicValNat.prime_pow]
    refine ⟨1, ?_⟩
    rw [hq, padicValInt.mul (by norm_num) (by omega),
      padicValInt.eq_zero_of_not_dvd (not_two_dvd_of_odd rfl), h4]

theorem val2_one_add_three_sq (k : ℚ) : ∃ t : ℤ, padicValRat 2 (1 + 3 * k ^ 2) = 2 * t := by
  obtain ⟨n, m, hm, hcop, rfl⟩ : ∃ n : ℤ, ∃ m : ℕ, 0 < m ∧ n.natAbs.Coprime m ∧ k = n / m :=
    ⟨k.num, k.den, k.pos, k.reduced, (Rat.num_div_den k).symm⟩
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hN0 : (m : ℤ) ^ 2 + 3 * n ^ 2 ≠ 0 := by
    have : (0 : ℤ) < m := by exact_mod_cast hm
    exact ne_of_gt (by nlinarith [pow_pos this 2, sq_nonneg n])
  have hN : (1 + 3 * ((n : ℚ) / m) ^ 2) = (((m : ℤ) ^ 2 + 3 * n ^ 2 : ℤ) : ℚ) / (m : ℚ) ^ 2 := by
    push_cast
    field_simp
  obtain ⟨u, hu⟩ := val2_even n m hcop
  refine ⟨u - padicValRat 2 m, ?_⟩
  rw [hN, padicValRat.div (by exact_mod_cast hN0) (pow_ne_zero 2 hm'), padicValRat.of_int, hu,
    padicValRat.pow]
  push_cast
  ring

theorem disjointSupports : DisjointSupports := by
  intro m d e hb hd he
  obtain ⟨hs0, -, hsk, -, -⟩ := hb
  set s := sm m with hsdef
  set k := km m with hkdef
  clear_value s k
  refine Nat.coprime_of_dvd fun p hp hpd hpe => ?_
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hx0, j, hj⟩ := sfRep_odd_val hd hpd
  obtain ⟨hy0, j', hj'⟩ := sfRep_odd_val he hpe
  have hz0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hz : padicValRat p (s ^ 2) = 2 * padicValRat p s := by
    rw [padicValRat.pow]; push_cast; ring
  have h4 : 0 ≤ padicValRat p 4 := by
    rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    positivity
  have hA : (4 : ℚ) - 3 * s ^ 2 = 4 + -3 * s ^ 2 := by ring
  by_cases hneg : padicValRat p s < 0
  · have hv := padicValRat.add_eq_of_lt (p := p) (q := s ^ 2) (r := 4) (by rwa [add_comm]) hz0
      (by norm_num) (by rw [hz]; omega)
    rw [add_comm] at hv
    rw [hv, hz] at hj'
    omega
  push Not at hneg
  rcases (show p = 2 ∨ p = 3 ∨ (p ≠ 2 ∧ p ≠ 3) by omega) with rfl | rfl | ⟨hp2, hp3⟩
  · have h13 : (4 : ℚ) - 3 * s ^ 2 = 1 + 3 * k ^ 2 := by linear_combination (-3) * hsk
    rw [h13] at hj
    obtain ⟨t, ht⟩ := val2_one_add_three_sq k
    omega
  · have h43 : padicValRat 3 4 = 0 := by
      rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
      rfl
    have h33 : padicValRat 3 3 = 1 := by
      have := padicValRat.self (p := 3) (by norm_num)
      exact_mod_cast this
    have hv := padicValRat.add_eq_of_lt (p := 3) (q := 4) (r := -3 * s ^ 2)
      (by rw [← hA]; exact hx0) (by norm_num) (mul_ne_zero (by norm_num) hz0)
      (by rw [h43, padicValRat.mul (by norm_num) hz0, padicValRat.neg, h33, hz]; omega)
    rw [← hA, h43] at hv
    rw [hv] at hj
    omega
  · have hn2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have h4' : padicValRat p 4 = 0 := by
      rw [show (4 : ℚ) = ((2 ^ 2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (fun h => hn2 (hp.dvd_of_dvd_pow h))]
      rfl
    have h16 : padicValRat p 16 = 0 := by
      rw [show (16 : ℚ) = ((2 ^ 4 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (fun h => hn2 (hp.dvd_of_dvd_pow h))]
      rfl
    have h3 : padicValRat p 3 = 0 := by
      rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd
          (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))]
      rfl
    have hz' : 0 ≤ padicValRat p (-3 * s ^ 2) := by
      rw [padicValRat.mul (by norm_num) hz0, padicValRat.neg, h3, hz]; omega
    have hA' := padicValRat.min_le_padicValRat_add (p := p) (q := 4) (r := -3 * s ^ 2)
      (by rw [← hA]; exact hx0)
    rw [← hA] at hA'
    have hB' := padicValRat.min_le_padicValRat_add (p := p) (q := 4) (r := s ^ 2) hy0
    have hsum : (16 : ℚ) = 3 * (4 + s ^ 2) + (4 - 3 * s ^ 2) := by ring
    have hC := padicValRat.min_le_padicValRat_add (p := p) (q := 3 * (4 + s ^ 2))
      (r := 4 - 3 * s ^ 2) (by rw [← hsum]; norm_num)
    rw [← hsum, h16, padicValRat.mul (by norm_num) hy0, h3] at hC
    rw [min_le_iff] at hA' hB' hC
    omega

end TorsionSpec
