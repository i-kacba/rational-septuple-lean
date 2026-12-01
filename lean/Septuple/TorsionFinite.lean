import Septuple.TorsionSpec

namespace TorsionSpec

open DiophantineTuple

/- FiniteMinimum by finite certificates. For each `d < 193` (resp. `769`) with `d % 24 = 1`, either
`d` is not squarefree or some prime factor `p` has `¬ splitSupport A p`. For a prime with roots `±ρ`
of the defining condition, the certificate is a non-square `1 ± ρ`, checked by Euler's criterion. -/

theorem nonsq_of_euler {p : ℕ} [Fact p.Prime] {a : ZMod p} (h0 : a ≠ 0) (h1 : a ^ (p / 2) ≠ 1) :
    ¬ IsSquare a := fun h => h1 ((ZMod.euler_criterion p h0).mp h)

theorem not_split_noroot {A : Bool} {p : ℕ}
    (h : ∀ r : ZMod p, ¬ (if A then 3 * r ^ 2 = 4 else r ^ 2 = -4)) : ¬ splitSupport A p := by
  rintro ⟨r, u, v, hr, -, -⟩
  exact h r hr

theorem not_split_of_cert {p : ℕ} [Fact p.Prime] (A : Bool) (ρ : ZMod p)
    (hρ : if A then 3 * ρ ^ 2 = 4 else ρ ^ 2 = -4) (h3 : (3 : ZMod p) ≠ 0)
    (hns : ¬ IsSquare (1 + ρ) ∨ ¬ IsSquare (1 - ρ)) : ¬ splitSupport A p := by
  rintro ⟨r, u, v, hr, hu, hv⟩
  have hr2 : r ^ 2 = ρ ^ 2 := by
    cases A
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr hρ
      rw [hr, hρ]
    · simp only [↓reduceIte] at hr hρ
      have : (3 : ZMod p) * (r ^ 2 - ρ ^ 2) = 0 := by linear_combination hr - hρ
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h3
      · exact sub_eq_zero.mp h
  have : (r - ρ) * (r + ρ) = 0 := by linear_combination hr2
  rcases mul_eq_zero.mp this with h | h
  · have hrρ : r = ρ := sub_eq_zero.mp h
    subst hrρ
    rcases hns with hn | hn
    · exact hn ⟨u, by linear_combination (-1 : ZMod p) * hu⟩
    · exact hn ⟨v, by linear_combination (-1 : ZMod p) * hv⟩
  · have hrρ : r = -ρ := eq_neg_of_add_eq_zero_left h
    subst hrρ
    rcases hns with hn | hn
    · exact hn ⟨v, by linear_combination (-1 : ZMod p) * hv⟩
    · exact hn ⟨u, by linear_combination (-1 : ZMod p) * hu⟩

instance fact_5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance fact_73 : Fact (Nat.Prime 73) := ⟨by norm_num⟩
instance fact_97 : Fact (Nat.Prime 97) := ⟨by norm_num⟩
instance fact_193 : Fact (Nat.Prime 193) := ⟨by norm_num⟩
instance fact_241 : Fact (Nat.Prime 241) := ⟨by norm_num⟩
instance fact_313 : Fact (Nat.Prime 313) := ⟨by norm_num⟩
instance fact_337 : Fact (Nat.Prime 337) := ⟨by norm_num⟩
instance fact_409 : Fact (Nat.Prime 409) := ⟨by norm_num⟩
instance fact_433 : Fact (Nat.Prime 433) := ⟨by norm_num⟩
instance fact_457 : Fact (Nat.Prime 457) := ⟨by norm_num⟩
instance fact_577 : Fact (Nat.Prime 577) := ⟨by norm_num⟩
instance fact_601 : Fact (Nat.Prime 601) := ⟨by norm_num⟩
instance fact_673 : Fact (Nat.Prime 673) := ⟨by norm_num⟩

set_option maxRecDepth 100000 in
theorem ns_true_5 : ¬ splitSupport true 5 :=
  not_split_noroot (by decide)

set_option maxRecDepth 100000 in
theorem ns_true_73 : ¬ splitSupport true 73 :=
  not_split_of_cert true (14 : ZMod 73) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_true_97 : ¬ splitSupport true 97 :=
  not_split_of_cert true (39 : ZMod 97) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_5 : ¬ splitSupport false 5 :=
  not_split_of_cert false (1 : ZMod 5) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_7 : ¬ splitSupport false 7 :=
  not_split_noroot (by decide)

set_option maxRecDepth 100000 in
theorem ns_false_11 : ¬ splitSupport false 11 :=
  not_split_noroot (by decide)

set_option maxRecDepth 100000 in
theorem ns_false_13 : ¬ splitSupport false 13 :=
  not_split_of_cert false (3 : ZMod 13) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_17 : ¬ splitSupport false 17 :=
  not_split_of_cert false (8 : ZMod 17) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_73 : ¬ splitSupport false 73 :=
  not_split_of_cert false (19 : ZMod 73) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_97 : ¬ splitSupport false 97 :=
  not_split_of_cert false (44 : ZMod 97) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_193 : ¬ splitSupport false 193 :=
  not_split_of_cert false (31 : ZMod 193) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_241 : ¬ splitSupport false 241 :=
  not_split_of_cert false (113 : ZMod 241) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_313 : ¬ splitSupport false 313 :=
  not_split_of_cert false (50 : ZMod 313) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_337 : ¬ splitSupport false 337 :=
  not_split_of_cert false (41 : ZMod 337) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_409 : ¬ splitSupport false 409 :=
  not_split_of_cert false (123 : ZMod 409) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_433 : ¬ splitSupport false 433 :=
  not_split_of_cert false (75 : ZMod 433) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_457 : ¬ splitSupport false 457 :=
  not_split_of_cert false (218 : ZMod 457) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_577 : ¬ splitSupport false 577 :=
  not_split_of_cert false (48 : ZMod 577) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_601 : ¬ splitSupport false 601 :=
  not_split_of_cert false (250 : ZMod 601) (by decide) (by decide)
    (Or.inl (nonsq_of_euler (by decide) (by decide)))

set_option maxRecDepth 100000 in
theorem ns_false_673 : ¬ splitSupport false 673 :=
  not_split_of_cert false (116 : ZMod 673) (by decide) (by decide)
    (Or.inr (nonsq_of_euler (by decide) (by decide)))

theorem finiteMinimum : FiniteMinimum := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨h1, hsf, hmod, hp⟩ := hd
    by_contra hlt
    push Not at hlt
    obtain ⟨k, rfl⟩ : ∃ k, d = 24 * k + 1 := ⟨d / 24, by omega⟩
    have hk : k < 8 := by omega
    interval_cases k
    · omega
    · exact absurd (Nat.isUnit_iff.mp (hsf 5 (by norm_num))) (by norm_num)
    · exact absurd (Nat.isUnit_iff.mp (hsf 7 (by norm_num))) (by norm_num)
    · exact ns_true_73 (hp 73 (by norm_num) (by norm_num)).2
    · exact ns_true_97 (hp 97 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 11 (by norm_num))) (by norm_num)
    · exact ns_true_5 (hp 5 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 13 (by norm_num))) (by norm_num)
  · obtain ⟨h1, hsf, hmod, hp⟩ := hd
    by_contra hlt
    push Not at hlt
    obtain ⟨k, rfl⟩ : ∃ k, d = 24 * k + 1 := ⟨d / 24, by omega⟩
    have hk : k < 32 := by omega
    interval_cases k
    · omega
    · exact absurd (Nat.isUnit_iff.mp (hsf 5 (by norm_num))) (by norm_num)
    · exact absurd (Nat.isUnit_iff.mp (hsf 7 (by norm_num))) (by norm_num)
    · exact ns_false_73 (hp 73 (by norm_num) (by norm_num)).2
    · exact ns_false_97 (hp 97 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 11 (by norm_num))) (by norm_num)
    · exact ns_false_5 (hp 5 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 13 (by norm_num))) (by norm_num)
    · exact ns_false_193 (hp 193 (by norm_num) (by norm_num)).2
    · exact ns_false_7 (hp 7 (by norm_num) (by norm_num)).2
    · exact ns_false_241 (hp 241 (by norm_num) (by norm_num)).2
    · exact ns_false_5 (hp 5 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 17 (by norm_num))) (by norm_num)
    · exact ns_false_313 (hp 313 (by norm_num) (by norm_num)).2
    · exact ns_false_337 (hp 337 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 19 (by norm_num))) (by norm_num)
    · exact ns_false_5 (hp 5 (by norm_num) (by norm_num)).2
    · exact ns_false_409 (hp 409 (by norm_num) (by norm_num)).2
    · exact ns_false_433 (hp 433 (by norm_num) (by norm_num)).2
    · exact ns_false_457 (hp 457 (by norm_num) (by norm_num)).2
    · exact ns_false_13 (hp 13 (by norm_num) (by norm_num)).2
    · exact ns_false_5 (hp 5 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 23 (by norm_num))) (by norm_num)
    · exact ns_false_7 (hp 7 (by norm_num) (by norm_num)).2
    · exact ns_false_577 (hp 577 (by norm_num) (by norm_num)).2
    · exact ns_false_601 (hp 601 (by norm_num) (by norm_num)).2
    · exact absurd (Nat.isUnit_iff.mp (hsf 5 (by norm_num))) (by norm_num)
    · exact ns_false_11 (hp 11 (by norm_num) (by norm_num)).2
    · exact ns_false_673 (hp 673 (by norm_num) (by norm_num)).2
    · exact ns_false_17 (hp 17 (by norm_num) (by norm_num)).2
    · exact ns_false_7 (hp 7 (by norm_num) (by norm_num)).2
    · exact ns_false_5 (hp 5 (by norm_num) (by norm_num)).2

end TorsionSpec
