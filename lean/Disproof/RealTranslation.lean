import Mathlib

/-! Quadratic descent on entries i*r, and the real test at a half of a shift.
The Laurent-series calculation uses the anti-invariant local parameter at a fixed point. -/
namespace RealTranslation
open HahnSeries

abbrev AdjoinI (K : Type*) [Field K] := QuadraticAlgebra K (-1) 0

def imaginary {K : Type*} [Field K] (r : K) : AdjoinI K := ⟨0,r⟩

theorem square_over_i {K : Type*} [Field K] [CharZero K] (d : K) :
    IsSquare (⟨d,0⟩ : AdjoinI K) ↔ IsSquare d ∨ IsSquare (-d) := by
  constructor
  · rintro ⟨⟨u,v⟩,e⟩
    have re := congrArg QuadraticAlgebra.re e
    have im := congrArg QuadraticAlgebra.im e
    simp at re im
    have h : u*v=0 := by linear_combination -(1/2:K)*im
    rcases mul_eq_zero.mp h with rfl|rfl
    · exact Or.inr ⟨v,by linear_combination -re⟩
    · exact Or.inl ⟨u,by linear_combination re⟩
  · rintro (⟨u,e⟩|⟨u,e⟩)
    · exact ⟨⟨u,0⟩,by ext <;> simp [e]⟩
    · exact ⟨⟨0,u⟩,by ext <;> simp <;> linear_combination -e⟩

theorem imaginary_edge {K : Type*} [Field K] [CharZero K] (r s : K) :
    IsSquare (1+imaginary r * imaginary s) ↔ IsSquare (1-r*s) ∨ IsSquare (-(1-r*s)) := by
  have eq : 1+imaginary r * imaginary s = (⟨1-r*s,0⟩ : AdjoinI K) := by
    ext
    · change 1 + (0*0 + (-1:K)*r*s) = 1-r*s; ring
    · change (0:K) + (0*s+r*0+0*r*s) = 0; ring
  rw [eq,square_over_i]

/-- After negating entries in the descent datum (x=i*r), the two base equations
of the order-four translation chart have coefficients in the ground field.
The root signs on the edges are governed separately by imaginary_edge. -/
theorem orbit_chart_twist {K : Type*} [Field K] (a b c ε : K) :
    let i := imaginary (1:K)
    let A := imaginary a
    let B := imaginary b
    let C := imaginary c
    let E : AdjoinI K := ⟨ε,0⟩
    (C*(1+A*B)=A+B+2*i*A*B ∧ (1+A*B)^2=E*A*B*(1+i*A)*(1+i*B)) ↔
      c*(1-a*b)=a+b-2*a*b ∧ (1-a*b)^2= -ε*a*b*(1-a)*(1-b) := by
  dsimp only
  simp only [QuadraticAlgebra.ext_iff, imaginary, pow_two, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    show (1 : AdjoinI K)=⟨1,0⟩ by rfl, show (2 : AdjoinI K)=⟨2,0⟩ by rfl]
  ring_nf
  simp

theorem no_real_base {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b c : K} (ha : a≠0) (hb : b≠0) :
    (c*(1+a*b)-a-b)^2 + (2*a*b)^2 ≠ 0 := by
  have pos := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:K)≠0) ha) hb)
  linarith only [sq_nonneg (c*(1+a*b)-a-b),pos]

theorem finite_real_half {G K : Type*} [AddCommGroup G] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (h : G → Option K) {c S R : G} {a : K}
    (symm : ∀ P, h (c-P)=h P) (half : R+R=c-S) (finite : h R=some a) :
    h (R+S)=some a ∧ 0 < 1+a*a := by
  have e : R+S=c-R := by rw [eq_sub_iff_add_eq] at half ⊢; rw [← half]; abel
  exact ⟨e ▸ (symm R).trans finite,by nlinarith only [sq_nonneg a]⟩

section Germ
variable {K : Type*} [Field K] {f g : LaurentSeries K}

private theorem lower_order (hf : f ≠ 0) (hg : g ≠ 0) (h : f.order+g.order<0) :
    (f*g).orderTop < (1:LaurentSeries K).orderTop := by
  rw [← order_eq_orderTop_of_ne_zero (mul_ne_zero hf hg),order_mul hf hg,orderTop_one]
  exact_mod_cast h

/-- At every place of a function field with a Laurent expansion, an edge
whose product has a pole must have even total pole order. -/
theorem pole_parity (hf : f ≠ 0) (hg : g ≠ 0) (h : f.order+g.order<0)
    (edge : IsSquare (1+f*g)) : Even (f.order+g.order) := by
  have o := orderTop_add_eq_right (lower_order hf hg h)
  obtain ⟨w,hw⟩ := edge
  have hfg := mul_ne_zero hf hg
  have hw' : w ≠ 0 := by
    intro e; rw [hw,e,zero_mul] at o
    exact hfg (orderTop_eq_top.mp (by simpa using o.symm))
  rw [hw,← order_eq_orderTop_of_ne_zero (mul_ne_zero hw' hw'),
      ← order_eq_orderTop_of_ne_zero hfg,order_mul hw' hw',order_mul hf hg] at o
  exact ⟨w.order, (WithTop.coe_eq_coe.mp o).symm⟩

/-- In a uniformizer reversed by the involution, the second factor has
coefficients (-1)^j times those of the first factor. -/
theorem reflected_pole (hf : f ≠ 0) (pole : f.order<0)
    (refl : ∀ j : ℤ, g.coeff j=(-1:K)^j*f.coeff j) :
    (1+f*g).leadingCoeff=(-1:K)^f.order*f.leadingCoeff^2 := by
  have nz (j : ℤ) : g.coeff j ≠ 0 ↔ f.coeff j ≠ 0 := by rw [refl]; simp [zpow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0))]
  have hg : g ≠ 0 := ne_zero_of_coeff_ne_zero ((nz _).mpr (coeff_order_eq_zero.not.mpr hf))
  have ord : g.order=f.order := le_antisymm
    (order_le_of_coeff_ne_zero ((nz _).mpr (coeff_order_eq_zero.not.mpr hf)))
    (order_le_of_coeff_ne_zero ((nz _).mp (coeff_order_eq_zero.not.mpr hg)))
  rw [leadingCoeff_add_eq_right (lower_order hf hg (by omega)),leadingCoeff_mul,
    leadingCoeff_eq (x:=g),ord,refl,← leadingCoeff_eq]
  ring

theorem odd_reflected_pole {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {u v : LaurentSeries R} (hu : u ≠ 0) (pole : u.order<0) (odd : Odd u.order)
    (refl : ∀ j : ℤ, v.coeff j=(-1:R)^j*u.coeff j) : ¬ IsSquare (1+u*v) := by
  rintro ⟨w,e⟩
  have h := reflected_pole hu pole refl
  rw [e,leadingCoeff_mul,odd.neg_one_zpow] at h
  nlinarith only [h, sq_nonneg w.leadingCoeff, sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hu)]

/-- A translated family containing h, with an odd pole P, must place each
P+d in the zero/pole support of h. Germs are written in translated parameters. -/
theorem orbit_bound_at_odd_pole {G : Type*} [AddCommGroup G]
    (h : G → LaurentSeries K) (P : G) (D support : Finset G)
    (nonzero : ∀ Q, h Q ≠ 0) (pole : (h P).order < 0) (odd : Odd (h P).order)
    (covers : ∀ Q, (h Q).order ≠ 0 → Q ∈ support)
    (edges : ∀ d ∈ D, d ≠ 0 → IsSquare (1+h P*h (P+d))) :
    D.card ≤ support.card := by
  apply Finset.card_le_card_of_injOn (fun d => P+d)
  · intro d hd
    apply covers
    intro unit
    change (h (P+d)).order = 0 at unit
    by_cases zero : d=0
    · subst d; simp at unit; omega
    have even := pole_parity (nonzero P) (nonzero (P+d)) (by rw [unit,add_zero]; exact pole) (edges d hd zero)
    rw [unit,add_zero] at even
    exact (Int.not_even_iff_odd.mpr odd) even
  · intro x _ y _ e; exact add_left_cancel e

theorem even_reflected_pole {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {u v : LaurentSeries R} (hu : u ≠ 0) (pole : u.order<0) (even : Even u.order)
    (refl : ∀ j : ℤ, v.coeff j=(-1:R)^j*u.coeff j) : ¬ IsSquare (-(1+u*v)) := by
  rintro ⟨w,e⟩
  have h := reflected_pole hu pole refl
  have le := congrArg HahnSeries.leadingCoeff e
  rw [leadingCoeff_neg,h,even.neg_one_zpow,leadingCoeff_mul] at le
  nlinarith only [le, sq_nonneg w.leadingCoeff, sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hu)]

end Germ
/-- A unique constant anchor can only be permuted into itself. Global entry
negation allows both signs. Independent edge-root signs do not move the anchor. -/
theorem signed_anchor {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L] {a : L}
    (descent : ∀ σ : L ≃ₐ[ℚ] L, σ a=a ∨ σ a= -a) :
    ∃ r : ℚ, algebraMap ℚ L r=a^2 := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  rw [map_pow]
  rcases descent σ with e|e <;> rw [e] <;> ring

private def cubic {L : Type*} [CommRing L] (b c : ℤ) (n d : L) :=
  n^3-b*n^2*d-c*n*d^2-64*d^3

private theorem modular_nonroot (b c : ℤ) (p : ℕ) [NeZero p] (hp : ¬ p ∣ 1)
    (test : ∀ n d : ZMod p, cubic b c n d=0 → n=0 ∧ d=0)
    (q : ℚ) : cubic b c q 1 ≠ 0 := by
  intro h
  have clear (n d : ℚ) (hd : d≠0) : cubic b c n d=d^3*cubic b c (n/d) 1 := by
    unfold cubic; field_simp
  have eq := clear (q.num:ℚ) q.den (by positivity)
  rw [Rat.num_div_den,h,mul_zero] at eq
  have z : cubic b c q.num (q.den:ℤ)=0 := by unfold cubic at eq ⊢; exact_mod_cast eq
  have modp : cubic b c (q.num:ZMod p) (q.den:ZMod p)=0 := by
    simpa [cubic] using congrArg (Int.castRingHom (ZMod p)) z
  obtain ⟨hn,hd⟩ := test _ _ modp
  have e := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hn))
    ((ZMod.natCast_eq_zero_iff ..).mp hd)
  rw [q.reduced.gcd_eq_one] at e
  exact hp e

/-- Neither individual row-E component of rStation 93 admits descent to Q
by signed entry permutation and edge-root signs. The only imported component
data are the equations satisfied by the square of its unique constant anchor. -/
theorem row_E_no_signed_descent {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L] {a : L}
    (chart : (a^2)^3-24*(a^2)^2-80*a^2-64=0 ∨ (a^2)^3-8*(a^2)^2-48*a^2-64=0) :
    ¬ ∀ σ : L ≃ₐ[ℚ] L, σ a=a ∨ σ a= -a := by
  intro h
  obtain ⟨r,er⟩ := signed_anchor h
  rw [← er] at chart
  have from_rat (b c : ℤ) (e : cubic b c (algebraMap ℚ L r) 1=0) : cubic b c r 1=0 := by
    apply (algebraMap ℚ L).injective
    simpa only [cubic,map_sub,map_mul,map_pow,map_one,map_ofNat,map_intCast,map_zero] using e
  rcases chart with e|e
  · apply modular_nonroot 24 80 5 (by decide) (by decide +kernel) r
    exact from_rat _ _ (by simpa [cubic] using e)
  · apply modular_nonroot 8 48 3 (by decide) (by decide +kernel) r
    exact from_rat _ _ (by simpa [cubic] using e)

end RealTranslation
