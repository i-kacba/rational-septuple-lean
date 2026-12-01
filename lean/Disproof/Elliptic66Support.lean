import Mathlib

/-! Primitive numerator and denominator of a point on a rational 2-isogeny model. -/
namespace Elliptic66Support

/-- The denominator is a square. The squarefree part of the absolute numerator
divides the integral coefficient of x; these are actual reduced coordinates. -/
theorem support {x y : ℚ} {A B : ℤ} (hx : x≠0) (hy : y^2=x*(x^2+A*x+B)) :
    ∃ d m n : ℕ, 0 < d ∧ 0 < m ∧ 0 < n ∧ x.num.natAbs=m^2*d ∧ x.den=n^2 ∧
      Squarefree d ∧ d ∣ B.natAbs ∧ IsSquare (x.num*(x.num^2+A*x.num*(x.den:ℤ)+B*(x.den:ℤ)^2)) := by
  let a := x.num
  let b : ℤ := x.den
  let k := a^2+A*a*b+B*b^2
  have hb : 0 < b := by dsimp [b]; exact_mod_cast x.den_pos
  have hbq : (b:ℚ)≠0 := by exact_mod_cast hb.ne'
  have ha : a≠0 := by intro H; apply hx; rw [← x.num_div_den]; change (a:ℚ)/b=0; simp [H]
  have red : IsCoprime a b := x.isCoprime_num_den
  have ab : x=(a:ℚ)/b := x.num_div_den.symm
  have eq : y*y=((a*k:ℤ):ℚ)/(b^3:ℤ) := by
    rw [ab] at hy
    dsimp [k]; push_cast
    field_simp [hbq] at hy ⊢
    linear_combination hy
  have red' : IsCoprime (a*k) (b^3) := by
    apply IsCoprime.pow_right
    apply red.mul_left
    obtain ⟨i,j,H⟩ := red.pow_left (m:=2)
    exact ⟨i,j-i*(A*a+B*b),by dsimp [k]; linear_combination H⟩
  have cop : Nat.Coprime (a*k).natAbs (b^3).natAbs := Int.isCoprime_iff_gcd_eq_one.mp red'
  have hbp : 0 < b^3 := pow_pos hb _
  obtain ⟨hnum,hden⟩ := Rat.isSquare_iff.mp (show IsSquare (((a*k:ℤ):ℚ)/(b^3:ℤ)) from ⟨y, eq.symm⟩)
  rw [Rat.num_div_eq_of_coprime hbp cop] at hnum
  obtain ⟨e,he⟩ := hden
  have den3 := Rat.den_div_eq_of_coprime hbp cop
  rw [he] at den3
  have sqden : IsSquare (x.den:ℚ) := by
    refine ⟨(e:ℚ)/b, ?_⟩
    change (b:ℚ)=_
    field_simp [hbq]
    have h : (e:ℚ)*(e:ℚ)=(b:ℚ)^3 := by exact_mod_cast den3
    linear_combination -h
  obtain ⟨n,hn⟩ := Rat.isSquare_natCast_iff.mp sqden
  obtain ⟨d,m,hd,hm,hmd,hs⟩ := Nat.sq_mul_squarefree_of_pos
    (Nat.pos_of_ne_zero (fun h => ha (Int.natAbs_eq_zero.mp h)))
  have hdvd : d ∣ a.natAbs := ⟨m^2,by rw [← hmd,mul_comm]⟩
  obtain ⟨z,hz⟩ := hnum
  have zn := congrArg Int.natAbs hz
  simp only [Int.natAbs_mul] at zn
  have rs : IsSquare ((d*k.natAbs : ℕ):ℚ) := by
    refine ⟨(z.natAbs:ℚ)/m, ?_⟩
    push_cast
    field_simp
    rw [← hmd] at zn
    exact_mod_cast (show d*k.natAbs*m^2=z.natAbs^2 by nlinarith only [zn])
  obtain ⟨t,ht⟩ := Rat.isSquare_natCast_iff.mp rs
  have dt : d ∣ t := hs.isRadical 2 t ⟨k.natAbs,by simpa [pow_two] using ht.symm⟩
  obtain ⟨v,hv⟩ := dt
  have dk : d ∣ k.natAbs := ⟨v^2,by
    subst t
    apply Nat.eq_of_mul_eq_mul_left hd
    calc d*k.natAbs = _ := ht
         _ = _ := by ring⟩
  have dz : (d:ℤ) ∣ a := Int.natAbs_dvd_natAbs.mp (by simpa using hdvd)
  have dzk : (d:ℤ) ∣ k := Int.natAbs_dvd_natAbs.mp (by simpa using dk)
  have dzB : (d:ℤ) ∣ B := by
    apply ((red.of_isCoprime_of_dvd_left dz).pow_right (n:=2)).dvd_of_dvd_mul_right
    obtain ⟨c,hc⟩ := dz
    obtain ⟨l,hl⟩ := dzk
    use l-c*(a+A*b)
    dsimp [k] at hl
    linear_combination hl-(a+A*b)*hc
  refine ⟨d,m,n,hd,hm,?_,hmd.symm,by simpa [pow_two] using hn,hs,?_,z,hz⟩
  · have := x.den_pos; by_contra! h; have : n=0 := by omega
    simp_all
  · simpa using Int.natAbs_dvd_natAbs.mpr dzB

end Elliptic66Support
