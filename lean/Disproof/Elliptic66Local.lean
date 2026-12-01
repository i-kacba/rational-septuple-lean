import Mathlib

/-! Local obstructions for the 2-isogeny descent on the conductor-66 curve. -/
namespace Elliptic66Local

theorem torsor {A B d C : ℤ} {x y r : ℚ} (hd : d ≠ 0) (hr : r ≠ 0)
    (hB : B = d*C) (hx : x = d*r^2) (hy : y^2=x*(x^2+A*x+B)) :
    ∃ w : ℤ, w^2 = d*r.num^4 + A*r.num^2*(r.den:ℤ)^2+C*(r.den:ℤ)^4 := by
  let T : ℤ := d*r.num^4 + A*r.num^2*(r.den:ℤ)^2+C*(r.den:ℤ)^4
  have hn : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hnum : (r.num:ℚ) = r*r.den := (div_eq_iff hn).mp (Rat.num_div_den r)
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have hs : IsSquare (T:ℚ) := by
    refine ⟨y*(r.den:ℚ)^2/((d:ℚ)*r), ?_⟩
    dsimp [T]; push_cast
    rw [hnum]
    subst x; subst B; push_cast at hy
    field_simp
    linear_combination -hy
  obtain ⟨w, hw⟩ := Rat.isSquare_intCast_iff.mp hs
  exact ⟨w, by simpa [pow_two,T] using hw.symm⟩

private theorem residues16 : ∀ m n w : ZMod 16,
    (w^2=3*m^4-26*m^2*n^2+99*n^4 ∨ w^2=11*m^4-26*m^2*n^2+27*n^4) →
    8*m=0 ∧ 8*n=0 := by decide +kernel

private theorem residues3 : ∀ m n w : ZMod 3,
    (w^2= -m^4+52*m^2*n^2+512*n^4 ∨ w^2=2*m^4+52*m^2*n^2-256*n^4) →
    m=0 ∧ n=0 := by decide +kernel

private theorem primitive16 (r : ℚ) (w : ℤ)
    (hw : w^2=3*r.num^4-26*r.num^2*(r.den:ℤ)^2+99*(r.den:ℤ)^4 ∨
          w^2=11*r.num^4-26*r.num^2*(r.den:ℤ)^2+27*(r.den:ℤ)^4) : False := by
  obtain ⟨u,v,b⟩ := r.isCoprime_num_den.map (Int.castRingHom (ZMod 16))
  simp only [Int.coe_castRingHom,Int.cast_natCast] at b
  obtain ⟨h,k⟩ := residues16 (r.num:ZMod 16) (r.den:ZMod 16) w (by
    rcases hw with a|a
    · left; simpa using congrArg (fun z : ℤ => (z:ZMod 16)) a
    · right; simpa using congrArg (fun z : ℤ => (z:ZMod 16)) a)
  have bad : (8:ZMod 16)=0 := by linear_combination -8*b+u*h+v*k
  exact (by decide : (8:ZMod 16)≠0) bad

private theorem primitive3 (r : ℚ) (w : ℤ)
    (hw : w^2= -r.num^4+52*r.num^2*(r.den:ℤ)^2+512*(r.den:ℤ)^4 ∨
          w^2=2*r.num^4+52*r.num^2*(r.den:ℤ)^2-256*(r.den:ℤ)^4) : False := by
  obtain ⟨u,v,b⟩ := r.isCoprime_num_den.map (Int.castRingHom (ZMod 3))
  simp only [Int.coe_castRingHom,Int.cast_natCast] at b
  obtain ⟨h,k⟩ := residues3 (r.num:ZMod 3) (r.den:ZMod 3) w (by
    rcases hw with a|a
    · left; simpa using congrArg (fun z : ℤ => (z:ZMod 3)) a
    · right; simpa using congrArg (fun z : ℤ => (z:ZMod 3)) a)
  rw [h,k] at b
  norm_num at b

theorem curve_exclusions {x y r : ℚ} (hx : x≠0)
    (hy : y^2=x*(x^2-26*x+297)) : x≠3*r^2 ∧ x≠11*r^2 := by
  constructor <;> intro H <;> have hr : r≠0 := by rintro rfl; simp_all
  · obtain ⟨w,hw⟩ := torsor (y:=y) (d:=3) (C:=99) (A:= -26) (B:=297) (by decide) hr
        (by decide) (by simpa using H) (by push_cast; linarith only [hy])
    exact primitive16 r w (.inl (by linarith only [hw]))
  · obtain ⟨w,hw⟩ := torsor (y:=y) (d:=11) (C:=27) (A:= -26) (B:=297) (by decide) hr
        (by decide) (by simpa using H) (by push_cast; linarith only [hy])
    exact primitive16 r w (.inr (by linarith only [hw]))

theorem dual_exclusions {x y r : ℚ} (hx : x≠0)
    (hy : y^2=x*(x^2+52*x-512)) : x≠ -r^2 ∧ x≠2*r^2 := by
  constructor <;> intro H <;> have hr : r≠0 := by rintro rfl; simp_all
  · obtain ⟨w,hw⟩ := torsor (y:=y) (d:= -1) (C:=512) (A:=52) (B:= -512) (by decide) hr
        (by decide) (by simpa using H) (by push_cast; linarith only [hy])
    exact primitive3 r w (.inl (by linarith only [hw]))
  · obtain ⟨w,hw⟩ := torsor (y:=y) (d:=2) (C:= -256) (A:=52) (B:= -512) (by decide) hr
        (by decide) (by simpa using H) (by push_cast; linarith only [hy])
    exact primitive3 r w (.inr (by linarith only [hw]))

end Elliptic66Local
