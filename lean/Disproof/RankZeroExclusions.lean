import Disproof.RankZeroModels
import Disproof.FourMarkTorsion6
import Disproof.MirrorSpokes
import Disproof.MirrorCompact

/-! Arithmetic certificates for the ordinary Piezas chart and two mirror charts. -/
namespace RankZeroExclusions
open DescentIsogeny

private theorem project {A B a b c x y : ℚ} (h : Curve A B x y) (hx : x≠0)
    (hc : c≠0) (ha : a*c^2= -2*A) (hb : b*c^4=A^2-4*B) :
    ∃ z v, c^2*x*z=x^2+A*x+B ∧ Curve a b z v := by
  let z := (x^2+A*x+B)/x
  let v := y*(x^2-B)/x^2
  have E : Curve (-2*A) (A^2-4*B) z v := image h hx
  refine ⟨z/c^2,v/c^3,?_,?_⟩
  · dsimp [z]; field_simp
  · unfold Curve at E ⊢
    rw [← ha,← hb] at E
    field_simp; linear_combination E

private theorem zero48 {x y : ℚ} (h : Curve 1 1 x y) : x=0 := by
  by_contra hn
  simpa [DescentSmall.Good] using RankZeroModels.curve48 x y hn h

private theorem zero24 {x y : ℚ} (h : Curve (-34) 1 x y) : x=0 := by
  by_contra hn
  simpa [DescentSmall.Good] using RankZeroModels.curve24 x y hn h

private theorem zero80 {x y : ℚ} (h : Curve (-3) 1 x y) : x=0 := by
  by_contra hn
  simpa [DescentSmall.Good] using RankZeroModels.curve80 x y hn h

theorem conductor14 (x y : ℚ) (h : y^2=x^3+13*x^2+48*x+64) :
    x=0 ∨ x= -4 ∨ x= -8 := by
  by_cases hn : x+8=0
  · exact .inr (.inr (by linarith))
  obtain ⟨j,hj,e⟩ := RankZeroModels.curve14 (x+8) y hn (by unfold Curve; linear_combination h)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl|rfl <;> norm_num at e <;> grind

theorem no_second_edge {r k s : ℚ} (hr : r≠0) (hm : r-1≠0) (ht : 2*r-1≠0)
    (plane : k*(r-1)=4*r^3+r-1) (edge : s^2*(r-1)^2*k=(r-1)^2*k+2*r-1) : False :=
  FourMarkTorsion6.no_ordinary hr hm ht plane edge conductor14

theorem mirror_line {u v y r : ℚ} (hs : u+v=1+2*y-y^2) (hL : r^2=u*v)
    (hl : u=y ∨ v=y) : y= -1 ∨ y=0 ∨ y=1 := by
  apply MirrorSpokes.linear_fibre hs hL hl
  intro x Y h
  by_cases hx : x=0
  · exact .inr (.inl hx)
  obtain ⟨j,hj,e⟩ := RankZeroModels.curve20 x Y hx (by unfold Curve; linear_combination h)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl|rfl <;> norm_num at e <;> grind

theorem mirror_second {L v b c r : ℚ} (hv : 0<v) (hb : v=b^2)
    (hL : L=r^2) (h1 : 1-L=c^2) (hl1 : L≠1) : MirrorCompact.second L v≠0 := by
  apply MirrorCompact.second_guard hv hb hL h1 hl1
  intro x y h
  exact zero48 (y:=y) (by unfold Curve; linear_combination h)

theorem vertical_points {x y : ℚ} (h : Curve 10 9 x y) :
    x=0 ∨ x= -1 ∨ x= -9 ∨ x= -3 ∨ x=3 := by
  by_cases hx : x=0
  · exact .inl hx
  obtain ⟨z,v,E,H⟩ := project (a:= -5) (b:=4) (c:=2) h hx (by decide) (by norm_num) (by norm_num)
  have Z : z=0 ∨ z=1 ∨ z=4 := by
    by_cases hw : z-1=0
    · exact .inr (.inl (by linarith))
    have W : Curve (-2) (-3) (z-1) v := by unfold Curve at H ⊢; linear_combination H
    obtain ⟨q,k,F,Q⟩ := project (a:=1) (b:=1) (c:=2) W hw (by decide) (by norm_num) (by norm_num)
    rw [zero48 Q] at F
    have := mul_eq_zero.mp (show z*(z-4)=0 by linear_combination -F)
    grind
  rcases Z with rfl|rfl|rfl
  · have := mul_eq_zero.mp (show (x+1)*(x+9)=0 by linear_combination -E)
    grind
  · have H0 : (x+3)^2=0 := by linear_combination -E
    have := sq_eq_zero_iff.mp H0; grind
  · have H0 : (x-3)^2=0 := by linear_combination -E
    have := sq_eq_zero_iff.mp H0; grind

theorem vertical {k t s : ℚ} (hk : k≠0) (ht : t^2=1+3*k) (hs : s^2=1+3/k) : k=1 := by
  field_simp at hs
  have H : Curve 10 9 (3*k) (3*k*t*s) := by
    unfold Curve; linear_combination 9*k^2*s^2*ht+9*k*(1+3*k)*hs
  rcases vertical_points H with e|e|e|e|e
  · exact (hk (by linarith)).elim
  · have ek : k= -1/3 := by linarith
    rw [ek] at hs
    nlinarith only [hs,sq_nonneg s]
  · nlinarith only [e,ht,sq_nonneg t]
  · nlinarith only [e,ht,sq_nonneg t]
  · linarith

theorem reciprocal_points {x y : ℚ} (h : y^2=(x-1)*(x^2-4)) :
    x= -2 ∨ x=0 ∨ x=1 ∨ x=2 ∨ x=4 := by
  by_cases hw : x-2=0
  · exact .inr (.inr (.inr (.inl (by linarith))))
  have W : Curve 5 4 (x-2) y := by unfold Curve; linear_combination h
  obtain ⟨z,v,E,H⟩ := project (a:= -10) (b:=9) (c:=1) W hw (by decide) (by norm_num) (by norm_num)
  have Z : z=0 ∨ z=1 ∨ z=9 := by
    by_cases hn : z-9=0
    · exact .inr (.inr (by linarith))
    have W : Curve 17 72 (z-9) v := by unfold Curve at H ⊢; linear_combination H
    obtain ⟨q,k,F,Q⟩ := project (a:= -34) (b:=1) (c:=1) W hn (by decide) (by norm_num) (by norm_num)
    rw [zero24 Q] at F
    have := mul_eq_zero.mp (show z*(z-1)=0 by linear_combination -F)
    grind
  rcases Z with rfl|rfl|rfl
  · have := mul_eq_zero.mp (show (x-1)*(x+2)=0 by linear_combination -E); grind
  · have H0 : x^2=0 := by linear_combination -E
    have := sq_eq_zero_iff.mp H0; grind
  · have H0 : (x-4)^2=0 := by linear_combination -E
    have := sq_eq_zero_iff.mp H0; grind

theorem reciprocal {k r : ℚ} (h0 : r≠0) (hp : r≠1) (hm : r≠ -1) (hh : 2*r≠1)
    (h : k^2*(r^2-1)*(r-1)^2=2*r-1) : r=2 := by
  have H : (2*k*(r-1)*(r^2-1))^2 = (2*r-1)*((2*r)^2-4) := by
    linear_combination 4*(r^2-1)*h
  rcases reciprocal_points H with e|e|e|e|e <;> grind

/-- The reciprocal factor reduces to the vertical factor, where the edge squares force a collision. -/
theorem reciprocal_vertical {k r t s : ℚ} (hk : k≠0) (h0 : r≠0) (hp : r≠1) (hm : r≠ -1)
    (hh : 2*r≠1) (h : k^2*(r^2-1)*(r-1)^2=2*r-1)
    (ht : t^2=1+(r^2-1)*k) (hs : s^2=1+(2*r-1)/((r-1)^2*k)) : k=1 := by
  obtain rfl := reciprocal h0 hp hm hh h
  norm_num at ht hs
  exact vertical hk ht hs

theorem anchor {x y : ℚ} (h : Curve (-1) 1 x y) : x=0 ∨ x=1 := by
  by_cases hx : x=0
  · exact .inl hx
  have pos : 0 < x := by
    have q : 0 < x^2+(-1)*x+1 := by nlinarith only [sq_nonneg (2*x-1)]
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left (h ▸ sq_nonneg y) q) (Ne.symm hx)
  obtain ⟨z,v,E,H⟩ := project (a:=2) (b:= -3) (c:=1) h hx (by decide) (by norm_num) (by norm_num)
  have P := reciprocal_points (x:=z+1) (y:=v) (by unfold Curve at H; linear_combination H)
  have posz : z≥1 := by
    by_contra! L
    nlinarith only [mul_lt_mul_of_pos_left L pos,E,sq_nonneg (x-1)]
  rcases P with e|e|e|e|e
  · linarith
  · linarith
  · linarith
  · have ez : z=1 := by linarith
    rw [ez] at E
    exact .inr (by nlinarith only [E,sq_nonneg (x-1)])
  · have ez : z=3 := by linarith
    rw [ez] at E
    exact (absurd (show IsSquare (3:ℚ) from ⟨x-2,by linear_combination E⟩) (by decide +kernel))

theorem signed_points {x y : ℚ} (h : y^2=x^3+27*x^2+136*x+192) :
    x= -3 ∨ x= -4 := by
  by_cases hn : x+3=0
  · exact .inl (by linarith)
  have W : Curve 18 1 (x+3) y := by unfold Curve; linear_combination h
  obtain ⟨z,v,E,H⟩ := project (a:= -9) (b:=20) (c:=2) W hn (by decide) (by norm_num) (by norm_num)
  have Z : z=0 ∨ z=4 ∨ z=5 := by
    by_cases hw : z-5=0
    · exact .inr (.inr (by linarith))
    have W : Curve 6 5 (z-5) v := by unfold Curve at H ⊢; linear_combination H
    obtain ⟨q,k,F,Q⟩ := project (a:= -3) (b:=1) (c:=2) W hw (by decide) (by norm_num) (by norm_num)
    rw [zero80 Q] at F
    have := mul_eq_zero.mp (show z*(z-4)=0 by linear_combination -F); grind
  rcases Z with rfl|rfl|rfl
  · exact (absurd (show IsSquare (80:ℚ) from ⟨x+12,by linear_combination E⟩) (by decide +kernel))
  · have e : (x+4)^2=0 := by linear_combination -E
    have := sq_eq_zero_iff.mp e; grind
  · have e : (x+2)^2=0 := by linear_combination -E
    have e' := sq_eq_zero_iff.mp e
    have ex : x= -2 := by linarith
    rw [ex] at h; norm_num at h
    exact (absurd (show IsSquare (20:ℚ) from ⟨y,by linear_combination -h⟩) (by decide +kernel))

end RankZeroExclusions
