import Disproof.Elliptic66Halving
import Disproof.Elliptic66Height
import Disproof.Elliptic66Small
import Disproof.FourOmissionElliptic66

/-! The conductor-66 obstruction closed by elementary 2-isogeny and height descent. -/
namespace Elliptic66Descent

open Elliptic66Classes Elliptic66Height Elliptic66Halving

private theorem bounded {x y : ℚ} (hx : x≠0) (hy : Curve x y) (bound : H x≤16384) :
    x=9 ∨ x=33 := by
  obtain ⟨d,m,n,hd,hm,hn,ha,hb,hz⟩ := curve_coordinates hx hy
  have hnabs := congrArg Int.natAbs ha
  simp only [Int.natAbs_natCast] at hnabs
  obtain ⟨h1,h2⟩ := max_le_iff.mp bound
  rw [hnabs] at h1
  rw [hb] at h2
  rw [ha,hb] at hz
  have h := Elliptic66Small.small hd hm hn h1 h2 (by push_cast at hz ⊢; exact hz)
  rw [← x.num_div_den, ha,hb]
  rcases h with eq|eq
  · left; rw [eq]; push_cast; field_simp
  · right; rw [eq]; push_cast; field_simp

private theorem strict_descent {w x : ℕ} (hw : 16384 < w)
    (bound : w^4 ≤ 64*180652032*297*x) : w < x := by
  by_contra! h
  have c : 64*180652032*297 < w^3 := by
    calc 64*180652032*297 < 16384^3 := by decide
         _ ≤ w^3 := by gcongr
  have L := Nat.mul_lt_mul_of_pos_right c (by omega : 0 < w)
  have U := Nat.mul_le_mul_left (64*180652032*297) h
  nlinarith only [L,U,bound]

/-- Every nonzero abscissa on the shifted curve is 9 or 33. -/
theorem abscissae (x y : ℚ) (hx : x≠0) (hy : Curve x y) : x=9 ∨ x=33 := by
  induction n : H x using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    obtain ⟨w,z,hw,wz,eq⟩ := predecessor hx hy
    have wh := double_height (positive hw wz) (show doubleX w=_ from rfl)
    have D : H (doubleX w) ≤ 297*H x := by
      rcases eq with e|e
      · rw [e]; omega
      · rw [e]; exact translate_height (positive hx hy)
    have bd : (H w)^4 ≤ 64*180652032*297*H x := by nlinarith only [wh,D]
    have W : w=9 ∨ w=33 := by
      by_cases small : H w≤16384
      · exact bounded hw wz small
      · exact ih (H w) (n ▸ strict_descent (by omega) bd) w z hw wz rfl
    have dv : doubleX w=9 := by rcases W with rfl|rfl <;> norm_num [doubleX]
    rw [dv] at eq
    rcases eq with e|e
    · exact .inl e.symm
    · exact .inr (by linarith only [(eq_div_iff hx).mp e])

/-- Complete list of affine rational abscissae in the unshifted model. -/
theorem conductor66 {X Y : ℚ} (h : Y^2=X^3+73*X^2+1848*X+17424) :
    X=0 ∨ X= -24 ∨ X= -33 := by
  by_cases z : X+33=0
  · exact .inr (.inr (by linarith))
  have C : Curve (X+33) Y := by unfold Curve; linear_combination h
  rcases abscissae _ _ z C with H|H
  · exact .inr (.inl (by linarith))
  · exact .inl (by linarith)

/-- Four regular quintuple omissions through two common entries cannot coexist with
a regular four on one common entry and three of the omitted leaves. -/
theorem no_four_omission_mark {p q a b c d : ℚ} (hp : p≠0) (hq : q≠0)
    (hn : a*b*c*d≠0) (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) (hpa : p≠a) (hpb : p≠b)
    (bond : IsSquare (1+p*q)) (reg : FourLocalGeometry.quad p a b c=0)
    (A : FourLocalGeometry.fifth p q b c d=0) (B : FourLocalGeometry.fifth p q a c d=0)
    (C : FourLocalGeometry.fifth p q a b d=0) (D : FourLocalGeometry.fifth p q a b c=0) : False := by
  obtain ⟨X,Y,H,h0,h24,h33⟩ := FourOmissionElliptic66.elliptic_obstruction hp hq hn
    hab hac had hbc hbd hcd hpa hpb bond reg A B C D
  exact (conductor66 H).elim h0 (fun e => e.elim h24 h33)

end Elliptic66Descent
