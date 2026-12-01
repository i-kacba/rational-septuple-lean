import Disproof.MirrorCollision603

namespace MirrorCollision604
open MirrorPacking MirrorCollision
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def mate := 1+2*Formula.y-Formula.y^2-Formula.x
private def level := Formula.x*mate

private def flip : Formula → Formula
  | .num c => .num c | .x => mate | .y => .y
  | .add a b => flip a+flip b | .sub a b => flip a-flip b | .mul a b => flip a*flip b
  | .neg a => -(flip a) | .pow a k => (flip a)^k

private theorem flipped (f : Formula) (x y : ℚ) : (flip f).val x y=f.val (mate.val x y) y := by
  induction f <;> simp_all [flip,Formula.val, HAdd.hAdd,Add.add,HSub.hSub,Sub.sub,HMul.hMul,Mul.mul,Neg.neg,HPow.hPow]

def plane := matrix [
  [0, 0, 0, 0, 0, 0, 1, -2, 1],
  [0, 0, 0, 0, 0, -4, 12, -8],
  [0, 0, 0, 0, 8, -36, 32],
  [0, 0, 0, -8, 60, -76],
  [0, 0, 4, -58, 110, 10, -6],
  [0, 0, 28, -96, -36, 32],
  [0, -8, 52, 50, -72, -6],
  [0, -12, -28, 88, 24],
  [1, 8, -70, -36, 1],
  [0, 20, 28, -8],
  [-2, -6, 18, 2],
  [0, -8, -8],
  [1, 2, 1]]

def c := matrix [
  [0, 0, 1, -6, 15, -20, 15, -6, 1],
  [0, 0, 8, -40, 80, -80, 40, -8],
  [0, -2, 30, -94, 116, -54, -2, 6],
  [0, -12, 52, -44, -60, 104, -40],
  [1, -20, -6, 156, -206, 62, 13],
  [4, 12, -128, 156, 24, -68],
  [0, 56, -62, -114, 112, 12],
  [-12, 8, 112, -84, -44],
  [-2, -52, 33, 58, 4],
  [12, -4, -44, -8],
  [0, 18, 8],
  [-4, -4],
  [1]]

def b := matrix [
  [0, 0, 0, 2, -8, 12, -8, 2],
  [0, 0, -4, 28, -60, 52, -16],
  [0, 2, -36, 114, -120, 32, 8],
  [0, 20, -112, 136, 8, -52],
  [-6, 68, -96, -90, 120, 12],
  [-20, 48, 120, -140, -60],
  [-4, -98, 120, 110, 8],
  [32, -76, -112, -24],
  [12, 92, 12, 2],
  [-28, 4, 4],
  [0, -20],
  [8, 4],
  [-2]]

def a := matrix [
  [0, 0, 0, 0, 1, -2, 1],
  [0, 0, 0, -4, 12, -8],
  [0, 0, 6, -30, 26, 2],
  [0, -4, 40, -48, -12],
  [1, -28, 54, 34, -1],
  [8, -36, -56, 8],
  [12, 50, -18, -4],
  [-20, 20, 16],
  [-10, -24, -1],
  [16],
  [0, 2],
  [-4],
  [1]]

def h0 := matrix [
  [0, 0, 0, 0, 0, 0, 1, -2, 1],
  [0, 0, 0, 0, 0, -4, 12, -8],
  [0, 0, 0, 0, 6, -28, 24, 2],
  [0, 0, 0, -4, 32, -36, -12],
  [0, 0, 1, -18, 29, 28, 1],
  [0, 0, 4, -12, -32, -4],
  [0, 0, 2, 18, 6],
  [0, 0, -4, -4],
  [0, 0, 1]]

def h1 := matrix [
  [0, 0, 0, 0, 2, -8, 8, -2],
  [0, 0, 0, -4, 28, -40, 12],
  [0, 0, 2, -34, 70, -14, -6],
  [0, 0, 16, -56, -16, 28],
  [0, -2, 22, 38, -42, -6],
  [0, -4, -20, 24, 20],
  [0, 2, -4, -22, -2],
  [0, 0, 8, 4],
  [0, 0, -2]]

def h2 := matrix [
  [0, 0, 1, -6, 11, -4, -1],
  [0, 0, 8, -28, 12, 8],
  [0, -6, 28, -8, -30, -2],
  [0, -8, 0, 48, 12],
  [1, 4, -43, -22, -2],
  [0, 8, 20, 4],
  [0, -4, 2],
  [0, 0, -4],
  [0, 0, 1]]

def h3 := matrix [
  [0, 0, 0, 2, -6, 2],
  [0, 0, -4, 20, -8],
  [0, 2, -24, 8, 4],
  [0, 12, 0, -12],
  [-2, -2, 12, 2],
  [0, -4, -4],
  [0, 2]]

def h4 := matrix [
  [0, 0, 0, 0, 1],
  [0, 0, 0, -4],
  [0, 0, 6],
  [0, -4],
  [1]]

private def differences : Fin 9 → Formula := ![
  flip MirrorCollision603.plane-plane,
  flip MirrorCollision603.a*level^2-Formula.x^2*c,
  flip MirrorCollision603.b*level-Formula.x^2*b,
  flip MirrorCollision603.c*1-Formula.x^2*a,
  flip MirrorCollision603.h4*level^4-level^2*h0,
  flip MirrorCollision603.h3*level^3-level^2*h1,
  flip MirrorCollision603.h2*level^2-level^2*h2,
  flip MirrorCollision603.h1*level^1-level^2*h3,
  flip MirrorCollision603.h0*level^0-level^2*h4]

private theorem coefficients (i : Fin 9) (x y : ℚ) : (differences i).val x y=0 := by
  exact MirrorPacking.certify _ (2^160) (2^5400) (by fin_cases i <;> decide +kernel) x y

theorem exclude (x y w : ℚ) (hy : y≠0) (hp : y≠1) (hm : y≠ -1) (hs : y^2<2) (hw : w≠0)
    (hg : plane.val x y=0) (hf : a.val x y*w^2+b.val x y*w+c.val x y=0)
    (hh : quartic (h0.val x y) (h1.val x y) (h2.val x y) (h3.val x y) (h4.val x y) w 1=0) :
    w*y^2=level.val x y := by
  let X := mate.val x y; let L := level.val x y; let W := L/w
  have G := coefficients 0 x y
  change (flip MirrorCollision603.plane).val x y-plane.val x y=0 at G
  rw [flipped,hg,sub_zero] at G
  have e1 := coefficients 1 x y
  change (flip MirrorCollision603.a).val x y*L^2-x^2*c.val x y=0 at e1
  rw [flipped] at e1
  have e2 := coefficients 2 x y
  change (flip MirrorCollision603.b).val x y*L-x^2*b.val x y=0 at e2
  rw [flipped] at e2
  have e3 := coefficients 3 x y
  change (flip MirrorCollision603.c).val x y*1-x^2*a.val x y=0 at e3
  rw [flipped] at e3
  have e4 := coefficients 4 x y
  change (flip MirrorCollision603.h4).val x y*L^4-L^2*h0.val x y=0 at e4
  rw [flipped] at e4
  have e5 := coefficients 5 x y
  change (flip MirrorCollision603.h3).val x y*L^3-L^2*h1.val x y=0 at e5
  rw [flipped] at e5
  have e6 := coefficients 6 x y
  change (flip MirrorCollision603.h2).val x y*L^2-L^2*h2.val x y=0 at e6
  rw [flipped] at e6
  have e7 := coefficients 7 x y
  change (flip MirrorCollision603.h1).val x y*L^1-L^2*h3.val x y=0 at e7
  rw [flipped] at e7
  have e8 := coefficients 8 x y
  change (flip MirrorCollision603.h0).val x y*L^0-L^2*h4.val x y=0 at e8
  rw [flipped] at e8
  have F : MirrorCollision603.a.val X y*W^2+MirrorCollision603.b.val X y*W+MirrorCollision603.c.val X y=0 := by
    dsimp only [W]; field_simp [hw]; dsimp only [X]; linear_combination e1+w*e2+w^2*e3+x^2*hf
  have H : quartic (MirrorCollision603.h0.val X y) (MirrorCollision603.h1.val X y) (MirrorCollision603.h2.val X y) (MirrorCollision603.h3.val X y) (MirrorCollision603.h4.val X y) W 1=0 := by
    unfold quartic at hh ⊢; dsimp only [W]; field_simp [hw]; dsimp only [X]; linear_combination e4+w*e5+w^2*e6+w^3*e7+w^4*e8+L^2*hh
  have he := MirrorCollision603.exclude X y W hy hp hm hs G F H
  change L/w=y^2 at he
  have h := (div_eq_iff hw).mp he
  change w*y^2=L; linarith [mul_comm w (y^2)]

end MirrorCollision604
