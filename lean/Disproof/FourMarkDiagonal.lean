import Disproof.PolynomialPacking
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace FourMarkDiagonal
open MirrorPacking
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def horner (x : Formula) (cs : List Formula) := cs.foldr (fun a z => a+x*z) 0
private def poly (cs : List (List ℤ)) := horner .x (cs.map (fun v => horner .y (v.map Formula.num)))

private def source : Formula := poly [[16,-64,96,-64,16],
  [-96,384,-576,384,-96],
  [216,-848,1256,-832,208],
  [-232,784,-1000,576,-128],
  [129,-112,-388,596,-224],
  [-36,-336,1216,-1296,448],
  [4,268,-736,692,-224],
  [0,-100,88,144,-128],
  [0,26,92,-320,208],
  [0,-4,-80,168,-96],
  [0,0,44,-68,16],
  [0,0,-12,24,0],
  [0,0,1,-4,0]]

private def plane : Formula := poly [[0,0,0,0,1],
  [0,-324,-378,-88,-6],
  [81,612,942,228,15],
  [-180,-568,-564,-224,-20],
  [118,344,332,120,15],
  [-20,-68,-82,-40,-6],
  [1,4,6,4,1]]

private def divisor1 : Formula := poly [[256],
  [0],
  [-512],
  [0],
  [256]]

private def adjA : Formula := poly [[0,9,4],
  [18,-11,-4],
  [-20,-37,-4],
  [2,7,4]]

private def adjD : Formula := poly [[0,144,52],
  [-36,-632,-96],
  [76,8,40],
  [-44,-40,0],
  [4,8,4]]

private def divisor2 : Formula := poly [[0,0,0,-248832,-89856],
  [0,0,-373248,4534272,1459200],
  [15116544,55240704,77013504,7194624,-1711616],
  [-108366336,-383007744,-486157824,-118276096,-7220224],
  [242576640,851002368,990813696,270752768,21507840],
  [-253188096,-882110464,-881095680,-283467776,-26015744],
  [145695232,496107520,518673408,181547008,19192832],
  [-52616192,-171509760,-190749696,-80232448,-10008576],
  [12571136,40081408,45808640,21588992,3477248],
  [-1972224,-6434816,-7617024,-3821568,-674816],
  [193792,669696,846336,460800,90624],
  [-10752,-39936,-54784,-32768,-7168],
  [256,1024,1536,1024,256]]

private def homogeneousPlane (n d w : Formula) : Formula := (1)*n^6*d^0*w^4 + (4)*n^6*d^0*w^3 + (6)*n^6*d^0*w^2 + (4)*n^6*d^0*w^1 + (1)*n^6*d^0*w^0 + (-6)*n^5*d^1*w^4 + (-40)*n^5*d^1*w^3 + (-82)*n^5*d^1*w^2 + (-68)*n^5*d^1*w^1 + (-20)*n^5*d^1*w^0 + (15)*n^4*d^2*w^4 + (120)*n^4*d^2*w^3 + (332)*n^4*d^2*w^2 + (344)*n^4*d^2*w^1 + (118)*n^4*d^2*w^0 + (-20)*n^3*d^3*w^4 + (-224)*n^3*d^3*w^3 + (-564)*n^3*d^3*w^2 + (-568)*n^3*d^3*w^1 + (-180)*n^3*d^3*w^0 + (15)*n^2*d^4*w^4 + (228)*n^2*d^4*w^3 + (942)*n^2*d^4*w^2 + (612)*n^2*d^4*w^1 + (81)*n^2*d^4*w^0 + (-6)*n^1*d^5*w^4 + (-88)*n^1*d^5*w^3 + (-378)*n^1*d^5*w^2 + (-324)*n^1*d^5*w^1 + (1)*n^0*d^6*w^4
private def quad (a d r : Formula) : Formula := (4096)*a^4*d^0*r^2 + (-20480)*a^4*d^0*r^1 + (-2048)*a^3*d^1*r^2 + (8192)*a^3*d^1*r^1 + (-4096)*a^3*d^1*r^0 + (384)*a^2*d^2*r^2 + (-1152)*a^2*d^2*r^1 + (768)*a^2*d^2*r^0 + (-32)*a^1*d^3*r^2 + (80)*a^1*d^3*r^1 + (-48)*a^1*d^3*r^0 + (1)*a^0*d^4*r^2 + (-2)*a^0*d^4*r^1 + (1)*a^0*d^4*r^0
private def diagonal : Formula := homogeneousPlane ((.x-2)^2) (.x^2) ((.x^2-1)*.y)
theorem diagonal_identity : certificate (diagonal-source*divisor1) (2^85) (2^4000) = true := by decide +kernel
theorem diagonal_map (r k : ℚ) (hf : source.val r k=0) : diagonal.val r k=0 := by
  have he := certify _ _ _ diagonal_identity r k
  change _ - source.val r k*_=0 at he
  simpa [hf] using he
private def adjoint : Formula := quad adjA adjD .x
theorem adjoint_identity : certificate (adjoint-plane*divisor2) (2^95) (2^6100) = true := by decide +kernel
theorem adjoint_map (r k : ℚ) (hf : plane.val r k=0) : adjoint.val r k=0 := by
  have he := certify _ _ _ adjoint_identity r k
  change _ - plane.val r k*_=0 at he
  simpa [hf] using he

theorem discriminant (s : ℚ) : (-20480*s^4 + 8192*s^3 - 1152*s^2 + 80*s - 2)^2-4*(4096*s^4 - 2048*s^3 + 384*s^2 - 32*s + 1)*(-4096*s^3 + 768*s^2 - 48*s + 1)=(256*s^2)*(1638400*s^6 - 1048576*s^5 + 266240*s^4 - 34304*s^3 + 2368*s^2 - 80*s + 1) := by ring
theorem change (r : ℚ) : 1638400*r^6 - 1048576*r^5*(8*r - 8) + 266240*r^4*(8*r - 8)^2 - 34304*r^3*(8*r - 8)^3 + 2368*r^2*(8*r - 8)^4 - 80*r*(8*r - 8)^5 + (8*r - 8)^6=(65536)*(r^6 - 4*r^5 + 4*r^4 - 4*r^3 + 8*r^2 + 16*r + 4) := by ring

def small {K : Type*} [CommRing K] (x : K) := x^6-4*x^5+4*x^4-4*x^3+8*x^2+16*x+4

theorem five_disks (x y : ZMod 5) : y^2=small x ↔
    (x=0 ∧ (y=2 ∨ y=3)) ∨ (x=1 ∧ y=0) ∨ (x=2 ∧ (y=1 ∨ y=4)) ∨ (x=4 ∧ (y=2 ∨ y=3)) := by
  revert x y; decide +kernel

theorem rational_lifts : ∀ i : Fin 4,
    let x := (![-1,0,1,2] : Fin 4 → ℤ) i
    let y := (![3,2,5,6] : Fin 4 → ℤ) i
    y^2=small x := by decide +kernel

theorem no_seven_root : ∀ x : ZMod 7, small x ≠ 0 := by decide +kernel

theorem guard_lifts (r : ℚ) (hr : r ≠ 0) (h : (r-2)^2=0 ∨ (r-2)^2=r^2 ∨ (r-2)^2=9*r^2) :
    r=2 ∨ r=1 ∨ r= -1 ∨ r=1/2 := by
  rcases h with h | h | h
  · left; exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  · right; left; linarith
  · have hh : (r+1)*(2*r-1)=0 := by linarith
    rcases mul_eq_zero.mp hh with hh | hh
    · right; right; left; linarith
    · right; right; right; linarith

theorem at_two (k : ℚ) : source.val 2 k = 144*k^4 := by simp [source, poly, horner, Formula.val] <;> ring
end FourMarkDiagonal
