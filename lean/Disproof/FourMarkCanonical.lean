import Disproof.PolynomialPacking

/-! Canonical quadric and cubic on the four adjoints of factor 692edd46ec37d59f. -/
namespace FourMarkCanonical
open MirrorPacking
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def horner (v : Formula) (cs : List Formula) := cs.foldr (fun a z => a+v*z) 0
private def poly (cs : List (List ℤ)) := horner .y (cs.map (fun v => horner .x (v.map Formula.num)))

def source : Formula := poly [
  [4,-16,8,32,-20,-32,8,16,4,0,0,0,0,0,0,0,0],
  [-15,56,-7,-142,28,136,48,-36,-80,-32,8,0,0,0,0,0,0],
  [21,-72,-27,232,59,-224,-189,-24,188,164,0,-28,-4,0,0,0,0],
  [-13,40,43,-166,-122,176,198,64,-93,-204,-97,54,60,4,-8,0,0],
  [3,-8,-17,44,55,-56,-65,-20,-19,72,85,-28,-43,-8,-3,4,4]]

def a : Formula := poly [
  [1,-5,7,2,-4,0,-1,6,0,0],
  [-2,10,-13,-9,9,-9,6,-6,-16,-2],
  [1,-5,6,7,-5,11,-2,-5,16,8]]

def b : Formula := poly [
  [-2,8,-14,-2,24,-12,-18,20,0,0,0],
  [4,-16,22,30,-50,-24,44,18,-32,-20,0],
  [-2,8,-8,-28,26,32,-20,-20,4,24,16]]

def c : Formula := poly [
  [-1,-2,13,-19,-12,22,-17,2,0,0],
  [2,4,-29,39,59,-46,-2,35,8,6],
  [-1,-2,16,-20,-47,14,14,-16,-22,-16]]

def d : Formula := poly [
  [-2,0,-6,6,8,-60,22,4,0,0,0,0],
  [4,0,-2,38,6,24,44,10,16,-4,0,0],
  [-2,0,8,-44,-14,48,-84,-36,60,-48,-16,32]]

def quadricCofactor : Formula := poly [
  [0,0,-512,1536,-512,-1280,1280]]

def cubicCofactor : Formula := poly [
  [0,0,5120,-39424,125952,-140032,-89600,425472,-431872,220672,-58880,4352,67840,-33280,0,0,0],
  [0,0,-10240,78848,-247296,246272,263680,-1019648,843776,117760,-970752,764672,-209408,-267264,176640,-74240,0],
  [0,0,5120,-39424,121344,-106240,-174080,582912,-311040,-456192,857600,-149760,-433408,414464,36864,-81920,61440]]

def quadric : Formula := (240)*a^2 + (88)*a^1*b^1 + (-48)*a^1*c^1 + (16)*a^1*d^1 + (-40)*b^2 + (36)*b^1*c^1 + (10)*b^1*d^1 + (-36)*c^2 + (-8)*c^1*d^1 + (5)*d^2

theorem quadric_identity : certificate (quadric-source*quadricCofactor) (2^94) (2^4600)=true := by decide +kernel

theorem quadric_map (r k : ℚ) (hf : source.val r k=0) : quadric.val r k=0 := by
  have he := certify _ _ _ quadric_identity r k
  change _ - source.val r k*_=0 at he
  simpa [hf] using he

def cubic : Formula := (80)*a^3 + (-24)*a^2*b^1 + (464)*a^2*c^1 + (-1008)*a^2*d^1 + (-116)*a^1*b^2 + (-564)*a^1*b^1*c^1 + (-2)*a^1*b^1*d^1 + (-140)*a^1*c^2 + (-40)*a^1*c^1*d^1 + (-5)*a^1*d^2 + (55)*b^3 + (18)*b^2*c^1 + (-20)*b^2*d^1 + (-152)*b^1*c^2 + (-104)*b^1*c^1*d^1 + (15)*b^1*d^2 + (-56)*c^3 + (72)*c^2*d^1

theorem cubic_identity : certificate (cubic-source*cubicCofactor) (2^94) (2^4600)=true := by decide +kernel

theorem cubic_map (r k : ℚ) (hf : source.val r k=0) : cubic.val r k=0 := by
  have he := certify _ _ _ cubic_identity r k
  change _ - source.val r k*_=0 at he
  simpa [hf] using he

end FourMarkCanonical
