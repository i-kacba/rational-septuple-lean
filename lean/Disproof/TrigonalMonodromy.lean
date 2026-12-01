import Disproof.TrigonalTheta

namespace TrigonalMonodromy

set_option maxHeartbeats 0

/-- Frobenius at 23 has mod-two characteristic polynomial X^8+X^5+X^4+X^3+1.
Coordinates are the coefficients in the cyclic basis (v,gv,...,g^7 v). -/
private def shift (x : Nat) := (2*x) ^^^ (if x < 128 then 0 else 313)
private def cycles : List (List Nat) :=
  [[1,2,4,8,16,32,64,128,57,114,228,241,219,143,39,78,156],
   [3,6,12,24,48,96,192,185,75,150,21,42,84,168,105,210,157],
   [5,10,20,40,80,160,121,242,221,131,63,126,252,193,187,79,158],
   [7,14,28,56,112,224,249,203,175,103,206,165,115,230,245,211,159],
   [9,18,36,72,144,25,50,100,200,169,107,214,149,19,38,76,152],
   [11,22,44,88,176,89,178,93,186,77,154,13,26,52,104,208,153],
   [15,30,60,120,240,217,139,47,94,188,65,130,61,122,244,209,155],
   [17,34,68,136,41,82,164,113,226,253,195,191,71,142,37,74,148],
   [23,46,92,184,73,146,29,58,116,232,233,235,239,231,247,215,151],
   [27,54,108,216,137,43,86,172,97,194,189,67,134,53,106,212,145],
   [31,62,124,248,201,171,111,222,133,51,102,204,161,123,246,213,147],
   [33,66,132,49,98,196,177,91,182,85,170,109,218,141,35,70,140],
   [45,90,180,81,162,125,250,205,163,127,254,197,179,95,190,69,138],
   [55,110,220,129,59,118,236,225,251,207,167,119,238,229,243,223,135],
   [83,166,117,234,237,227,255,199,183,87,174,101,202,173,99,198,181]]

/-- The fifteen disjoint 17-cycles cover the nonzero binary vectors. -/
theorem partition : cycles.length = 15 ∧ cycles.all (fun xs =>
    xs.length == 17 && xs.map shift == xs.drop 1 ++ xs.take 1) = true ∧
    (cycles.flatten.foldl (fun m i => m ||| (1 <<< i)) 0) = 2^256-2 := by decide +kernel

private def parity (x : Nat) : Nat :=
  let y := x ^^^ (x >>> 4)
  let z := y ^^^ (y >>> 2)
  (z ^^^ (z >>> 1)) % 2
private def pairing (b x : Nat) := parity (b &&& x)
private def base := cycles[0]!
private def admissible (b : Nat) := b != 0 && pairing b 1 == 0 &&
  (base.map (pairing b) == (base.take 1 ++ (base.drop 1).reverse).map (pairing b))
private def qv (b : Nat) := (base.zipIdx.map (fun (x,j) => (17-j)*pairing b x)).sum % 2

/-- Each edge gives the source cycle, destination cycle and a vector x in the source
whose image under the transvection lies in the destination. -/
private def trees : List (Nat × List (Nat × Nat × Nat)) :=
  [(10,[(0,1,2),(0,4,8),(0,3,57),(1,5,12),(1,8,185),(4,10,50),(5,12,44)]),
   (52,[(0,2,4),(0,7,16),(0,11,32),(2,12,80),(2,10,160),(7,14,82),(10,8,246)]),
   (62,[(0,1,2),(0,2,4),(0,4,8),(0,7,16),(0,11,32),(0,3,57),(1,9,96),(1,8,185),(2,12,80),(2,10,160),(2,6,121),(2,13,242),(9,5,27),(9,14,86)]),
   (70,[(0,1,2),(0,2,4),(0,6,64),(1,5,12),(1,9,96),(2,12,80),(9,14,86)]),
   (76,[(0,2,4),(0,4,8),(0,6,64),(0,3,57),(2,5,10),(2,1,20),(2,7,40),(2,12,80),(2,13,242),(5,8,22),(5,9,26),(7,14,82),(12,10,125),(9,11,108)]),
   (114,[(0,1,2),(0,7,16),(0,11,32),(0,6,64),(1,3,6),(1,4,24),(1,2,192),(7,12,68),(7,14,82),(3,8,28),(3,10,249),(4,9,144),(4,5,76),(8,13,58)]),
   (120,[(0,4,8),(0,7,16),(0,11,32),(0,6,64),(0,3,57),(4,9,144),(7,12,68)]),
   (144,[(0,7,16),(0,13,128),(0,3,57),(7,9,136),(7,14,82),(13,8,59),(9,5,27)]),
   (154,[(0,1,2),(0,4,8),(0,7,16),(0,13,128),(1,3,6),(1,5,12),(1,11,48),(1,2,192),(1,8,185),(3,10,249),(3,14,203),(5,12,44),(5,9,26),(10,6,31)]),
   (164,[(0,2,4),(0,11,32),(0,13,128),(0,3,57),(2,1,20),(2,7,40),(2,6,121),(11,14,98),(13,8,59),(1,5,12),(1,9,96),(7,12,68),(6,10,30),(5,4,77)]),
   (174,[(0,1,2),(0,2,4),(0,4,8),(0,11,32),(0,13,128),(1,9,96),(1,8,185)]),
   (214,[(0,1,2),(0,2,4),(0,7,16),(0,6,64),(0,13,128),(0,3,57),(1,5,12),(1,4,24),(1,11,48),(1,9,96),(2,10,160),(7,14,82),(5,8,22),(5,12,44)]),
   (220,[(0,2,4),(0,4,8),(0,7,16),(0,6,64),(0,13,128),(2,5,10),(2,10,160)]),
   (226,[(0,1,2),(0,11,32),(0,6,64),(0,13,128),(0,3,57),(11,10,132),(11,14,98)]),
   (232,[(0,4,8),(0,11,32),(0,6,64),(0,13,128),(4,7,36),(4,9,144),(4,1,25),(4,10,50),(6,3,15),(6,2,120),(7,12,68),(7,14,82),(9,5,27),(1,8,185)])]

private def reach (b : Nat) (es : List (Nat × Nat × Nat)) : List Nat :=
  es.foldl (fun seen (i,j,x) =>
    if seen.contains i && !(seen.contains j) && (cycles[i]!).contains x &&
        (cycles[j]!).contains (x ^^^ pairing b x) then j :: seen else seen) [0]

theorem direction_orbits :
    (List.range 256).filter admissible = trees.map Prod.fst ∧
    trees.all (fun (b,es) => 17*(reach b es).length == (if qv b == 0 then 255 else 136)) = true := by
  decide +kernel

theorem vector_sum : base.foldl (· ^^^ ·) 0 = 0 := by decide +kernel

/-- Odd refinements have Arf invariant one. At e₁ their value is the low bit of a. -/
theorem odd_refinement_counts :
    let odd := (List.range 16).flatMap (fun a => (List.range 16).filterMap
      (fun b => if parity (a &&& b) == 1 then some (a,b) else none))
    odd.length = 120 ∧ (odd.filter (fun v => v.1 % 2 == 0)).length = 56 ∧
    (([24,32,64] : List Nat).sublists.filter (fun xs => xs.sum == 56)) = [[24,32]] := by
  decide +kernel

theorem characteristic_two_factor {R : Type*} [CommRing R] (h : (2:R)=0) (x : R) :
    (x+1)*(x^8+x^5+x^4+x^3+1)*(x^8+x^7+x^6+x^4+x^2+x+1)=x^17+1 := by
  linear_combination (x^16+x^15+x^14+2*x^13+3*x^12+3*x^11+3*x^10+3*x^9+
    3*x^8+3*x^7+3*x^6+3*x^5+2*x^4+x^3+x^2+x)*h

end TrigonalMonodromy
