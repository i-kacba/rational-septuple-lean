import Disproof.QuintupleGraphBounds
import Disproof.FiveMarkIncidence
import Mathlib.Tactic.Eval

/-! A realized Piezas board chooses one allowed matching on its four remaining labels.
Across different wedges all the chosen regular fours must satisfy the same incidence laws. -/
namespace FiveMarkBoardBound

open QuintupleGraphBounds

/-- Bit number is the vertex subset itself, encoded on seven bits. -/
private def vertexSet (xs : List Nat) := xs.foldl (fun m i => m ||| (1 <<< i)) 0
def four (a b c d : Nat) := 1 <<< vertexSet [a,b,c,d]
private def matchingOptions (s : Layout) (g a b c d : Nat) : List Nat :=
  if fewEdges g s.center a b && fewEdges g s.center c d then
    [four s.left s.right a b ||| four s.left s.right c d]
  else []

def options (g : Nat) (s : Layout) : List Nat :=
  if adj g s.center s.left && adj g s.center s.right then
    matchingOptions s g s.a s.b s.c s.d ++ matchingOptions s g s.a s.c s.b s.d ++ matchingOptions s g s.a s.d s.b s.c
  else []

def contains (a b : Nat) := a &&& b == a
def realized (g fours : Nat) (s : Layout) := (options g s).any (contains · fours)

private theorem eligible_of_realized (g f : Nat) (s : Layout) (h : realized g f s=true) :
    eligible g s=true := by
  unfold realized options matchingOptions at h
  unfold eligible
  split at h
  · rename_i e
    simp only [e,Bool.true_and]
    by_contra hn
    simp only [Bool.not_eq_true,Bool.or_eq_false_iff] at hn
    simp [hn.1.1,hn.1.2,hn.2] at h
  · simp at h

private def pairs (l : List Nat) := l.flatMap fun i => (l.filter (i<·)).map fun j => (i,j)
private def triples (l : List Nat) := (pairs l).flatMap fun (i,j) =>
  (l.filter (j<·)).map fun k => (i,j,k)
private def rest (xs : List Nat) := verts.filter fun i => !xs.contains i

/-- The excluded support masks are precisely instances of three regular fourths on a
triple, a four-cycle in a pair link, or two extra fourths of the leaves of a link triangle. -/
def forbidden : List Nat :=
  (triples verts).flatMap (fun (x,y,z) => (triples (rest [x,y,z])).map fun (a,b,c) =>
    four x y z a ||| four x y z b ||| four x y z c) ++
  (pairs verts).flatMap (fun (p,q) =>
    let rem := rest [p,q]
    (pairs rem).flatMap (fun (x,y) => (pairs (rem.filter fun i => i != x && i != y)).map fun (a,b) =>
      four p q x a ||| four p q x b ||| four p q y a ||| four p q y b) ++
    (triples rem).flatMap fun (x,y,z) => (pairs (rest [x,y,z])).map fun (u,v) =>
      four p q x y ||| four p q x z ||| four p q y z ||| four x y z u ||| four x y z v)

/-- Exact feasibility search: skip a wedge, or choose one of its possible matchings. -/
private def search (blocks : List Nat) (need seen : Nat) : List (List Nat) → Bool
  | [] => need == 0
  | h::t =>
    if need == 0 then true else if need > t.length+1 then false else
    (need ≤ t.length && search blocks need seen t) ||
      h.any fun m => let s := seen ||| m
                     !(blocks.any (contains · s)) && search blocks (need-1) s t

private theorem trans {x y z : Nat} (h : contains x y=true) (k : contains y z=true) :
    contains x z=true := by
  simp only [contains,beq_iff_eq] at *
  calc x &&& z = (x &&& y) &&& z := by rw [h]
       _ = x &&& (y &&& z) := Nat.and_assoc ..
       _ = x := by rw [k,h]

private theorem join {x y z : Nat} (h : contains x z=true) (k : contains y z=true) :
    contains (x ||| y) z=true := by
  simpa only [contains,beq_iff_eq,Nat.and_or_distrib_right] using
    congrArg₂ (· ||| ·) (beq_iff_eq.mp h : x &&& z=x) (beq_iff_eq.mp k : y &&& z=y)

private theorem memPairs {l : List Nat} {a b : Nat} :
    (a,b)∈pairs l ↔ a∈l ∧ b∈l ∧ a<b := by
  simp [pairs,List.mem_flatMap,List.mem_map,List.mem_filter]

private theorem memTriples {l : List Nat} {a b c : Nat} :
    (a,b,c)∈triples l ↔ a∈l ∧ b∈l ∧ c∈l ∧ a<b ∧ b<c := by
  simp [triples,List.mem_flatMap,List.mem_map,List.mem_filter,memPairs]
  grind

private theorem parts {x y z : Nat} (h : contains (x ||| y) z=true) :
    contains x z=true ∧ contains y z=true := by
  constructor <;> apply trans _ h <;> apply beq_iff_eq.mpr <;> apply Nat.eq_of_testBit_eq <;>
    intro k <;> simp only [Nat.testBit_and,Nat.testBit_or] <;> cases x.testBit k <;> cases y.testBit k <;> rfl

/-- Every mask of genuine regular fours avoids all three forbidden patterns. -/
theorem incidence_law {f : Nat} {v : Nat → ℚ}
    (different : ∀ i∈verts, ∀ j∈verts, i≠j → v i≠v j)
    (nz : ∀ i∈verts, v i≠0)
    (bond : ∀ i∈verts, ∀ j∈verts, i≠j → IsSquare (1+v i*v j))
    (regular : ∀ a b c d, contains (four a b c d) f=true →
      FourLocalGeometry.quad (v a) (v b) (v c) (v d)=0) :
    ∀ m∈forbidden, contains m f=false := by
  intro m hm
  apply Bool.eq_false_iff.mpr
  intro yes
  simp only [forbidden,List.mem_append,List.mem_flatMap] at hm
  rcases hm with ⟨⟨x,y,z⟩,hxyz,hm⟩ | ⟨⟨p,q⟩,hpq,hm⟩
  · rcases List.mem_map.mp hm with ⟨⟨a,b,c⟩,h, rfl⟩
    obtain ⟨ha,hb,hc,hab,hbc⟩ := memTriples.mp h
    simp only [rest,List.mem_filter] at ha hb hc
    exact FiveMarkIncidence.no_three_fourths (different _ ha.1 _ hb.1 (by omega))
      (different _ ha.1 _ hc.1 (by omega)) (different _ hb.1 _ hc.1 (by omega))
      (regular _ _ _ _ (parts (parts yes).1).1) (regular _ _ _ _ (parts (parts yes).1).2)
      (regular _ _ _ _ (parts yes).2)
  · obtain ⟨hp,hq,hl⟩ := memPairs.mp hpq
    rcases hm with ⟨⟨x,y⟩,hxy,hm⟩ | ⟨⟨x,y,z⟩,hxyz,hm⟩
    · obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hx,hy,hxy⟩ := memPairs.mp hxy
      obtain ⟨ha,hb,hab⟩ := memPairs.mp h
      simp only [rest,List.mem_filter] at hx hy ha hb
      exact RegularFourLinks.no_link_four_cycle (bond p hp q hq (by omega))
        (different _ hx.1 _ hy.1 (by omega)) (different _ ha.1.1 _ hb.1.1 (by omega))
        (regular _ _ _ _ (parts (parts (parts yes).1).1).1)
        (regular _ _ _ _ (parts (parts (parts yes).1).1).2)
        (regular _ _ _ _ (parts (parts yes).1).2) (regular _ _ _ _ (parts yes).2)
    · obtain ⟨⟨u,w⟩,h,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hx,hy,hz,hxy,hyz⟩ := memTriples.mp hxyz
      obtain ⟨hu,hw,huw⟩ := memPairs.mp h
      simp only [rest,List.mem_filter] at hx hy hz hu hw
      exact RegularFourLinks.no_triangle_two_fourths
        (different _ hx.1 _ hy.1 (by omega)) (different _ hx.1 _ hz.1 (by omega))
        (different _ hy.1 _ hz.1 (by omega))
        (regular _ _ _ _ (parts (parts (parts (parts yes).1).1).1).1)
        (regular _ _ _ _ (parts (parts (parts (parts yes).1).1).1).2)
        (regular _ _ _ _ (parts (parts (parts yes).1).1).2)
        (different _ hu.1 _ hw.1 (by omega)) (nz _ hu.1) (nz _ hw.1)
        (regular _ _ _ _ (parts (parts yes).1).2) (regular _ _ _ _ (parts yes).2)

private def score (f : Nat) (ss : List (List Nat)) := ss.countP (fun ms => ms.any (contains · f))

private theorem complete {blocks : List Nat} {f : Nat} (law : ∀ b∈blocks, contains b f=false)
    (ss : List (List Nat)) (need seen : Nat) (sub : contains seen f=true)
    (enough : need ≤ score f ss) : search blocks need seen ss=true := by
  induction ss generalizing need seen with
  | nil => simp [score] at enough; simp [search,enough]
  | cons h t ih =>
    have cap : score f t ≤ t.length := List.countP_le_length
    simp only [score,List.countP_cons] at enough
    change need ≤ score f t + _ at enough
    by_cases zero : need=0
    · simp [search,zero]
    have room : ¬ need>t.length+1 := by split at enough <;> omega
    simp only [search,beq_iff_eq,zero,↓reduceIte,room,Bool.or_eq_true,Bool.and_eq_true]
    by_cases small : need ≤ score f t
    · exact Or.inl ⟨by simpa using Nat.le_trans small cap,ih need seen sub small⟩
    · have yes : h.any (contains · f)=true := by
        cases hh : h.any (contains · f) <;> simp [hh] at enough ⊢ <;> omega
      obtain ⟨m,hm,hit⟩ := List.any_eq_true.mp yes
      have inside := join sub hit
      apply Or.inr
      apply List.any_eq_true.mpr
      refine ⟨m,hm,?_⟩
      simp only [Bool.and_eq_true,Bool.not_eq_true']
      constructor
      · apply List.any_eq_false.mpr
        intro b hb
        cases bs : contains b (seen ||| m)
        · decide
        · have invalid := trans bs inside
          rw [law b hb] at invalid
          contradiction
      · apply ih _ _ inside
        simp [yes] at enough
        omega

private def groups (g : Nat) := 
  let ss := (layouts.map (options g)).filter (fun ms => !ms.isEmpty)
  let single := fun m : List Nat => decide (m.length≤1)
  ss.filter single ++ ss.filter (fun m => !single m)

-- Compute the list once. Its equality with the three incidence templates is kernel checked.
private def laws : List Nat := eval% forbidden
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem laws_eq : laws=forbidden := by decide +kernel
private def blocksFor (gs : List (List Nat)) :=
  let possible := gs.foldl (fun acc ms => ms.foldl (· ||| ·) acc) 0
  laws.filter (contains · possible)
private def twelve (g : Nat) :=
  let gs := groups g
  search (blocksFor gs) 12 0 gs

set_option maxHeartbeats 0
set_option maxRecDepth 8192

-- Reify the finite inputs so the kernel need not unfold the same wedge list at every
-- search node. The two equalities and the final search are independently checked.
macro "check_packing " n:num : tactic => `(tactic|
  (let gs : List (List Nat) := eval% (groups $n)
   let bs : List Nat := eval% (blocksFor (groups $n))
   have hg : groups $n = gs := by decide +kernel
   have hb : blocksFor gs = bs := by decide +kernel
   change search (blocksFor (groups $n)) 12 0 (groups $n) = false
   rw [hg,hb]
   decide +kernel))

private theorem pack2940 : twelve 2940=false := by check_packing 2940
private theorem pack6780 : twelve 6780=false := by check_packing 6780
private theorem pack15468 : twelve 15468=false := by check_packing 15468
private theorem pack117928 : twelve 117928=false := by check_packing 117928
private theorem pack7090 : twelve 7090=false := by check_packing 7090
private theorem pack7796 : twelve 7796=false := by check_packing 7796
private theorem pack43704 : twelve 43704=false := by check_packing 43704
private theorem pack118056 : twelve 118056=false := by check_packing 118056
private theorem pack7092 : twelve 7092=false := by check_packing 7092
private theorem pack15532 : twelve 15532=false := by check_packing 15532
private theorem pack43689 : twelve 43689=false := by check_packing 43689
private theorem pack44330 : twelve 44330=false := by check_packing 44330
private theorem pack44596 : twelve 44596=false := by check_packing 44596
private theorem pack7804 : twelve 7804=false := by check_packing 7804
private theorem pack117944 : twelve 117944=false := by check_packing 117944
private theorem pack448048 : twelve 448048=false := by check_packing 448048
private theorem pack15796 : twelve 15796=false := by check_packing 15796
private theorem pack120376 : twelve 120376=false := by check_packing 120376
private theorem pack42218 : twelve 42218=false := by check_packing 42218
private theorem pack42228 : twelve 42228=false := by check_packing 42228
private theorem pack43811 : twelve 43811=false := by check_packing 43811
private theorem pack43813 : twelve 43813=false := by check_packing 43813
private theorem pack43818 : twelve 43818=false := by check_packing 43818
private theorem pack43828 : twelve 43828=false := by check_packing 43828
private theorem pack43832 : twelve 43832=false := by check_packing 43832
private theorem pack44148 : twelve 44148=false := by check_packing 44148
private theorem pack44202 : twelve 44202=false := by check_packing 44202
private theorem pack44404 : twelve 44404=false := by check_packing 44404
private theorem pack44408 : twelve 44408=false := by check_packing 44408
private theorem pack44728 : twelve 44728=false := by check_packing 44728
private theorem pack118072 : twelve 118072=false := by check_packing 118072

private theorem packing : exceptionalGraphs.all (fun g => !twelve g)=true := by
  simp [exceptionalGraphs,pack2940,pack6780,pack15468,pack117928,pack7090,pack7796,pack43704,pack118056,pack7092,pack15532,pack43689,pack44330,pack44596,pack7804,pack117944,pack448048,pack15796,pack120376,pack42218,pack42228,pack43811,pack43813,pack43818,pack43828,pack43832,pack44148,pack44202,pack44404,pack44408,pack44728,pack118072]

private theorem countGroups (g f : Nat) : score f (groups g) = layouts.countP (realized g f) := by
  unfold score groups
  rw [List.Perm.countP_eq _ (List.filter_append_perm _ _)]
  simp only [List.countP_filter,List.countP_map,Function.comp_def]
  apply List.countP_congr
  intro s _
  unfold realized
  cases options g s <;> simp

/-- In a least labeling, at most eleven wedges can simultaneously support a Piezas board.
The regular-four mask is shared by all wedges. Its three local obstructions are listed above. -/
theorem board_bound_eleven (g f : Nat) (hg : g<2^21) (hd : ∀ i∈verts, degree g i ≤ 4)
    (hc : ∀ i∈verts, ∀ j∈verts, i<j → commonCount g i j ≤ 2)
    (ht : ∀ i∈verts, ∀ j∈verts, i<j → adj g i j = true → commonCount g i j = 0)
    (least : ∀ e∈edgePairs, lowerSwap g e.1 e.2=false)
    (law : ∀ b∈forbidden, contains b f=false) : layouts.countP (realized g f) ≤ 11 := by
  rcases eleven_or_list g hg hd hc ht least with low|ex
  · exact Nat.le_trans (List.countP_mono_left (fun s _ => eligible_of_realized g f s)) low
  · by_contra hn
    have sc : 12 ≤ score f (groups g) := by rw [countGroups]; omega
    have yes := complete (blocks:=blocksFor (groups g)) (f:=f)
      (fun b hb => law b (laws_eq ▸ (List.mem_filter.mp hb).1)) (groups g) 12 0 (by simp [contains]) sc
    have no := List.all_eq_true.mp packing g ex
    change (!search (blocksFor (groups g)) 12 0 (groups g))=true at no
    rw [yes] at no
    contradiction

end FiveMarkBoardBound
