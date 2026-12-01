import Lean

/-! Exact finite graph bounds. Bit j of a truth table belongs to the graph encoded by j.
Sorting Boolean columns gives all cardinality thresholds simultaneously. Both the
interpretation of the columns and the finite computation are checked by the kernel. -/
namespace QuintupleGraphBounds

private def column : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, k => if k=n then (2^(2^n)-1) <<< (2^n)
    else let v := column n k; v ||| (v <<< (2^n))

private theorem readColumn (n k j : Nat) :
    (column n k).testBit j = (decide (j < 2^n) && j.testBit k) := by
  induction n generalizing j with
  | zero =>
    by_cases h : j=0
    · simp [column,h]
    · simp [column,show ¬ j<1 by omega]
  | succ n ih =>
    by_cases lo : j<2^n
    · have hlt : j<2^(n+1) := by rw [Nat.pow_succ]; omega
      by_cases eq : k=n
      · subst k; simp [column,hlt,Nat.testBit_lt_two_pow lo] <;> omega
      · simp [column,eq,lo,ih,hlt] <;> omega
    · by_cases hi : j < 2^(n+1)
      · have d : j-2^n < 2^n := by rw [Nat.pow_succ] at hi; omega
        by_cases eq : k=n
        · subst k; simp [column,d,hi,show j ≥ 2^n by omega,
            Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) hi]
        · have bit : (j-2^n).testBit k=j.testBit k := by
            by_cases hk : k<n
            · have := Nat.testBit_two_pow_add_gt hk (j-2^n)
              rw [show 2^n+(j-2^n)=j by omega] at this
              exact this.symm
            · have huge : 2^(n+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.testBit_lt_two_pow (show j-2^n<2^k by omega),Nat.testBit_lt_two_pow (by omega)]
          simp [column,eq,lo,hi,ih,d,bit,show j≥2^n by omega]
      · have d : ¬ j-2^n < 2^n := by rw [Nat.pow_succ] at hi; omega
        by_cases eq : k=n <;> simp [column,eq,lo,hi,ih,d]

private def pushBit (x : Nat) : List Nat → List Nat
  | [] => [x]
  | h::t => (x ||| h)::pushBit (x &&& h) t

private def tiers : List Nat → List Nat
  | [] => []
  | x::xs => pushBit x (tiers xs)

private def insertBit (x : Bool) : List Bool → List Bool
  | [] => [x]
  | h::t => (x || h)::insertBit (x && h) t

private theorem readPush (j x : Nat) (t : List Nat) :
    (pushBit x t).map (fun v => v.testBit j) =
    insertBit (x.testBit j) (t.map fun v => v.testBit j) := by
  induction t generalizing x with
  | nil => simp [pushBit,insertBit]
  | cons h t ih => simp [pushBit,insertBit,ih]

private theorem insertFalse (t : List Bool) : insertBit false t = t ++ [false] := by
  induction t with
  | nil => rfl
  | cons h t ih => simp [insertBit,ih]

private theorem replicateSnoc (n : Nat) (b : Bool) : List.replicate n b ++ [b] = b :: List.replicate n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

private theorem insertTrue (m n : Nat) :
    insertBit true (List.replicate m true ++ List.replicate n false) =
    List.replicate (m+1) true ++ List.replicate n false := by
  induction m with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => simp [List.replicate_succ, insertBit,insertFalse,replicateSnoc]
  | succ m ih => simpa [List.replicate_succ,insertBit] using congrArg (true::·) ih

private theorem readTiers (xs : List Nat) (j : Nat) :
    (tiers xs).map (fun v => v.testBit j) =
      List.replicate (xs.countP fun v => v.testBit j) true ++
      List.replicate (xs.countP fun v => !v.testBit j) false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tiers,readPush,ih,List.countP_cons]
    cases h : x.testBit j <;> simp [insertFalse,insertTrue,List.append_assoc,
      List.replicate_succ,replicateSnoc]

private def over (k : Nat) (xs : List Nat) := (tiers xs)[k]?.getD 0

private theorem readOver (k : Nat) (xs : List Nat) (j : Nat) :
    (over k xs).testBit j = decide (k < xs.countP fun v => v.testBit j) := by
  have H := congrArg (fun t : List Bool => t[k]?.getD false) (readTiers xs j)
  simp only [List.getElem?_map,List.getElem?_append,List.length_replicate] at H
  by_cases P : k < xs.countP (fun v => v.testBit j) <;>
    by_cases Q : k - xs.countP (fun v => v.testBit j) < xs.countP (fun v => !v.testBit j) <;>
    cases h : (tiers xs)[k]? <;> simpa [over,h,P,Q,List.getElem?_replicate] using H

private def unionBits : List Nat → Nat
  | [] => 0
  | x::xs => x ||| unionBits xs

private theorem readUnion (j : Nat) (xs : List Nat) :
    (unionBits xs).testBit j = xs.any (fun n => n.testBit j) := by
  induction xs <;> simp [unionBits, *]

def verts := List.range 7
def slots := List.range 21
def slot (i j : Nat) := i*(13-i)/2+j-i-1
private def pair (f : Nat → α) (zero : α) (i j : Nat) :=
  if i<j then f (slot i j) else if j<i then f (slot j i) else zero
def adj (g i j : Nat) := pair (g.testBit ·) false i j
private def entry (i j : Nat) := pair (column 21) 0 i j
private theorem readEntry (g : Nat) (hg : g<2^21) (i j : Nat) :
    (entry i j).testBit g = adj g i j := by
  unfold entry adj pair
  by_cases h : i<j <;> by_cases k : j<i <;> simp [h,k,readColumn,hg]

private def incident (i : Nat) := verts.map (entry i)
private def common (i j : Nat) := verts.map (fun k => entry i k &&& entry j k)
private def high (d : Nat) (i : Nat) := over d (incident i)
private def bad := unionBits (verts.map fun i =>
  high 4 i ||| unionBits (verts.map fun j =>
    if i<j then over 2 (common i j) ||| (entry i j &&& unionBits (common i j)) else 0))
private def manyEdges := over 9 (slots.map (column 21))
private def tripleBits := verts.flatMap fun i => [high 2 i, high 3 i, high 3 i, high 3 i]
private def wedgeBits := verts.flatMap fun i => [high 1 i, high 2 i, high 2 i, high 3 i, high 3 i, high 3 i]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 3000000 in
private theorem census : bad ||| (manyEdges ||| over 6 tripleBits ||| over 16 wedgeBits) = bad := by
  decide +kernel

def degree (g i : Nat) := verts.countP (adj g i)
def commonCount (g i j : Nat) := verts.countP fun k => adj g i k && adj g j k

def edgeCount (g : Nat) := slots.countP (g.testBit ·)
def starsAt (d : Nat) := d*(d-1)*(d-2)/6
def wedgesAt (d : Nat) := d*(d-1)/2
def stars (g : Nat) := (verts.map fun i => starsAt (degree g i)).sum
def wedges (g : Nat) := (verts.map fun i => wedgesAt (degree g i)).sum

private theorem readHigh {g : Nat} (hg : g<2^21) (n i : Nat) :
    (high n i).testBit g = decide (n < degree g i) := by
  simp [high,incident,readOver,List.countP_map,Function.comp_def,degree,readEntry g hg] <;> rfl

private theorem readBad (g : Nat) (hg : g<2^21) (hd : ∀ i∈verts, degree g i ≤ 4)
    (hc : ∀ i∈verts, ∀ j∈verts, i<j → commonCount g i j ≤ 2)
    (ht : ∀ i∈verts, ∀ j∈verts, i<j → adj g i j = true → commonCount g i j = 0) :
    bad.testBit g=false := by
  have C (i j : Nat) : (common i j).countP (fun n => n.testBit g) = commonCount g i j := by
    simp [common,commonCount,Function.comp_def,readEntry g hg]
  have C₀ (i j : Nat) (hz : commonCount g i j=0) :
      (unionBits (common i j)).testBit g=false := by
    rw [readUnion,List.any_eq_false]
    exact List.countP_eq_zero.mp ((C i j).trans hz)
  rw [bad,readUnion,List.any_map,List.any_eq_false]
  intro i hi
  have low : ¬4<degree g i := by have := hd i hi; omega
  have inner : (unionBits (verts.map fun j =>
      if i<j then over 2 (common i j) ||| (entry i j &&& unionBits (common i j)) else 0)).testBit g=false := by
    rw [readUnion,List.any_map,List.any_eq_false]
    intro j hj
    by_cases ij : i<j
    · have codeg := hc i hi j hj ij
      cases e : adj g i j <;> simp [Function.comp_def,ij,readOver,C,readEntry g hg,e,
        show ¬2<commonCount g i j by omega, *] <;>
        exact C₀ i j (ht i hi j hj ij e)
    · simp [Function.comp_def,ij]
  simpa [Function.comp_def,Nat.testBit_or,readHigh hg,low] using inner

private theorem starCount {g : Nat} (hg : g<2^21) (hd : ∀ i∈verts, degree g i ≤ 4) : tripleBits.countP (fun n => n.testBit g) = stars g := by
  rw [tripleBits,List.countP_flatMap,stars]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have L := hd i hi
  have D : degree g i=0 ∨ degree g i=1 ∨ degree g i=2 ∨ degree g i=3 ∨ degree g i=4 := by omega
  rcases D with h|h|h|h|h <;> simp [Function.comp_def,List.countP_cons,readHigh hg,h,starsAt]

/-- Every graph on seven labels with these three local restrictions has at most nine edges,
six three-leaf stars and sixteen two-leaf wedges. An unordered edge uses one of 21 bits. -/
theorem bounds (g : Nat) (hg : g<2^21) (hd : ∀ i∈verts, degree g i ≤ 4)
    (hc : ∀ i∈verts, ∀ j∈verts, i<j → commonCount g i j ≤ 2)
    (ht : ∀ i∈verts, ∀ j∈verts, i<j → adj g i j = true → commonCount g i j = 0) :
    edgeCount g ≤ 9 ∧ stars g ≤ 6 ∧ wedges g ≤ 16 := by
  have no := readBad g hg hd hc ht
  have eq := congrArg (fun t : Nat => t.testBit g) census
  simp only [Nat.testBit_or,no,Bool.false_or,Bool.or_eq_false_iff] at eq
  have e9 := eq.1.1
  have s6 := eq.1.2
  have w16 := eq.2
  have sumStars := starCount hg hd
  have sumWedges : wedgeBits.countP (fun n => n.testBit g) = wedges g := by
    rw [wedgeBits,List.countP_flatMap,wedges]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have L := hd i hi
    have D : degree g i=0 ∨ degree g i=1 ∨ degree g i=2 ∨ degree g i=3 ∨ degree g i=4 := by omega
    rcases D with h|h|h|h|h <;> simp [Function.comp_def,List.countP_cons,readHigh hg,h,wedgesAt]
  exact ⟨by simpa [manyEdges,readOver,readColumn,hg,edgeCount,Function.comp_def] using e9,
    by simpa [readOver,sumStars] using s6, by simpa [readOver,sumWedges] using w16⟩

private def exceedsEight := over 8 (slots.map (column 21))
private def excess := (over 5 tripleBits &&& ( (2^(2^21)-1) ^^^ exceedsEight)) |||
  (exceedsEight &&& (( (2^(2^21)-1) ^^^ over 3 tripleBits) |||
    (over 4 tripleBits &&& ((2^(2^21)-1) ^^^ over 5 tripleBits))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 3000000 in
private theorem saturatedCensus : bad ||| excess=bad := by decide +kernel

/-- Six DKMS stars force exactly nine regular quintuple edges. Nine edges in turn
force either four or six stars. This holds in every labeling. -/
theorem extremal_counts (g : Nat) (hg : g<2^21) (hd : ∀ i∈verts, degree g i ≤ 4)
    (hc : ∀ i∈verts, ∀ j∈verts, i<j → commonCount g i j ≤ 2)
    (ht : ∀ i∈verts, ∀ j∈verts, i<j → adj g i j = true → commonCount g i j = 0) :
    (stars g=6 → edgeCount g=9) ∧ (edgeCount g=9 → stars g=4 ∨ stars g=6) := by
  have B := readBad g hg hd hc ht
  have b := bounds g hg hd hc ht
  have e := congrArg (fun t : Nat => t.testBit g) saturatedCensus
  have bits : (slots.map (column 21)).countP (fun n => n.testBit g) = edgeCount g := by
    simp [readColumn,hg,edgeCount,Function.comp_def]
  simp [excess,exceedsEight,readOver,bits,starCount hg hd,hg,B] at e
  omega

/-- A wedge and the four remaining labels, in order. The order fixes the three pairings. -/
structure Layout where
  center : Nat
  left : Nat
  right : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def layouts : List Layout := verts.flatMap fun i => verts.flatMap fun x => verts.flatMap fun y =>
  if x < y && x != i && y != i then
    match verts.filter (fun v => v != i && v != x && v != y) with
    | [a,b,c,d] => [⟨i,x,y,a,b,c,d⟩]
    | _ => []
  else []

/-- A Piezas matching would force the four outside a triple to be regular. Two
omission edges inside the triple would give that four two nonzero regular fifths. -/
private def twoEdges (i x y : Nat) :=
  over 1 [entry i x, entry i y, entry x y]
private def allLanes := 2^(2^21)-1
private def permitted (i a b c d : Nat) :=
  allLanes ^^^ (twoEdges i a b ||| twoEdges i c d)
private def possible (s : Layout) := entry s.center s.left &&& entry s.center s.right &&&
  (permitted s.center s.a s.b s.c s.d ||| permitted s.center s.a s.c s.b s.d |||
   permitted s.center s.a s.d s.b s.c)

def fewEdges (g i a b : Nat) :=
  decide ([adj g i a, adj g i b, adj g a b].countP id ≤ 1)
def eligible (g : Nat) (s : Layout) := adj g s.center s.left && adj g s.center s.right &&
  ((fewEdges g s.center s.a s.b && fewEdges g s.center s.c s.d) ||
   (fewEdges g s.center s.a s.c && fewEdges g s.center s.b s.d) ||
   (fewEdges g s.center s.a s.d && fewEdges g s.center s.b s.c))

private theorem readPossible {g : Nat} (hg : g < 2 ^ 21) (s : Layout) :
    (possible s).testBit g = eligible g s := by
  have negate (v : Nat) : (!decide (1<v)) = decide (v≤1) := by
    by_cases h : 1<v
    · simp [h,show ¬v≤1 by omega]
    · simp [h,show v≤1 by omega]
  have P (i a b c d : Nat) : (permitted i a b c d).testBit g =
      (fewEdges g i a b && fewEdges g i c d) := by
    simp [permitted,allLanes, Nat.testBit_xor, Nat.testBit_or, hg, twoEdges,readOver,
      fewEdges,List.countP_cons,readEntry g hg, Bool.not_or,negate]
  simp [possible,eligible,P,readEntry g hg]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 3000000 in
private theorem boardCensus : bad ||| over 15 (layouts.map possible) = bad := by decide +kernel

/-- At most fifteen wedges admit a pairing whose two forced regular quadruples
pass the regular-sibling exclusion. Thus this counts an upper bound on realized boards. -/
theorem board_bound (g : Nat) (hg : g<2^21) (hd : ∀ i∈verts, degree g i ≤ 4)
    (hc : ∀ i∈verts, ∀ j∈verts, i<j → commonCount g i j ≤ 2)
    (ht : ∀ i∈verts, ∀ j∈verts, i<j → adj g i j = true → commonCount g i j = 0) :
    layouts.countP (eligible g) ≤ 15 := by
  have no := readBad g hg hd hc ht
  have eq := congrArg (fun t : Nat => t.testBit g) boardCensus
  simpa [Nat.testBit_or,no,readOver,readPossible hg,Function.comp_def] using eq

/-! The seven labels may be chosen so the reversed list of 21 edge bits is
lexicographically least under relabeling. In particular no transposition lowers it. -/
def edgePairs : List (Nat × Nat) :=
  verts.flatMap fun i => (verts.filter fun j => i<j).map fun j => (i,j)

private def exchange (a b x : Nat) := if x=a then b else if x=b then a else x

def lexLess : List (Bool × Bool) → Bool
  | [] => false
  | (x,y)::rest => (!x && y) || ((x == y) && lexLess rest)

def lowerSwap (g a b : Nat) := lexLess (edgePairs.reverse.map fun (i,j) =>
  (adj g (exchange a b i) (exchange a b j), adj g i j))

private def lexColumns : List (Nat × Nat) → Nat
  | [] => 0
  | (x,y)::rest => ((allLanes ^^^ x) &&& y) ||| ((allLanes ^^^ (x ^^^ y)) &&& lexColumns rest)

private theorem readLex {g : Nat} (hg : g<2^21) (xs : List (Nat × Nat)) :
    (lexColumns xs).testBit g = lexLess (xs.map fun (x,y) => (x.testBit g,y.testBit g)) := by
  induction xs with
  | nil => simp [lexLess, lexColumns]
  | cons pair t ih =>
    obtain ⟨x,y⟩ := pair
    simp only [lexColumns,List.map_cons,lexLess,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,ih]
    have full : allLanes.testBit g=true := by simp [allLanes,hg]
    rw [full]
    cases x.testBit g <;> cases y.testBit g <;> simp

private def lowerColumns (a b : Nat) := lexColumns (edgePairs.reverse.map fun (i,j) =>
  (entry (exchange a b i) (exchange a b j),entry i j))
private def lower := unionBits (edgePairs.map fun (a,b) => lowerColumns a b)

private theorem readLower {g : Nat} (hg : g<2^21) (a b : Nat) :
    (lowerColumns a b).testBit g = lowerSwap g a b := by
  simp [lowerColumns,readLex hg,lowerSwap,List.map_map,Function.comp_def,readEntry g hg]

def exceptionalGraphs : List Nat :=
  [2940,6780,15468,117928,7090,7796,43704,118056,7092,15532,43689,44330,44596,
   7804,117944,448048,15796,120376,42218,42228,43811,43813,43818,43828,43832,44148,44202,
   44404,44408,44728,118072]
private def exceptions := unionBits (exceptionalGraphs.map fun v => (1:Nat) <<< v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 3000000 in
private theorem cover : (bad ||| lower ||| exceptions) ||| over 11 (layouts.map possible) =
    (bad ||| lower ||| exceptions) := by decide +kernel

/-- In a least labeling, at most eleven wedges are eligible except at the listed encodings. -/
theorem eleven_or_list (g : Nat) (hg : g<2^21) (hd : ∀ i∈verts, degree g i ≤ 4)
    (hc : ∀ i∈verts, ∀ j∈verts, i<j → commonCount g i j ≤ 2)
    (ht : ∀ i∈verts, ∀ j∈verts, i<j → adj g i j = true → commonCount g i j = 0)
    (least : ∀ e∈edgePairs, lowerSwap g e.1 e.2=false) :
    layouts.countP (eligible g) ≤ 11 ∨ g ∈ exceptionalGraphs := by
  have B := readBad g hg hd hc ht
  have L : lower.testBit g=false := by
    rw [lower,readUnion,List.any_map,List.any_eq_false]
    intro e he
    simpa [Function.comp_def,readLower hg] using least e he
  by_cases ex : g ∈ exceptionalGraphs
  · exact Or.inr ex
  · have E : exceptions.testBit g=false := by
      rw [exceptions,readUnion,List.any_map,List.any_eq_false]
      intro e he
      have n : g≠e := by intro h; exact ex (h ▸ he)
      have E := Nat.testBit_two_pow_of_ne (Ne.symm n)
      simpa [Function.comp_def,Nat.shiftLeft_eq,E]
    have H := congrArg (fun t:Nat => t.testBit g) cover
    exact Or.inl (by simpa [Nat.testBit_or,B,L,E,readOver,readPossible hg,Function.comp_def] using H)

end QuintupleGraphBounds
