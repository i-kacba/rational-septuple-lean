import Disproof.FiveMarkBoardBound

/-! Choosing a numbering and counting distinct boards without a least-labeling assumption. -/
namespace SevenLabelBoards

open QuintupleGraphBounds FiveMarkBoardBound

private def word : List Bool → Nat
  | [] => 0
  | b::t => b.toNat + 2*word t

private theorem readWord (l : List Bool) (k : Nat) :
    (word l).testBit k = l[k]?.getD false := by
  induction l generalizing k with
  | nil => simp [word]
  | cons b t ih =>
    cases k with
    | zero => cases b <;> simp [word,Nat.add_mod]
    | succ k =>
      rw [Nat.testBit_succ]
      simp only [word,List.getElem?_cons_succ]
      have h : (b.toNat+2*word t)/2 = word t := by cases b <;> simp <;> omega
      rw [h,ih]

private theorem word_lt (l : List Bool) : word l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b t ih => cases b <;> simp [word,Nat.pow_succ] <;> omega

private def weight : List Bool → Nat
  | [] => 0
  | b::t => b.toNat*2^t.length+weight t

private theorem small (l : List Bool) : weight l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b t ih => cases b <;> simp [weight,Nat.pow_succ] <;> omega

private theorem lower_weight (l : List (Bool×Bool)) (h : lexLess l=true) :
    weight (l.map Prod.fst) < weight (l.map Prod.snd) := by
  induction l with
  | nil => simp [lexLess] at h
  | cons xy t ih =>
    obtain ⟨x,y⟩ := xy
    have low := small (t.map Prod.fst)
    simp only [List.length_map] at low
    cases x <;> cases y
    · simpa [weight] using ih (by simpa [lexLess] using h)
    · simp [weight]; omega
    · simp [lexLess] at h
    · simpa [weight] using ih (by simpa [lexLess] using h)

private def idx (n : Nat) : Fin 7 := Fin.ofNat 7 n
abbrev Edge := Fin 7 → Fin 7 → Bool
abbrev Labeling := Equiv.Perm (Fin 7)

def code (E : Edge) (σ : Labeling) := word (edgePairs.map fun (i,j) => E (σ (idx i)) (σ (idx j)))

private theorem address : ∀ i j : Fin 7, i<j → edgePairs[slot i.val j.val]? = some (i.val,j.val) := by
  decide +kernel
private theorem width : edgePairs.length=21 := by decide +kernel
private theorem bounded : ∀ e∈edgePairs, e.1<7 ∧ e.2<7 := by decide +kernel

private theorem readCode (E : Edge) (sym : ∀ a b, E a b=E b a) (diag : ∀ a, E a a=false)
    (σ : Labeling) (i j : Nat) (hi : i<7) (hj : j<7) :
    adj (code E σ) i j = E (σ (idx i)) (σ (idx j)) := by
  have I : (idx i).val = i := Nat.mod_eq_of_lt hi
  have J : (idx j).val = j := Nat.mod_eq_of_lt hj
  change (if i < j then (code E σ).testBit (slot i j) else
    if j < i then (code E σ).testBit (slot j i) else false) = _
  split
  · rename_i h
    have a := address (idx i) (idx j) (by change (idx i).val < (idx j).val; omega)
    rw [I,J] at a
    simp [code,readWord,List.getElem?_map,a]
  · split
    · rename_i h
      have a := address (idx j) (idx i) (by change (idx j).val < (idx i).val; omega)
      rw [I,J] at a
      simp [code,readWord,List.getElem?_map,a,sym]
    · have h : i=j := by omega
      simp [h,diag]

private def swapped (a b x : Nat) := if x=a then b else if x=b then a else x

private theorem swap_idx (a b x : Nat) (ha : a<7) (hb : b<7) (hx : x<7) :
    idx (swapped a b x) = Equiv.swap (idx a) (idx b) (idx x) := by
  have eq (m n : Nat) (hm : m<7) (hn : n<7) : idx m = idx n ↔ m=n := by
    rw [Fin.ext_iff]; exact (by change m%7=n%7 ↔ _; simp [Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn])
  simp only [swapped,Equiv.swap_apply_def,eq x a hx ha,eq x b hx hb]
  split_ifs <;> rfl

private def signature (E : Edge) (σ : Labeling) := edgePairs.reverse.map fun (i,j) => E (σ (idx i)) (σ (idx j))

private theorem minimum {α : Type} [Nonempty α] (f : α → Nat) : ∃ x, ∀ y, f x ≤ f y := by
  classical
  have ex : ∃ n, ∃ x, f x=n := ⟨_,Classical.arbitrary α,rfl⟩
  obtain ⟨x,hx⟩ := Nat.find_spec ex
  exact ⟨x, fun y => hx ▸ Nat.find_min' ex (show ∃ z, f z=f y from ⟨y,rfl⟩)⟩

attribute [local irreducible] QuintupleGraphBounds.edgePairs code

private theorem compare (E : Edge) (sym : ∀ a b, E a b=E b a) (diag : ∀ a, E a a=false)
    (σ : Labeling) (a b : Nat) (ha : a<7) (hb : b<7) :
    let τ := (Equiv.swap (idx a) (idx b)).trans σ
    lowerSwap (code E σ) a b = lexLess (edgePairs.reverse.map fun (i,j) =>
      (E (τ (idx i)) (τ (idx j)),E (σ (idx i)) (σ (idx j)))) := by
  dsimp only
  unfold lowerSwap
  apply congrArg lexLess
  apply List.map_congr_left
  intro ij hij
  obtain ⟨hi,hj⟩ := bounded ij (List.mem_reverse.mp hij)
  have sw_lt (i : Nat) (hi : i<7) : swapped a b i<7 := by unfold swapped; split_ifs <;> assumption
  change (adj (code E σ) (swapped a b ij.1) (swapped a b ij.2),adj (code E σ) ij.1 ij.2) = _
  rw [readCode E sym diag _ _ _ (sw_lt _ hi) (sw_lt _ hj),readCode E sym diag _ _ _ hi hj]
  rw [swap_idx _ _ _ ha hb hi,swap_idx _ _ _ ha hb hj]
  rfl

/-- Every loopless symmetric relation on seven labels admits one of the least labelings
required by the packed graph certificate. -/
theorem least_labeling (E : Edge) (sym : ∀ a b, E a b=E b a) (diag : ∀ a, E a a=false) :
    ∃ σ : Labeling, ∀ e∈edgePairs, lowerSwap (code E σ) e.1 e.2=false := by
  obtain ⟨σ,min⟩ := minimum (fun σ : Labeling => weight (signature E σ))
  refine ⟨σ,fun e he => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro less
  obtain ⟨ha,hb⟩ := bounded e he
  rw [compare E sym diag σ _ _ ha hb] at less
  let τ := (Equiv.swap (idx e.1) (idx e.2)).trans σ
  have H := lower_weight _ less
  apply (not_lt_of_ge (min τ))
  simpa only [signature,List.map_map,Function.comp_def,τ] using H

/-- Count a family of distinct boards by the distinct wedges it realizes in each labeling.
The hypotheses are the omission-graph restrictions, together with the actual regular-four
mask and the induced matching at each marked board. No choice of input labeling is required. -/
theorem global_eleven (E : Edge) (sym : ∀ i j, E i j=E j i) (diag : ∀ i, E i i=false)
    (f : Labeling → Nat) (n : Nat) (mark : Labeling → Fin n → Layout)
    (hd : ∀ σ i, i∈verts → degree (code E σ) i ≤ 4)
    (hc : ∀ σ i, i∈verts → ∀ j∈verts, i<j → commonCount (code E σ) i j ≤ 2)
    (ht : ∀ σ i, i∈verts → ∀ j∈verts, i<j → adj (code E σ) i j=true → commonCount (code E σ) i j=0)
    (law : ∀ σ b, b∈forbidden → contains b (f σ)=false)
    (inj : ∀ σ, Function.Injective (mark σ))
    (uses : ∀ σ b, mark σ b∈layouts ∧ realized (code E σ) (f σ) (mark σ b)=true) :
    n ≤ 11 := by
  classical
  obtain ⟨σ,least⟩ := least_labeling E sym diag
  have width : code E σ<2^21 := by
    have H := word_lt (edgePairs.map fun (i,j) => E (σ (idx i)) (σ (idx j)))
    simpa only [code,List.length_map,SevenLabelBoards.width] using H
  have cap := board_bound_eleven (code E σ) (f σ) width (hd σ) (hc σ) (ht σ) least (law σ)
  let ls := layouts.filter (realized (code E σ) (f σ))
  let embed : Fin n → {s // s∈ls.toFinset} := fun b => ⟨mark σ b, by simpa [ls] using uses σ b⟩
  have H := Fintype.card_le_of_injective embed (fun i j h => inj σ (congrArg Subtype.val h))
  have card : n ≤ ls.toFinset.card := by simpa only [Fintype.card_fin,Fintype.card_coe] using H
  exact (card.trans (List.toFinset_card_le ls)).trans (by simpa only [List.countP_eq_length_filter] using cap)

end SevenLabelBoards
