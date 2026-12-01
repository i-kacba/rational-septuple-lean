import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Lower bounds for the number of conic conditions in degenerate monomial designs.
The formal signed exponent list contains zero, the anchor, the five leaf labels, the
ten pair sums minus the anchor, and the negatives of the sixteen nonzero formal vectors. -/
namespace DesignRank

def forms {A : Type*} [AddCommGroup A] (e : Fin 6 → A) : Fin 33 → A :=
  ![0,
    e 0, e 1, e 2, e 3, e 4, e 5, e 1+e 2-e 0, e 1+e 3-e 0, e 1+e 4-e 0, e 1+e 5-e 0, e 2+e 3-e 0, e 2+e 4-e 0, e 2+e 5-e 0, e 3+e 4-e 0, e 3+e 5-e 0, e 4+e 5-e 0,
    -(e 0), -(e 1), -(e 2), -(e 3), -(e 4), -(e 5), -(e 1+e 2-e 0), -(e 1+e 3-e 0), -(e 1+e 4-e 0), -(e 1+e 5-e 0), -(e 2+e 3-e 0), -(e 2+e 4-e 0), -(e 2+e 5-e 0), -(e 3+e 4-e 0), -(e 3+e 5-e 0), -(e 4+e 5-e 0)]

abbrev E := Fin 6 → ℚ
def coordinate (i : Fin 6) : E := fun j => if j=i then 1 else 0
def exponent := forms coordinate

theorem forms_map {U W : Type*} [AddCommGroup U] [AddCommGroup W] (f : U →+ W) (e : Fin 6 → U)
    (i : Fin 33) : f (forms e i) = forms (fun j => f (e j)) i := by
  fin_cases i <;> simp [forms]

def evaluate (v : Fin 6 → ℤ) : E →ₗ[ℚ] ℚ := ∑ i : Fin 6, (v i : ℚ) • LinearMap.proj i

theorem eval_coordinate (v : Fin 6 → ℤ) (i : Fin 6) : evaluate v (coordinate i) = v i := by
  classical
  simp [evaluate,coordinate,LinearMap.sum_apply,mul_ite]

theorem eval_exp (v : Fin 6 → ℤ) (i : Fin 33) : evaluate v (exponent i) = ((forms v i : ℤ) : ℚ) := by
  calc
    _ = forms (fun j => evaluate v (coordinate j)) i := forms_map (evaluate v).toAddMonoidHom coordinate i
    _ = forms (fun j => (v j : ℚ)) i := by simp only [eval_coordinate]
    _ = _ := (forms_map (Int.castAddHom ℚ) v i).symm

theorem image_card_mono {U W : Type*} [DecidableEq U] [DecidableEq W] (f : Fin 33 → U) (g : Fin 33 → W)
    (fiber : ∀ i j, f i=f j → g i=g j) :
    (Finset.univ.image g).card ≤ (Finset.univ.image f).card := by
  classical
  let h : U → W := fun x => g (Function.invFun f x)
  have hg : h ∘ f=g := funext fun i => fiber _ _ Function.apply_invFun_apply
  rw [← hg,← Finset.image_image]
  exact Finset.card_image_le

theorem cover_bound {V : Type*} [AddCommGroup V] [DecidableEq V]
    (f : Fin 33 → V) (S : Finset V)
    (hS : ∀ i, f i=0 ∨ f i ∈ S ∨ -(f i)∈S) :
    (Finset.univ.image f).card ≤ 2*S.card+1 := by
  have sub : Finset.univ.image f ⊆ insert 0 (S ∪ S.image Neg.neg) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rcases hS i with h|h|h
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,neg_neg _⟩))
  have t := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have u := Finset.card_union_le S (S.image Neg.neg)
  have v : (S.image Neg.neg).card ≤ S.card := Finset.card_image_le
  omega

/-- A weight vector that distinguishes all 33 signed formal exponents. -/
def fullWeight : Fin 6 → ℤ := ![1,8,64,512,4096,32768]

/-- Killing the anchor leaves 31 signed exponents, distinguished by this weight. -/
def leafWeight : Fin 6 → ℤ := ![0,1,8,64,512,4096]

theorem formal_injective : Function.Injective exponent := by
  have hc : Function.Injective (forms fullWeight) := by decide
  intro i j eq
  have e := congrArg (evaluate fullWeight) eq
  rw [eval_exp,eval_exp,Int.cast_inj] at e
  exact hc e

def axis (i j : Fin 6) : ℤ := if j=i then 1 else 0

theorem exponent_at (k : Fin 33) (j : Fin 6) : exponent k j = ((forms (axis j) k : ℤ):ℚ) := by
  calc
    _ = forms (fun i => coordinate i j) k := forms_map (LinearMap.proj j : E →ₗ[ℚ] ℚ).toAddMonoidHom coordinate k
    _ = forms (fun i => ((axis j i:ℤ):ℚ)) k := by congr 1; funext i; simp [coordinate,axis,eq_comm]
    _ = _ := (forms_map (Int.castAddHom ℚ) (axis j) k).symm

def omitLeaf (i : Fin 5) := Finset.univ.filter fun k : Fin 33 => forms (axis i.succ) k=0

theorem omit_card (i : Fin 5) : (omitLeaf i).card=23 := by fin_cases i <;> decide

theorem leaf_count : (Finset.univ.image (forms leafWeight)).card=31 := by decide

/-- A monomial design of exponent rank at least five has at least 23 distinct signed
exponents counting zero. This holds without a bound on the integer exponents. -/
theorem signed_count {V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq V]
    (L : E →ₗ[ℚ] V) (hr : 5 ≤ Module.finrank ℚ (LinearMap.range L)) :
    23 ≤ (Finset.univ.image (fun i => L (exponent i))).card := by
  classical
  have rank := L.finrank_range_add_finrank_ker
  have six : Module.finrank ℚ E=6 := by simp [E]
  have one : Module.finrank ℚ (LinearMap.ker L) ≤ 1 := by omega
  obtain ⟨d,spans⟩ := (finrank_le_one_iff.mp one)
  let f := fun i => L (exponent i)
  have rel (k n : Fin 33) (eq : f k=f n) : ∃ s : ℚ, s • (d:E)=exponent k-exponent n := by
    let z : LinearMap.ker L := ⟨exponent k-exponent n,by change L _=0; rw [map_sub,sub_eq_zero]; exact eq⟩
    obtain ⟨s,hs⟩ := spans z
    exact ⟨s,congrArg Subtype.val hs⟩
  by_cases pivot : ∃ i : Fin 5, (d:E) i.succ ≠ 0
  · obtain ⟨i,hi⟩ := pivot
    have inj : Set.InjOn f (omitLeaf i) := by
      intro j hj k hk eq
      have zj := (Finset.mem_filter.mp hj).2
      have zk := (Finset.mem_filter.mp hk).2
      obtain ⟨s,hs⟩ := rel j k eq
      have e := congrFun hs i.succ
      change s*(d:E) i.succ=exponent j i.succ-exponent k i.succ at e
      rw [exponent_at,exponent_at,zj,zk,sub_self] at e
      have z := (mul_eq_zero.mp e).resolve_right hi
      rw [z,zero_smul] at hs
      exact formal_injective (sub_eq_zero.mp hs.symm)
    change 23 ≤ (Finset.univ.image f).card
    rw [← omit_card i,← Finset.card_image_of_injOn inj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
  · push Not at pivot
    have zd : evaluate leafWeight (d:E)=0 := by
      have z1 : (d:E) 1=0 := pivot 0
      have z2 : (d:E) 2=0 := pivot 1
      have z3 : (d:E) 3=0 := pivot 2
      have z4 : (d:E) 4=0 := pivot 3
      have z5 : (d:E) 5=0 := pivot 4
      simp [evaluate,leafWeight,Fin.sum_univ_succ,z1,z2,z3,z4,z5]
    have fib : ∀ i j, f i=f j → forms leafWeight i=forms leafWeight j := by
      intro i j eq
      obtain ⟨s,hs⟩ := rel i j eq
      have w := congrArg (evaluate leafWeight) hs
      simp only [map_smul,map_sub,zd,smul_zero,eval_exp] at w
      exact_mod_cast (sub_eq_zero.mp w.symm)
    have bound := image_card_mono f (forms leafWeight) fib
    rw [leaf_count] at bound
    exact le_trans (by decide : 23 ≤ 31) bound

/-- N ≥ 11, hence excess N−2r is positive for every rank-five septuple design.
S can store either representative for each nonzero exponent up to inversion. -/
theorem rank_five_no_zero_excess {V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq V]
    (L : E →ₗ[ℚ] V) (hr : Module.finrank ℚ (LinearMap.range L)=5) (S : Finset V)
    (cover : ∀ i, L (exponent i)=0 ∨ L (exponent i)∈S ∨ -L (exponent i)∈S) : 11 ≤ S.card := by
  have a := signed_count L hr.ge
  have b := cover_bound _ S cover
  omega


/-- At full rank six all sixteen nonzero formal conditions survive inversion. -/
theorem rank_six_needs_sixteen {V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq V]
    (L : E →ₗ[ℚ] V) (hr : Module.finrank ℚ (LinearMap.range L)=6) (S : Finset V)
    (cover : ∀ i, L (exponent i)=0 ∨ L (exponent i)∈S ∨ -L (exponent i)∈S) : 16 ≤ S.card := by
  have rank := L.finrank_range_add_finrank_ker
  have six : Module.finrank ℚ E=6 := by simp [E]
  have zero : Module.finrank ℚ (LinearMap.ker L)=0 := by omega
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)
  have big := Finset.card_image_of_injective Finset.univ (inj.comp formal_injective)
  have bound := cover_bound (fun i => L (exponent i)) S cover
  change (Finset.univ.image (fun i => L (exponent i))).card = 33 at big
  omega

end DesignRank
