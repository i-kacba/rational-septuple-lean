import Mathlib

/-! Degree of a moving coordinate on a rational base with one or two constant anchors. -/
namespace FunctionFieldAnchors
open Polynomial IntermediateField
open scoped IntermediateField

variable {K : Type*} [Field K] [CharZero K]
local notation "RF" => RatFunc K
noncomputable def deg (f : RF) := max f.num.natDegree f.denom.natDegree

/-- Substitution of a nonconstant rational parameter multiplies degrees. -/
private theorem map_degree_dvd (f : RF) (φ : RF →ₐ[K] RF) : deg f ∣ deg (φ f) := by
  let L := (⊤ : IntermediateField K RF).map φ
  have sub : (K⟮f⟯).map φ ≤ L := IntermediateField.map_mono φ le_top
  have rel := IntermediateField.relfinrank_map_map K⟮f⟯ ⊤ φ
  rw [IntermediateField.relfinrank_top_right,RatFunc.finrank_eq_max_natDegree] at rel
  have h := IntermediateField.relfinrank_mul_finrank_top sub
  rw [show (K⟮f⟯).map φ = K⟮φ f⟯ by simp [IntermediateField.adjoin_map]] at h
  change IntermediateField.relfinrank ((K⟮f⟯).map φ) L = deg f at rel
  rw [show (K⟮f⟯).map φ = K⟮φ f⟯ by simp [IntermediateField.adjoin_map]] at rel
  exact ⟨_,by simpa [rel,deg,RatFunc.finrank_eq_max_natDegree] using h.symm⟩

private noncomputable def substAt (s : RF) (h : ¬∃ c, s=RatFunc.C c) : RF →ₐ[K] RF :=
  (K⟮s⟯).val.comp (RatFunc.algEquivOfTranscendental s (s.transcendental_of_ne_C h)).toAlgHom

private theorem subst_X (s : RF) (h : ¬∃ c, s=RatFunc.C c) : substAt s h RatFunc.X=s := by
  simp [substAt]

private theorem deg_const (c : K) : deg (RatFunc.C c) = 0 := by
  rw [deg,RatFunc.num_C,RatFunc.denom_C,natDegree_C,natDegree_one,Nat.max_self]

theorem one_anchor {a : K} (ha : a≠0) {x : RF} (edge : IsSquare (1+RatFunc.C a*x)) :
    2 ∣ deg x := by
  obtain ⟨w,hw⟩ := edge
  let P : K[X] := C a⁻¹*(X^2-1)
  have hm : RatFunc.C a ≠ 0 := (_root_.map_ne_zero (RatFunc.C (K:=K))).mpr ha
  have eq : x=(RatFunc.C a)⁻¹*(w^2-1) := by field_simp; linear_combination hw
  by_cases con : ∃ c, w=RatFunc.C c
  · obtain ⟨c,rfl⟩ := con
    rw [eq,show (RatFunc.C a)⁻¹*((RatFunc.C c)^2-1)=RatFunc.C (a⁻¹*(c^2-1)) by simp]
    rw [deg_const]; exact dvd_zero _
  let φ := substAt w con
  have e : φ (algebraMap K[X] RF P) = x := by
    rw [eq]; simp [P,φ,subst_X,← RatFunc.algebraMap_eq_C]
  have d : deg (algebraMap K[X] RF P)=2 := by
    have n : (X^2-(1:K[X])).natDegree=2 := by simpa using (natDegree_X_pow_sub_C (r:=(1:K)) (n:=2))
    rw [deg,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,natDegree_one,Nat.max_zero]
    exact (natDegree_C_mul (inv_ne_zero ha)).trans n
  rw [← e,← d]; exact map_degree_dvd _ _

private def coord {L : Type*} [Field L] (a k t : L) :=
  (-4/a)*t*(t-1)*(t-k)/(t^2-k)^2

/-- The two square roots give the conic parameter t=(v-1)/(u-1). -/
theorem conic_parameter {L : Type*} [Field L] [CharZero L] {a k x u v : L}
    (ha : a≠0) (hk : k≠0) (hk1 : k≠1) (hx : x≠0)
    (hu : 1+a*x=u*u) (hv : 1+k*a*x=v*v) :
    ∃ t, t^2≠k ∧ x=coord a k t := by
  have hu1 : u-1≠0 := by
    intro e; have eu := sub_eq_zero.mp e
    rw [eu,mul_one] at hu
    exact (mul_ne_zero ha hx) (by linear_combination hu)
  let t := (v-1)/(u-1)
  have slope : t*(u-1)=v-1 := div_mul_cancel₀ _ hu1
  have vv : v=1+t*(u-1) := by linear_combination -slope
  rw [vv] at hv
  have line : (t^2-k)*(u-1)=2*(k-t) := by
    apply mul_right_cancel₀ hu1
    linear_combination k*hu-hv
  have hd : t^2≠k := by
    intro ed
    rw [ed,sub_self,zero_mul] at line
    have et : k=t := by linear_combination -line/2
    rw [← et] at ed
    exact hk1 (sub_eq_zero.mp ((mul_eq_zero.mp (show k*(k-1)=0 by linear_combination ed)).resolve_left hk))
  have plus : (t^2-k)*(u+1)=2*t*(t-1) := by linear_combination line
  refine ⟨t,hd,?_⟩
  have e : (a*x)*(t^2-k)^2 = (2*(k-t))*(2*t*(t-1)) := by
    rw [← line,← plus]; linear_combination (t^2-k)^2*hu
  unfold coord
  field_simp [ha,sub_ne_zero.mpr hd]; linear_combination e

private theorem model_degree {a k : K} (ha : a≠0) (hk : k≠0) (hk1 : k≠1) :
    deg (coord (RatFunc.C a) (RatFunc.C k) RatFunc.X) = 4 := by
  classical
  let P : K[X] := C (-4/a)*X*(X-1)*(X-C k)
  let D : K[X] := X^2-C k
  let Q := D^2
  have hd : D.Monic := monic_X_pow_sub_C k (by decide)
  have hq : Q ≠ 0 := pow_ne_zero _ hd.ne_zero
  have hdegree : Q.natDegree=4 := by simp [Q,D,natDegree_pow,natDegree_X_pow_sub_C]
  have factor (r : K) (e : r^2≠k) : IsCoprime (X-C r) D := by
    apply ((irreducible_X_sub_C r).isCoprime_or_dvd D).resolve_right
    simpa [D,dvd_iff_isRoot,IsRoot] using sub_ne_zero.mpr e
  have z : IsCoprime X D := by simpa using factor 0 (by simpa using hk.symm)
  have o : IsCoprime (X-1) D := by simpa using factor 1 (by simpa using hk1.symm)
  have r := factor k (fun e => hk1 (sub_eq_zero.mp
    ((mul_eq_zero.mp (show k*(k-1)=0 by linear_combination e)).resolve_left hk)))
  have unit : IsUnit (C (-4/a) : K[X]) := ((div_ne_zero (by norm_num) ha).isUnit).map C
  have cp : IsCoprime P Q := ((((isCoprime_mul_unit_left_left unit _ _).mpr z).mul_left o).mul_left r).pow_right
  have pn : P≠0 := by
    dsimp [P]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero unit.ne_zero X_ne_zero)
      (by simpa using (X_sub_C_ne_zero (1:K)))) (X_sub_C_ne_zero _)
  let f : RF := algebraMap K[X] RF P / algebraMap K[X] RF Q
  have formula : f=coord (RatFunc.C a) (RatFunc.C k) RatFunc.X := by norm_num [f,P,Q,D,coord,map_ofNat]
  have cross := (RatFunc.num_mul_eq_mul_denom_iff (x:=f) hq).mpr (show f=_ from rfl)
  have dq : Q ∣ f.denom := cp.symm.dvd_of_dvd_mul_left (cross ▸ dvd_mul_left _ _)
  have degq := le_antisymm (natDegree_le_of_dvd (RatFunc.denom_div_dvd P Q) hq)
    (natDegree_le_of_dvd dq f.denom_ne_zero)
  have dp := natDegree_le_of_dvd (RatFunc.num_div_dvd P hq) pn
  change f.num.natDegree ≤ P.natDegree at dp
  have bound : P.natDegree ≤ 3 := by dsimp [P]; compute_degree
  rw [← formula,deg,degq,hdegree,max_eq_right (by change f.num.natDegree ≤ 4; omega)]

theorem two_anchors {a b : K} (ha : a≠0) (hb : b≠0) (diff : a≠b) {x : RF}
    (ea : IsSquare (1+RatFunc.C a*x)) (eb : IsSquare (1+RatFunc.C b*x)) : 4 ∣ deg x := by
  by_cases hx : x=0
  · simp [hx,deg]
  let k := b/a
  have hk : k ≠ 0 := div_ne_zero hb ha
  have hk1 : k ≠ 1 := fun e => diff (by simpa using ((div_eq_iff ha).mp e).symm)
  have hA := (_root_.map_ne_zero (RatFunc.C (K:=K))).mpr ha
  have hK := (_root_.map_ne_zero (RatFunc.C (K:=K))).mpr hk
  have hK1 : RatFunc.C k ≠ 1 := by simpa only [← map_one RatFunc.C, RatFunc.C_injective.ne_iff] using hk1
  obtain ⟨u,hu⟩ := ea
  obtain ⟨v,hv⟩ := eb
  have eq : RatFunc.C k * RatFunc.C a=RatFunc.C b := by rw [← map_mul]; simp [k,ha]
  obtain ⟨s,_,ex⟩ := conic_parameter hA hK hK1 hx hu (eq ▸ hv)
  by_cases con : ∃ c, s=RatFunc.C c
  · obtain ⟨c,rfl⟩ := con
    rw [ex,show coord (RatFunc.C a) (RatFunc.C k) (RatFunc.C c)=RatFunc.C (coord a k c) by norm_num [coord,map_ofNat]]
    rw [deg_const]; exact dvd_zero _
  let φ := substAt s con
  have e : φ (coord (RatFunc.C a) (RatFunc.C k) RatFunc.X)=x := by
    rw [ex]; norm_num [coord,φ,subst_X,← RatFunc.algebraMap_eq_C,map_ofNat]
  rw [← e,← model_degree ha hk hk1]
  exact map_degree_dvd _ _

end FunctionFieldAnchors
