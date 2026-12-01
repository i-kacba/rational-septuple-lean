import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.ByContra

namespace MirrorProjection
open Polynomial

/-- Full degree in one finite fibre preserves the degrees of both factors. -/
theorem full_degree_factor {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (e : R →+* S) (d q : R[X]) (hdq : (d*q).map e ≠ 0)
    (hdeg : ((d*q).map e).natDegree=(d*q).natDegree) : (d.map e).natDegree=d.natDegree := by
  rw [Polynomial.map_mul] at hdq hdeg
  have hd : d.map e ≠ 0 := left_ne_zero_of_mul hdq
  have hq : q.map e ≠ 0 := right_ne_zero_of_mul hdq
  have hd' : d ≠ 0 := by intro h; simp [h] at hd
  have hq' : q ≠ 0 := by intro h; simp [h] at hq
  rw [natDegree_mul hd hq,natDegree_mul hd' hq'] at hdeg
  have h₁ : (d.map e).natDegree ≤ d.natDegree := natDegree_map_le
  have h₂ : (q.map e).natDegree ≤ q.natDegree := natDegree_map_le
  omega

/-- Nonlinear irreducible factors in the computational eliminant contribute no rational roots. -/
theorem nonlinear_product (fs : List ℚ[X]) (x : ℚ)
    (hf : ∀ f ∈ fs, Irreducible f ∧ f.natDegree ≠ 1) : fs.prod.eval x ≠ 0 := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨hir,hn⟩ := hf f (List.mem_cons_self ..)
    rw [List.prod_cons,eval_mul]
    exact mul_ne_zero (hir.not_isRoot_of_natDegree_ne_one hn)
      (ih (fun g hg => hf _ (List.mem_cons_of_mem _ hg)))

theorem intersection_roots (fs : List ℚ[X]) (x k : ℚ) (hk : k≠0)
    (hf : ∀ f ∈ fs, Irreducible f ∧ f.natDegree ≠ 1)
    (h : k*x^395*(x-1)^1208*(x-4)^2*fs.prod.eval x=0) : x=0 ∨ x=1 ∨ x=4 := by
  by_contra! h'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hk (pow_ne_zero _ h'.1))
    (pow_ne_zero _ (sub_ne_zero.mpr h'.2.1))) (pow_ne_zero _ (sub_ne_zero.mpr h'.2.2)))
    (nonlinear_product fs x hf) h

end MirrorProjection
