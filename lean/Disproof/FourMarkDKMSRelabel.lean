import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic
namespace FourMarkDKMSRelabel

def bonds (U r : ℚ) : ℚ × ℚ × ℚ := (r^2*U,U,r^2*U/(1+r)^2)

/-- Swap the last two entries of the base. -/
theorem swap_last {U r : ℚ} (hr : r≠0) (hp : 1+r≠0) :
    bonds (r^2*U) (1/r) = ((bonds U r).2.1,(bonds U r).1,(bonds U r).2.2) := by
  unfold bonds; dsimp
  have h : r+1≠0 := by rwa [add_comm]
  have hh : 1+1/r≠0 := by intro H; field_simp [hr] at H; apply h; linarith
  congr 1 <;> try congr 1 <;> field_simp [hr,hp,hh] <;> ring

/-- Swap the first two entries of the base. -/
theorem swap_first {U r : ℚ} (hp : 1+r≠0) (hr : r≠0) :
    bonds (r^2*U/(1+r)^2) (-1-r) = ((bonds U r).1,(bonds U r).2.2,(bonds U r).2.1) := by
  unfold bonds; dsimp
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · dsimp
    field_simp [hp] <;> ring
  · dsimp
    rw [show 1+(-1-r) = -r by ring]
    field_simp [hr,hp] <;> ring

theorem equal_bonds_minus_two (U : ℚ) : (bonds U (-2)).1=(bonds U (-2)).2.2 := by
  unfold bonds; dsimp; ring

theorem equal_bonds_minus_half (U : ℚ) : (bonds U (-1/2)).2.1=(bonds U (-1/2)).2.2 := by
  unfold bonds; dsimp; ring

/-- Distinct residual (r,U) pairs from the fifteen affine intersections, after the r guards. -/
def exceptionalPairs : List (ℚ × ℚ) :=
  [(-1/3,1),(-1/5,1),(-2/3,1),(-2/3,3/8),(-3,1/6),(-3,4/9),
   (-3/2,1/9),(-3/2,4/9),(-4/3,1/16),(-4/5,1/16),(-8/5,-1/64),
   (1/2,1),(1/2,4),(1/3,1),(2,3/8),(3/5,-1/9),(-3/4,1/9),(2,1/4),(-4,1/16)]

private theorem exceptional_guards : exceptionalPairs.all (fun ⟨r,U⟩ =>
    decide (¬ IsSquare U ∨ (bonds U r).1 = 1 ∨ U = 1 ∨ (bonds U r).2.2 = 1 ∨
      (bonds U r).1 = U ∨ U = (bonds U r).2.2 ∨ (bonds U r).1 = (bonds U r).2.2)) = true := by
  decide +kernel

/-- The computational input is the rational fibre list of the transformed plane intersections. -/
theorem no_ordinary {r U : ℚ}
    (intersection_fibres : r ∈ ([0,-1,1,-2,-1/2] : List ℚ) ∨ (r,U) ∈ exceptionalPairs)
    (hr : r ≠ 0) (hm : r ≠ -1) (hs : IsSquare U)
    (ha : (bonds U r).1 ≠ 1) (hb : U ≠ 1) (hc : (bonds U r).2.2 ≠ 1)
    (hab : (bonds U r).1 ≠ U) (hbc : U ≠ (bonds U r).2.2)
    (hac : (bonds U r).1 ≠ (bonds U r).2.2) : False := by
  rcases intersection_fibres with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h
    · exact hr h
    · exact hm h
    · subst r; exact hab (by simp [bonds])
    · subst r; exact hac (equal_bonds_minus_two U)
    · subst r; exact hbc (equal_bonds_minus_half U)
  · have cut := of_decide_eq_true (List.all_eq_true.mp exceptional_guards (r,U) h)
    exact cut.elim (fun h => h hs) (fun h => h.elim ha (fun h => h.elim hb
      (fun h => h.elim hc (fun h => h.elim hab (fun h => h.elim hbc hac)))))

end FourMarkDKMSRelabel
