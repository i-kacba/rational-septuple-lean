import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace FourMarkBoundary

def cubicRelation (u v z : ℚ) := (u-v)^2*z^2-2*u*v*(u+v)*z+(u*v)^2

/-- The two possible signed DKMS branches over the conic. -/
theorem other_root {u v z : ℚ} (h : cubicRelation u v z=0)
    (hc : cubicRelation u v 1=0) (hz : z≠1) (hne : u≠v) :
    z=(u*v/(u-v))^2 := by
  have H : (z-1)*((u-v)^2*z-(u*v)^2)=0 := by
    unfold cubicRelation at h hc
    linear_combination h-z*hc
  have h' := (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hz)
  field_simp [sub_ne_zero.mpr hne]
  linear_combination h'

theorem signed_parameter {u v : ℚ} (hv : v≠0) (hc : cubicRelation u v 1=0) :
    let t := (u*v+v-u)/(2*v)
    t^2=u ∧ (t-1)^2*v=u := by
  unfold cubicRelation at hc
  dsimp
  constructor
  · field_simp [hv]
    linear_combination hc
  · field_simp [hv]
    linear_combination hc

def projected (v u : ℚ) := (v,u) ∈ ([(25/49,25/4),(25/4,25/49),(1,1/4),(1/4,1)] : List (ℚ × ℚ))

theorem no_ordinary (v u z d : ℚ) (hu : u≠1) (hv : v≠1) (hd : d≠1) (hz : z≠1)
    (rel : cubicRelation u v z=0) (hc : cubicRelation u v 1=0)
    (eliminant : projected v u)
    (specialized : z=25/81 → (d-1)^8*(567*d^2+366*d-308)=0) : False := by
  have lift (hne : u≠v) := other_root rel hc hz hne
  have zval : z=25/81 := by
    unfold projected at eliminant
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at eliminant
    rcases eliminant with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (lift (by norm_num)).trans (by norm_num)
    · exact (lift (by norm_num)).trans (by norm_num)
    · exact (hv rfl).elim
    · exact (hu rfl).elim
  have q := (mul_eq_zero.mp (specialized zval)).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hd))
  have sq : IsSquare (366^2+4*567*308 : ℚ) := by
    refine ⟨2*567*d+366, ?_⟩
    linear_combination -2268*q
  exact (by decide +kernel : ¬ IsSquare (366^2+4*567*308 : ℚ)) sq

end FourMarkBoundary
