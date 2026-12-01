import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! The fixed-product Edwards quartic of Dujella--Kazalicki (arXiv:1609.06986, §2),
with the inverse map, zero radicands, and realization of two bonds in a rational tuple. -/

namespace ProductCriterion

def Bonds (m : ℚ) : Prop :=
  ∃ t u : ℚ, t*u=m ∧ IsSquare (t+1) ∧ IsSquare (u+1)

def Occurs (m : ℚ) : Prop :=
  ∃ (T : Finset ℚ) (a b c d : ℚ),
    DiophantineTuple.IsRationalDiophantineTuple T ∧
    a∈T ∧ b∈T ∧ c∈T ∧ d∈T ∧ a≠b ∧ c≠d ∧ (a*b)*(c*d)=m

def EdwardsCubic (m X Y : ℚ) : Prop := Y^2 = X*(X^2+(4-2*m)*X+m^2)

/-- The affine model excludes precisely the abscissas of the three forced affine points. -/
theorem bonds_iff_extra_point {m : ℚ} (hm : m ≠ 0) :
    Bonds m ↔ ∃ X Y : ℚ, EdwardsCubic m X Y ∧ X ≠ 0 ∧ X ≠ m := by
  constructor
  · rintro ⟨t,u,htu,⟨r,hr⟩,⟨s,hs⟩⟩
    let X := 2*t*(s+1)+m
    have ht : t ≠ 0 := fun h => hm (by simp [← htu,h])
    have hu : u ≠ 0 := fun h => hm (by simp [← htu,h])
    have hs' : s+1 ≠ 0 := by intro h; apply hu; nlinarith [hs,h]
    have hx : X = t*(s+1)^2 := by dsimp [X]; linear_combination t*hs - htu
    have hx0 : X ≠ 0 := hx ▸ mul_ne_zero ht (pow_ne_zero 2 hs')
    refine ⟨X,2*X*r,?_,hx0,?_⟩
    · unfold EdwardsCubic
      have h1 : (X-m)^2 = 4*t*X := by
        rw [show X-m = 2*t*(s+1) by dsimp [X]; ring, hx]; ring
      linear_combination -X*h1 - 4*X^2*hr
    · intro h; apply mul_ne_zero ht hs'; dsimp [X] at h; linarith
  · rintro ⟨X,Y,h,hx,hxm⟩
    have hd : X-m ≠ 0 := sub_ne_zero.mpr hxm
    refine ⟨(X-m)^2/(4*X),4*m*X/(X-m)^2,?_,⟨Y/(2*X),?_⟩,⟨(X+m)/(X-m),?_⟩⟩
    · field_simp
    · unfold EdwardsCubic at h
      field_simp
      linear_combination -4*h
    · field_simp; ring

theorem forced_fibres {m X Y : ℚ} (h : EdwardsCubic m X Y) (hf : X=0 ∨ X=m) :
    (X=0 ∧ Y=0) ∨ (X=m ∧ (Y=2*m ∨ Y= -(2*m))) := by
  unfold EdwardsCubic at h
  rcases hf with rfl | rfl
  · left; exact ⟨rfl,by nlinarith⟩
  · right; refine ⟨rfl,?_⟩
    have f : (Y-2*X)*(Y+2*X)=0 := by linear_combination h
    rcases mul_eq_zero.mp f with h | h <;> [left; right] <;> linarith

/-- Choose a common endpoint with a square third bond. The other endpoints are different
precisely when the prescribed products differ. -/
theorem two_bonds_share_endpoint {t u : ℚ} (ht : t≠0) (hu : u≠0)
    (h1 : IsSquare (t+1)) (h2 : IsSquare (u+1)) :
    ∃ a b c : ℚ, DiophantineTuple.IsRationalDiophantineTuple {a,b,c} ∧
      a≠b ∧ a≠c ∧ a*b=t ∧ a*c=u ∧ (b=c ↔ t=u) := by
  let v := |t*u|+|t|+|u|+3
  let a := v-t*u/(4*v)
  have hv : 0 < v := by dsimp [v]; positivity
  have he : t*u/(4*v) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
    dsimp [v]; linarith [le_abs_self (t*u), abs_nonneg (t*u), abs_nonneg t, abs_nonneg u])
  have ha : 1 < a := by dsimp [a,v] at *; linarith [abs_nonneg (t*u), abs_nonneg t, abs_nonneg u]
  have hs : a ≤ a^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ a-1)]
  have hat : t < a^2 := by dsimp [a,v] at *; linarith [le_abs_self t,abs_nonneg (t*u),abs_nonneg u]
  have hau : u < a^2 := by dsimp [a,v] at *; linarith [le_abs_self u,abs_nonneg (t*u),abs_nonneg t]
  have ha0 : a≠0 := ne_of_gt (by linarith)
  have ab : a*(t/a)=t := by field_simp
  have ac : a*(u/a)=u := by field_simp
  have hab : a≠t/a := fun h => hat.ne (by rw [←ab,←h,sq])
  have hac : a≠u/a := fun h => hau.ne (by rw [←ac,←h,sq])
  have bc : IsSquare (t/a*(u/a)+1) := by
    refine ⟨(v+t*u/(4*v))/a,?_⟩
    field_simp
    dsimp [a]
    field_simp
    ring
  refine ⟨a,t/a,u/a,?_,hab,hac,ab,ac,div_left_inj' ha0⟩
  constructor
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha0
    · exact div_ne_zero ht ha0
    · exact div_ne_zero hu ha0
  · intro x hx y hy hne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim | simpa [ab, ac] using h1 | simpa [ab, ac] using h2 |
      simpa only [mul_comm] using bc | exact bc |
      rw [mul_comm,ab]; exact h1 | rw [mul_comm,ac]; exact h2

theorem occurs_iff_extra_point {m : ℚ} (hm : m≠0) :
    Occurs m ↔ ∃ X Y : ℚ, EdwardsCubic m X Y ∧ X ≠ 0 ∧ X ≠ m := by
  rw [← bonds_iff_extra_point hm]
  constructor
  · rintro ⟨T,a,b,c,d,hT,ha,hb,hc,hd,hab,hcd,e⟩
    exact ⟨a*b,c*d,e,hT.2 a ha b hb hab,hT.2 c hc d hd hcd⟩
  · rintro ⟨t,u,e,h1,h2⟩
    have h : t*u≠0 := e ▸ hm
    obtain ⟨a,b,c,hT,hab,hac,ab,ac,_⟩ := two_bonds_share_endpoint
      (left_ne_zero_of_mul h) (right_ne_zero_of_mul h) h1 h2
    exact ⟨{a,b,c},a,b,a,c,hT,by simp,by simp,by simp,by simp,hab,hac,by rwa [ab,ac]⟩

end ProductCriterion
