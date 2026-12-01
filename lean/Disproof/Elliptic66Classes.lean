import Disproof.Elliptic66Local
import Disproof.Elliptic66Support

namespace Elliptic66Classes

def Curve (x y : ℚ) : Prop := y^2 = x*(x^2-26*x+297)
def Dual (x y : ℚ) : Prop := y^2 = x*(x^2+52*x-512)

theorem positive {x y : ℚ} (hx : x≠0) (hy : Curve x y) : 0 < x := by
  have H : 0 < x^2-26*x+297 := by nlinarith only [sq_nonneg (x-13)]
  unfold Curve at hy
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left (hy ▸ sq_nonneg y) H) hx.symm

private theorem divisors297 : ∀ i : Fin 298, i.val ∣ 297 → ¬9 ∣ i.val →
    ¬121 ∣ i.val → i.val=1 ∨ i.val=3 ∨ i.val=11 ∨ i.val=33 := by decide +kernel

private theorem divisors512 : ∀ i : Fin 513, i.val ∣ 512 → ¬4 ∣ i.val →
    i.val=1 ∨ i.val=2 := by decide +kernel

private theorem coordinate {x : ℚ} {m n d : ℕ} (hn' : x.den=n^2)
    (h : x.num=(m^2*d:ℕ)) : x=(d:ℚ)*((m:ℚ)/n)^2 := by
  rw [← x.num_div_den, hn',h]
  push_cast; ring

private theorem neg_coordinate {x : ℚ} {m n d : ℕ} (hn' : x.den=n^2)
    (h : x.num= -(m^2*d:ℕ)) : x= -(d:ℚ)*((m:ℚ)/n)^2 := by
  rw [← x.num_div_den, hn',h]
  push_cast; ring

/-- Only the squarefree numerators 1 and 33 occur on the positive curve. -/
theorem curve_coordinates {x y : ℚ} (hx : x≠0) (hy : Curve x y) :
    ∃ d m n : ℕ, (d=1 ∨ d=33) ∧ 0 < m ∧ 0 < n ∧ x.num=(m^2*d:ℕ) ∧ x.den=n^2 ∧
      IsSquare (x.num*(x.num^2-26*x.num*x.den+297*(x.den:ℤ)^2)) := by
  obtain ⟨d,m,n,hd,hm,hn,ha,hb,hs,hdiv,hz⟩ :=
    Elliptic66Support.support (A:= -26) (B:=297) (y:=y) hx
      (by unfold Curve at hy; push_cast; linear_combination hy)
  change d ∣ 297 at hdiv
  have pos := Rat.num_nonneg.mpr (positive hx hy).le
  have ha' : x.num=(m^2*d:ℕ) := by omega
  have bound := Nat.le_of_dvd (by decide : 0 < 297) hdiv
  have F := Nat.squarefree_iff_prime_squarefree.mp hs
  have cases := divisors297 ⟨d,by omega⟩ hdiv (F 3 (by decide)) (F 11 (by decide))
  change d=1 ∨ d=3 ∨ d=11 ∨ d=33 at cases
  have c := coordinate hb ha'
  have e := Elliptic66Local.curve_exclusions (r:=(m:ℚ)/n) hx hy
  refine ⟨d,m,n,?_,hm,hn,ha',hb,?_⟩
  · rcases cases with h|h|h|h
    · exact .inl h
    · subst d; exact (e.1 (by simpa using c)).elim
    · subst d; exact (e.2 (by simpa using c)).elim
    · exact .inr h
  · convert hz using 1; ring

theorem curve_square {x y : ℚ} (hx : x≠0) (hy : Curve x y) :
    ∃ r : ℚ, x=r^2 ∨ x=33*r^2 := by
  obtain ⟨d,m,n,h,_,hn,ha,hb,_⟩ := curve_coordinates hx hy
  have c := coordinate hb ha
  refine ⟨(m:ℚ)/n,?_⟩
  rcases h with rfl|rfl <;> simpa using (by first | exact Or.inl c | exact Or.inr c : x=1*((m:ℚ)/n)^2 ∨ x=33*((m:ℚ)/n)^2)

theorem dual_square {x y : ℚ} (hx : x≠0) (hy : Dual x y) :
    ∃ r : ℚ, x=r^2 ∨ x= -2*r^2 := by
  obtain ⟨d,m,n,hd,hm,hn,ha,hb,hs,hdiv,_⟩ :=
    Elliptic66Support.support (A:=52) (B:= -512) (y:=y) hx
      (by unfold Dual at hy; push_cast; linear_combination hy)
  change d ∣ 512 at hdiv
  have bound := Nat.le_of_dvd (by decide : 0 < 512) hdiv
  have cases := divisors512 ⟨d,by omega⟩ hdiv (Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide))
  change d=1 ∨ d=2 at cases
  have sign : x.num=(m^2*d:ℕ) ∨ x.num= -(m^2*d:ℕ) := by omega
  have e := Elliptic66Local.dual_exclusions (r:=(m:ℚ)/n) hx hy
  refine ⟨(m:ℚ)/n,?_⟩
  rcases sign with h|h
  · have c := coordinate hb h
    rcases cases with rfl|rfl
    · left; simpa using c
    · exact (e.2 (by simpa using c)).elim
  · have c := neg_coordinate hb h
    rcases cases with rfl|rfl
    · exact (e.1 (by simpa using c)).elim
    · right; simpa using c

end Elliptic66Classes
