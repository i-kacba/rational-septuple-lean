import Disproof.Elliptic66Support
import Disproof.Elliptic66Height

/-! Bounded searches in primitive square-denominator coordinates. -/
namespace DescentSmall

open Elliptic66Height (H)

def Good (xs : List ℤ) (x : ℚ) := ∃ i∈xs, x=(i:ℚ)

def cell (A B : ℤ) (xs : List ℤ) (a b : ℤ) : Bool :=
  a=0 || b=0 || xs.any (fun i => a==i*b) ||
    !decide (IsSquare (a*(a^2+A*a*b+B*b^2)))

def table (A B : ℤ) (xs : List ℤ) (R : ℕ) : Bool :=
  ((List.range (B.natAbs+1)).filter (fun d => decide (0 < d ∧ d ∣ B.natAbs))).all fun d =>
    (List.range (R+1)).all fun m => (List.range (R+1)).all fun n =>
      let a : ℤ := m^2*d
      let b : ℤ := n^2
      cell A B xs a b && cell A B xs (-a) b

theorem bounded {A B : ℤ} {xs : List ℤ} {R : ℕ} (hB : B≠0) (checked : table A B xs R = true)
    {x y : ℚ} (hx : x≠0) (curve : y^2=x*(x^2+A*x+B)) (h : H x < (R+1)^2) : Good xs x := by
  obtain ⟨d,m,n,hd,hm,hn,ha,hb,hs,hdiv,hz⟩ := Elliptic66Support.support hx curve
  have Bpos : 0 < B.natAbs := Nat.pos_of_ne_zero (fun e => hB (Int.natAbs_eq_zero.mp e))
  have dm : d≤B.natAbs := Nat.le_of_dvd Bpos hdiv
  have h1 := (max_lt_iff.mp h).1; have h2 := (max_lt_iff.mp h).2
  rw [ha] at h1; rw [hb] at h2
  have ml : m<R+1 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    have := Nat.mul_le_mul_left (m^2) hd
    nlinarith
  have nl : n<R+1 := by by_contra! h; have := Nat.pow_le_pow_left h 2; omega
  have row := List.all_eq_true.mp checked d (by simp [dm,hd,hdiv,Nat.lt_succ_iff])
  have pair := List.all_eq_true.mp (List.all_eq_true.mp row m (List.mem_range.mpr ml)) n (List.mem_range.mpr nl)
  have hits := Bool.and_eq_true_iff.mp pair
  have sign : x.num=((m:ℤ)^2*d) ∨ x.num= -((m:ℤ)^2*d) := by
    have a : (x.num.natAbs:ℤ)=(m:ℤ)^2*d := by exact_mod_cast ha
    rw [Int.natCast_natAbs] at a
    rcases le_total 0 x.num with h|h
    · left; simpa [abs_of_nonneg h] using a
    · right; rw [abs_of_nonpos h] at a; omega
  have C : cell A B xs x.num x.den=true := by
    rcases sign with e|e
    · rw [e,hb]; exact_mod_cast hits.1
    · rw [e,hb]; exact_mod_cast hits.2
  have hnz : x.num≠0 := by intro e; apply hx; rw [← x.num_div_den,e]; simp
  simp [cell,hnz,x.den_nz,hz] at C
  obtain ⟨i,hi,he⟩ := C
  refine ⟨i,hi,?_⟩
  rw [← x.num_div_den,he]; push_cast; field_simp

end DescentSmall
