import Disproof.Elliptic66Height

/-! A certificate for the height of a degree-four rational map on the projective line.
Two cubic Bézout identities control finite-place cancellation and the real place. -/
namespace DescentHeight

set_option maxHeartbeats 1500000

open Elliptic66Height (H)

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.eval (f : Cubic) (u v : ℤ) := f.a*u^3 + f.b*u^2*v + f.c*u*v^2 + f.d*v^3
def Cubic.weight (f : Cubic) := |f.a|+|f.b|+|f.c|+|f.d|

private theorem cubic_bound (f : Cubic) (a b M : ℤ) (ha : |a|≤M) (hb : |b|≤M) :
    |f.eval a b| ≤ f.weight*M^3 := by
  have pos : 0≤M := (abs_nonneg _).trans ha
  unfold Cubic.eval Cubic.weight
  calc _ ≤ |f.a*a^3|+|f.b*a^2*b|+|f.c*a*b^2|+|f.d*b^3| :=
             by
               set p := f.a*a^3; set q := f.b*a^2*b; set r := f.c*a*b^2; set s := f.d*b^3
               have t1 := abs_add_le p q; have t2 := abs_add_le (p+q) r
               have t3 := abs_add_le (p+q+r) s; omega
       _ ≤ |f.a| * M^3+|f.b| * M^2*M+|f.c| * M*M^2+|f.d| * M^3 := by
             simp only [abs_mul,abs_pow]; gcongr
       _ = _ := by ring

def P (B a b : ℤ) := (a^2-B*b^2)^2
def Q (A B a b : ℤ) := 4*a*b*(a^2+A*a*b+B*b^2)
def dbl (A B w : ℚ) := (w^2-B)^2/(4*w*(w^2+A*w+B))

private theorem num_bound (x : ℚ) : |x.num|≤(H x:ℤ) := by
  simp only [H,Nat.cast_max,Int.natCast_natAbs]; exact le_max_left ..
private theorem den_bound (x : ℚ) : (x.den:ℤ)≤H x := by exact_mod_cast le_max_right x.num.natAbs x.den

/-- Rational Möbius transformations of bounded row sums increase naive height at most linearly. -/
theorem mobius (i j k l : ℤ) (x : ℚ) {C : ℕ} (h1 : |i|+|j| ≤ C) (h2 : |k|+|l| ≤ C)
    (nz : (k:ℚ)*x+l≠0) : H (((i:ℚ)*x+j)/(k*x+l)) ≤ C*H x := by
  let a := x.num
  let b : ℤ := x.den
  let z := ((i:ℚ)*x+j)/(k*x+l)
  have bn : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast x.den_nz
  have xb : x=(a:ℚ)/b := x.num_div_den.symm
  have kn : k*a+l*b≠0 := by
    intro e; apply nz
    have e' : (k:ℚ)*a+l*b=0 := by exact_mod_cast e
    rw [xb]; field_simp; linear_combination e'
  have eq : z=Rat.divInt (i*a+j*b) (k*a+l*b) := by
    rw [Rat.divInt_eq_div]; dsimp [z]; rw [xb]; push_cast
    have nn : (k:ℚ)*a+l*b≠0 := by exact_mod_cast kn
    field_simp [bn,nn] <;> ring
  obtain ⟨c,n,d⟩ := Rat.num_den_mk kn eq
  have cn : c≠0 := by intro e; apply kn; simpa [e] using d
  have one : 1≤|c| := by have := abs_pos.mpr cn; omega
  have ab (s t : ℤ) : |s*a+t*b| ≤ (|s|+|t|)*(H x:ℤ) := by
    calc _ ≤ |s*a|+|t*b| := abs_add_le ..
         _ = |s| * |a|+|t| * (b:ℤ) := by simp [abs_mul,b]
         _ ≤ |s| * (H x:ℤ)+|t| * (H x:ℤ) := by
           gcongr
           · exact num_bound x
           · exact den_bound x
         _ = _ := by ring
  have N := ab i j; have D := ab k l
  have sn := num_bound z; have sd := den_bound z
  rw [n,abs_mul] at N; rw [d,abs_mul] at D
  have N' : |z.num| ≤ (C:ℤ)*H x := calc
    _ ≤ |c| * |z.num| := le_mul_of_one_le_left (abs_nonneg _) one
    _ ≤ _ := N.trans (by gcongr)
  have D' : |(z.den:ℤ)| ≤ (C:ℤ)*H x := calc
    _ ≤ |c| * |(z.den:ℤ)| := le_mul_of_one_le_left (abs_nonneg _) one
    _ ≤ _ := D.trans (by gcongr)
  change H z ≤ C*H x
  have Z : (H z:ℤ) ≤ (C:ℤ)*H x := by
    change (↑(max z.num.natAbs z.den):ℤ) ≤ _
    rw [Nat.cast_max,Int.natCast_natAbs,max_le_iff]
    exact ⟨N',by simpa using D'⟩
  exact_mod_cast Z

theorem doubling (A B : ℤ) (U V S T : Cubic) {D : ℤ} {K : ℕ}
    (hD : 0 < D) (ac : ∀ a b, U.eval a b*P B a b+V.eval a b*Q A B a b = D*a^7)
    (bc : ∀ a b, S.eval a b*P B a b+T.eval a b*Q A B a b = D*b^7)
    (auk : U.weight+V.weight ≤ K) (buk : S.weight+T.weight ≤ K)
    {w : ℚ} (nz : 4*w*(w^2+A*w+B)≠0) : (H w)^4 ≤ K*H (dbl A B w) := by
  let a := w.num
  let b : ℤ := w.den
  let M : ℤ := H w
  let z := dbl A B w
  have hb : 0 < b := by dsimp [b]; exact_mod_cast w.den_pos
  have bn : (b:ℚ)≠0 := by exact_mod_cast hb.ne'
  have ab : w=(a:ℚ)/b := w.num_div_den.symm
  have qid : ((Q A B a b:ℤ):ℚ)=4*w*(w^2+A*w+B)*(b:ℚ)^4 := by
    rw [ab]; unfold Q; push_cast; field_simp
  have qn : Q A B a b≠0 := by
    have zq : ((Q A B a b:ℤ):ℚ)≠0 := qid ▸ mul_ne_zero nz (pow_ne_zero _ bn)
    exact_mod_cast zq
  have eq : z=Rat.divInt (P B a b) (Q A B a b) := by
    rw [Rat.divInt_eq_div,qid]; unfold z dbl
    apply (div_eq_div_iff nz (mul_ne_zero nz (pow_ne_zero _ bn))).mpr
    rw [ab]; dsimp [P]; push_cast; field_simp
  obtain ⟨c,pc,qc⟩ := Rat.num_den_mk qn eq
  have cn : c ≠ 0 := by intro h; apply qn; simpa [h] using qc
  have CD : c ∣ D := by
    obtain ⟨r,s,e⟩ := w.isCoprime_num_den.pow (m:=7) (n:=7)
    change r*a^7+s*b^7=1 at e
    refine ⟨r*(U.eval a b*z.num+V.eval a b*z.den)+s*(S.eval a b*z.num+T.eval a b*z.den),?_⟩
    have I := ac a b; have J := bc a b; rw [pc,qc] at I J
    linear_combination -r*I-s*J-D*e
  have cle : |c| ≤ D := Int.le_of_dvd hD (by simpa using CD : |c| ∣ D)
  have ma : |a| ≤ M := num_bound _
  have mb : |b| ≤ M := by rw [abs_of_pos hb]; exact den_bound _
  have mp : 0 < M := lt_of_lt_of_le hb ((abs_of_pos hb) ▸ mb)
  have bound (F G : Cubic) (h : F.weight+G.weight ≤ K) :
      |F.eval a b*P B a b+G.eval a b*Q A B a b| ≤ ((K:ℤ)*M^3)*(D*H z) := by
    rw [pc,qc]
    calc _ ≤ |F.eval a b*(c*z.num)| + |G.eval a b*(c*z.den)| := abs_add_le ..
         _ ≤ (F.weight*M^3)*(D*(H z:ℤ))+(G.weight*M^3)*(D*(H z:ℤ)) := by
           have ff := cubic_bound F _ _ _ ma mb; have gg := cubic_bound G _ _ _ ma mb
           have nn := num_bound z; have dd := den_bound z
           have df : 0 ≤ F.weight := by dsimp [Cubic.weight]; positivity
           have dg : 0 ≤ G.weight := by dsimp [Cubic.weight]; positivity
           simp only [abs_mul,abs_of_nonneg (Int.natCast_nonneg z.den)]
           gcongr
         _ = ((F.weight+G.weight)*M^3)*(D*H z) := by ring
         _ ≤ _ := by gcongr
  have maxEq : M=max |a| |b| := by simp [M,H,a,b,Nat.cast_max]
  have E : D*M^7 ≤ ((K:ℤ)*M^3)*(D*H z) := by
    rcases le_total |a| |b| with small|small
    · have h := bound S T buk
      rw [bc,abs_mul,abs_pow,abs_of_pos hD,← max_eq_right small,← maxEq] at h
      exact h
    · have h := bound U V auk
      rw [ac,abs_mul,abs_pow,abs_of_pos hD,← max_eq_left small,← maxEq] at h
      exact h
  have cancel : (D*M^3)*M^4 ≤ (D*M^3)*((K:ℤ)*H z) := by linear_combination E
  have Z := le_of_mul_le_mul_left cancel (mul_pos hD (pow_pos mp _))
  dsimp [M,z] at Z
  exact_mod_cast Z

end DescentHeight
