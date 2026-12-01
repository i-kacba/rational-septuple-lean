import FourLocalGeometry
import Disproof.FourOmissions
import Disproof.FourMarkIntersections
import Mathlib.Data.Rat.Sqrt

/-! Regular quintuples on seven distinct nonzero rationals. The two sides of the
forbidden K₂,₃ are omission vertices. No square hypotheses on the other bonds are needed. -/
namespace QuintupleIncidence

open FourLocalGeometry (fifth)
open FourOmissions (cut)

private theorem eq_of_roots {a b k l : ℚ} (ha : k*a+l=0) (hb : k*b+l=0) (hne : a≠b) :
    k=0 ∧ l=0 := by
  have H : k*(a-b)=0 := by linear_combination ha-hb
  have hk := (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hne)
  exact ⟨hk,by simpa [hk] using ha⟩

private theorem three_roots {a b c k l m : ℚ} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h : ∀ w ∈ [a,b,c], k*w^2+l*w+m=0) : k=0 ∧ l=0 ∧ m=0 := by
  have div (w : ℚ) (hw : w∈[a,b,c]) (hn : a≠w) : k*(a+w)+l=0 := by
    have H : (a-w)*(k*(a+w)+l)=0 := by linear_combination h a (by simp)-h w hw
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hn)
  have B := div b (by simp) hab
  have C := div c (by simp) hac
  have H : k*(b-c)=0 := by linear_combination B-C
  have hk := (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hbc)
  have hl : l=0 := by simpa [hk] using B
  exact ⟨hk,hl,by simpa [hk,hl] using h a (by simp)⟩

theorem zero_pair_fifth {p q : ℚ} (hp : p*q = -1) (j k a : ℚ) :
    fifth p q j k a = ((1+j*k)*a-(p+q-j-k))^2 := by
  unfold FourLocalGeometry.fifth FourLocalGeometry.lead FourLocalGeometry.mid FourLocalGeometry.quad
  rw [hp]
  linear_combination -4*a*(j+k)*hp

/-- Two distinct fifths through the zero pair would force its complementary pair
to have the very same sum and product, hence to repeat an anchor. -/
theorem zero_pair_unique {p q j k a b : ℚ} (hp : p*q= -1) (hpj : p≠j) (hpk : p≠k)
    (ha : fifth p q j k a=0) (hb : fifth p q j k b=0) : a=b := by
  by_contra hn
  rw [zero_pair_fifth hp, sq_eq_zero_iff] at ha hb
  obtain ⟨h,h'⟩ := eq_of_roots (k := 1+j*k) (l := -(p+q-j-k)) (by linarith only [ha])
    (by linarith only [hb]) hn
  have H : (p-j)*(p-k)=0 := by linear_combination -p*h' + h - hp
  exact ((mul_ne_zero (sub_ne_zero.mpr hpj) (sub_ne_zero.mpr hpk)) H)

/-- A regular quadruple containing a zero pair has no distinct nonzero regular fifth. -/
theorem zero_regular_block {p q j k a : ℚ} (hp : p*q= -1) (hpj : p≠j) (hpk : p≠k)
    (h4 : FourLocalGeometry.quad p q j k=0) (h5 : fifth p q j k a=0) : a=0 :=
  zero_pair_unique hp hpj hpk h5 (by simpa [FourLocalGeometry.fifth] using h4)

/-- The leading coefficient of the regular-fifth polynomial cannot vanish at siblings,
including a zero bond. This invokes the quartic-square identity for the common four entries. -/
theorem sibling_lead {a b c d u v : ℚ} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (huv : u≠v) (hu : fifth a b c d u=0) (hv : fifth a b c d v=0) :
    FourLocalGeometry.lead a b c d ≠ 0 := by
  have h := @FourMarkIntersections.sibling_leading (a+b+c+d) (a*b+a*c+a*d+b*c+b*d+c*d)
    (a*b*c+a*b*d+a*c*d+b*c*d) (a*b*c*d) u v a b c huv
  apply pow_ne_zero 2
  change 1-(a*b)*(c*d)≠0
  rw [← mul_assoc]
  apply h _ _ hab hac hbc
  · intro t ht
    have H : fifth a b c d t=0 := by simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht; rcases ht with h|h <;> rw [h] <;> assumption
    rw [FourLocalGeometry.agrees] at H
    linear_combination H
  · intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with h|h|h <;> rw [h] <;> ring

/-- Three distinct regular fifths to four distinct entries are impossible, including at a zero bond. -/
theorem no_three_regular_fifths {a b c d u v w : ℚ} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) (hu : fifth a b c d u=0)
    (hv : fifth a b c d v=0) (hw : fifth a b c d w=0) : False := by
  have hL := sibling_lead hab hac hbc huv hu hv
  have U := (FourLocalGeometry.vieta _ _ _ _ _ _ hu hv huv).1
  have V := (FourLocalGeometry.vieta _ _ _ _ _ _ hu hw huw).1
  exact (mul_ne_zero hL (sub_ne_zero.mpr hvw)) (by linear_combination U-V)

/-- A regular quadruple has at most one nonzero regular fifth, with no bond assumptions. -/
theorem no_regular_siblings {a b c d u v : ℚ} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (huv : u≠v) (hu0 : u≠0) (hv0 : v≠0) (hq : FourLocalGeometry.quad a b c d=0)
    (hu : fifth a b c d u=0) (hv : fifth a b c d v=0) : False :=
  no_three_regular_fifths hab hac hbc huv hu0 hv0 hu hv (by simpa [FourLocalGeometry.fifth] using hq)

/-- Each deletion omits at most four distinct entries yielding regular five-sets. The
omission identity `FourOmissions.omit_entry` provides the stated root for each such entry. -/
theorem at_most_four_omissions (S T V W : ℚ) (rows : Finset ℚ)
    (h : ∀ x∈rows, cut S T V W x=0) : rows.card ≤ 4 := by
  let P : Polynomial ℚ := Polynomial.C (-3)*Polynomial.X^4+Polynomial.C (2*S)*Polynomial.X^3+
    Polynomial.C (S^2+2*W-4*(1+T))*Polynomial.X^2-Polynomial.C (2*S*W+4*V)*Polynomial.X+
    Polynomial.C (W^2+4*W)
  have hd : P.natDegree=4 := by dsimp [P]; compute_degree!
  have hp : P≠0 := by intro H; simp [H] at hd
  rw [← hd]
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  rw [Polynomial.mem_roots hp]
  change P.eval x=0
  simpa [P,cut,add_assoc] using h x hx

private def omitAt (X Y Z U V s w : ℚ) := cut (s+X+U) (Y+U*X+V+s*(X+U))
  (V*Z+s*(V*Y+U*Z)) (s*V*Z) w

private theorem source (x j k p q s : ℚ) :
    omitAt (x+j+k) (x*j+x*k+j*k) (x*j*k) (p+q) (p*q) s x =
      x^2 * fifth p q j k s := by
  unfold omitAt cut FourLocalGeometry.fifth FourLocalGeometry.lead FourLocalGeometry.mid FourLocalGeometry.quad
  ring

private def L₂ (U V Z A : ℚ) := A-2*U+2*V*Z
private def M₂ (U V Y B : ℚ) := -B+U^2-4*V-Y-4
private def L₁ (X Y Z U V A : ℚ) := -2*A*V*Z-2*U*V*Z-4*U*Z-2*V*X*Z-4*V*Y-2*Y
private def M₁ (X Y Z U V B : ℚ) := 2*B*V*Z-2*U*Y-4*V*Z+X*Y-3*Z
private def L₀ (V Z A : ℚ) := A*V^2*Z^2+4*V*Z+2*Z
private def M₀ (X U V Z B : ℚ) := -B*V^2*Z^2+2*U*Z-X*Z

private theorem remainder (X Y Z U V A B s w : ℚ) :
    omitAt X Y Z U V s w - (-3*w+2*(s+X+U)-3*X)*(w^3-X*w^2+Y*w-Z)
      -(w-V*Z)^2*(s^2-A*s+B) =
      (L₂ U V Z A*w^2 + L₁ X Y Z U V A*w + L₀ V Z A)*s +
      (M₂ U V Y B*w^2 + M₁ X Y Z U V B*w + M₀ X U V Z B) := by
  unfold omitAt cut L₂ L₁ L₀ M₂ M₁ M₀
  ring

private theorem eliminate {X Y Z U V A B : ℚ} (hv : V≠0) (hz : Z≠0)
    (h1 : L₂ U V Z A=0) (h2 : M₂ U V Y B=0) (h3 : L₁ X Y Z U V A=0)
    (h4 : M₁ X Y Z U V B=0) (h5 : L₀ V Z A=0) (h6 : M₀ X U V Z B=0) :
    (U^2-4*V)*(V+1)^2*(V^2*(U^2-4*V)-2*(V+1)^2)=0 := by
  unfold L₂ at h1
  unfold M₂ at h2
  unfold L₁ at h3
  unfold M₁ at h4
  unfold L₀ at h5
  unfold M₀ at h6
  have E := (mul_eq_zero.mp (show Z*(A*V^2*Z+4*V+2)=0 by linear_combination h5)).resolve_left hz
  have F := (mul_eq_zero.mp (show Z*(-B*V^2*Z+2*U-X)=0 by linear_combination h6)).resolve_left hz
  let t := V*Z
  have e : V*t^2-U*V*t-2*V-1=0 := by dsimp [t]; linear_combination (V^2*Z*h1-E)/2
  let l := t*U*V^2+4*V^2+2*V
  let m := -3*t*U*V-2*t*U-2*U^2*V^2-U^2*V+8*V^3+12*V^2+8*V+2
  let n := -U^2*V^2+4*V^3+4*V^2+2*V
  let k := -4*V-3
  have Ha : A=2*U-2*V*Z := by linarith only [h1]
  have Hy : Y=U^2-4*V-4-B := by linarith only [h2]
  have Hx : X=2*U-B*V^2*Z := by linarith only [F]
  rw [Ha,Hy,Hx] at h3
  rw [Hy,Hx] at h4
  have lin : l*B+m=0 := by
    dsimp [l,m,t]
    dsimp [t] at e
    linear_combination V*h3/2 - (B*V+2)*e
  have quadratic : V^2*B^2+n*B+k=0 := by
    apply (mul_eq_zero.mp (show Z*(V^2*B^2+n*B+k)=0 by dsimp [n,k]; linear_combination h4)).resolve_left hz
  have res : V^2*m^2-n*l*m+k*l^2=0 := by
    linear_combination l^2*quadratic + (V^2*(m-l*B)-n*l)*lin
  let K := (U^2-4*V)*(V+1)^2*(V^2*(U^2-4*V)-2*(V+1)^2)
  have eq : (-2*V^2*t^2)*K=0 := by
    dsimp [l,m,n,k] at res
    dsimp [K]
    linear_combination res + (U^2*V*(3*U^2*V^3+2*U^2*V^2-12*V^4-16*V^3-20*V^2-16*V-4)
      - 2*V*((U^2-4*V)*(V+1)^2*(V^2*(U^2-4*V)-2*(V+1)^2)))*e
  exact (mul_eq_zero.mp eq).resolve_left (by dsimp [t]; positivity)

/-- Two omissions cannot have three common regular-quintuple neighbours. Here
`a,b` are the two omissions, `x,y,z` the three neighbours and `p,q` the rest.
The six regularity equations suffice for distinct nonzero rational entries. -/
theorem no_K23 {p q a b x y z : ℚ} (hpq : p≠q) (hab : a≠b)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hpx : p≠x) (hpy : p≠y)
    (hv : p*q≠0) (hz : x*y*z≠0)
    (H : ∀ s ∈ [a,b], fifth p q x y s=0 ∧ fifth p q x z s=0 ∧ fifth p q y z s=0) : False := by
  let X := x+y+z
  let Y := x*y+x*z+y*z
  let Z := x*y*z
  let U := p+q
  let V := p*q
  let A := a+b
  let B := a*b
  have roots (w : ℚ) (hw : w∈[x,y,z]) (s : ℚ) (hs : s∈[a,b]) :
      (L₂ U V Z A*w^2+L₁ X Y Z U V A*w+L₀ V Z A)*s+
      (M₂ U V Y B*w^2+M₁ X Y Z U V B*w+M₀ X U V Z B)=0 := by
    rw [← remainder]
    have fs : s^2-A*s+B=0 := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
      rcases hs with rfl|rfl <;> dsimp [A,B] <;> ring
    rw [fs,mul_zero,sub_zero]
    have poly : w^3-X*w^2+Y*w-Z=(w-x)*(w-y)*(w-z) := by dsimp [X,Y,Z]; ring
    rw [poly]
    obtain ⟨hxy',hxz',hyz'⟩ := H s hs
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with h|h|h <;> rw [h] <;> simp only [sub_self,mul_zero,zero_mul,sub_zero]
    · exact (source x y z p q s).trans (by rw [hyz',mul_zero])
    · simpa only [X,Y,Z,U,V,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm]
        using ((source y x z p q s).trans (by rw [hxz',mul_zero]))
    · simpa only [X,Y,Z,U,V,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm]
        using ((source z x y p q s).trans (by rw [hxy',mul_zero]))
  have c (w : ℚ) (hw : w∈[x,y,z]) := eq_of_roots (roots w hw a (by simp)) (roots w hw b (by simp)) hab
  obtain ⟨l₂,l₁,l₀⟩ := three_roots hxy hxz hyz fun w hw => (c w hw).1
  obtain ⟨m₂,m₁,m₀⟩ := three_roots hxy hxz hyz fun w hw => (c w hw).2
  have h := eliminate hv hz l₂ m₂ l₁ m₁ l₀ m₀
  have hdiff : U^2-4*V=(p-q)^2 := by dsimp [U,V]; ring
  rw [hdiff] at h
  have hd := pow_ne_zero 2 (sub_ne_zero.mpr hpq)
  have hn : V+1≠0 := by
    intro he
    have hp : p*q= -1 := by change p*q+1=0 at he; linarith
    exact hab (zero_pair_unique hp hpx hpy (H a (by simp)).1 (H b (by simp)).1)
  have R := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hd (pow_ne_zero _ hn))
  have hs : IsSquare (2:ℚ) := by
    refine ⟨V*(p-q)/(V+1),?_⟩
    field_simp
    linear_combination -R
  exact (by decide +kernel : ¬ IsSquare (2:ℚ)) hs

end QuintupleIncidence
