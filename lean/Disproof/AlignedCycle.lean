import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! An elementary real-place obstruction to an aligned reflected regular-quintuple four-cycle.
The proof uses the two diagonal products directly and applies also when a radicand is zero. -/

namespace ReflectedCycle

variable {F : Type*} [Field F]

/-- The regular-quintuple equation on the two exterior vertices of a fixed base triple. -/
def Link (h S K x y : F) : Prop :=
  (h*x*y+S-x-y)^2 = 4*K*(1+x*y)

theorem link_swap {h S K x y : F} (e : Link h S K x y) : Link h S K y x := by
  unfold Link at *
  linear_combination e

theorem two_roots {A B C u v : F} (hne : u ≠ v)
    (hu : A*u^2+B*u+C=0) (hv : A*v^2+B*v+C=0) :
    B = -A*(u+v) ∧ C = A*u*v := by
  have ha : (u-v)*(B+A*(u+v))=0 := by linear_combination hu-hv
  have hb := (mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by linear_combination hb, by linear_combination hu-u*hb⟩

theorem link_roots {h S K x y v : F} (hyv : y ≠ v)
    (e₁ : Link h S K x y) (e₂ : Link h S K x v) :
    (S-x)^2-4*K = (h*x-1)^2*(y*v) := by
  unfold Link at e₁ e₂
  have h := two_roots (A := (h*x-1)^2) (B := 2*(h*x-1)*(S-x)-4*K*x)
    (C := (S-x)^2-4*K) hyv (by linear_combination e₁) (by linear_combination e₂)
  linear_combination h.2

/-- Two distinct rows and columns of the link relation force these Vieta equations. -/
theorem rectangle_relations {h S K x u y v : F} (hxu : x ≠ u) (hyv : y ≠ v)
    (e₁ : Link h S K x y) (e₂ : Link h S K x v)
    (e₃ : Link h S K u y) (e₄ : Link h S K u v) :
    2*S-2*h*(y*v) = (1-h^2*(y*v))*(x+u) ∧
    S^2-4*K-y*v = (1-h^2*(y*v))*(x*u) := by
  have hx := link_roots hyv e₁ e₂
  have hu := link_roots hyv e₃ e₄
  have h := two_roots (A := 1-h^2*(y*v)) (B := -2*S+2*h*(y*v))
    (C := S^2-4*K-y*v) hxu (by linear_combination hx) (by linear_combination hu)
  exact ⟨by linear_combination -h.1, by linear_combination h.2⟩

/-- For three reflected pairs over τ, the four links over the first pair force this
identity on the two within-orbit radicands. No elliptic-curve hypotheses are required. -/
theorem aligned_diagonal_identity {τ b c x u y v : F}
    (bc : b+c=τ*(1-b*c)) (xu : x+u=τ*(1-x*u)) (yv : y+v=τ*(1-y*v))
    (hxu : x ≠ u) (hyv : y ≠ v) (hxy : x ≠ y) (hxv : x ≠ v)
    (e₁ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) x y)
    (e₂ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) x v)
    (e₃ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) u y)
    (e₄ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) u v)
    (ht : τ ≠ 0) :
    let h := τ*(b*c)
    let q := x*u
    let r := y*v
    q ≠ r ∧ τ*(h^2-1)=2*h ∧ (h^2*q-1)*(1+r)=(1+h^2)*(1+q) := by
  let p := b*c
  let h := τ*p
  let S := 2*h+τ+b+c
  let K := (1+τ*b)*(1+τ*c)*(1+b*c)
  let q := x*u
  let r := y*v
  change q ≠ r ∧ τ*(h^2-1)=2*h ∧ (h^2*q-1)*(1+r)=(1+h^2)*(1+q)
  have SS : S=τ*(2+p) := by dsimp [S,h,p]; linear_combination bc
  have KK : K=(1+p)*(1+τ^2) := by
    dsimp [K,p]; linear_combination τ*(1+b*c)*bc
  have hr := rectangle_relations hxu hyv e₁ e₂ e₃ e₄
  have hq := rectangle_relations hyv hxu (link_swap e₁) (link_swap e₃)
    (link_swap e₂) (link_swap e₄)
  change 2*S-2*h*r=(1-h^2*r)*(x+u) ∧ S^2-4*K-r=(1-h^2*r)*q at hr
  change 2*S-2*h*q=(1-h^2*q)*(y+v) ∧ _ at hq
  change x+u=τ*(1-q) at xu
  change y+v=τ*(1-r) at yv
  have hqr : q ≠ r := by
    intro he
    have he' : x+u=y+v := by rw [xu,yv,he]
    have hh : (x-y)*(x-v)=0 := by
      change x*u=y*v at he
      linear_combination x*he'-he
    exact ((mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxv)) hh)
  have rel : (q-r)*(τ*(h^2-1)-2*h)=0 := by
    rw [xu] at hr
    rw [yv] at hq
    linear_combination hq.1-hr.1
  have HH := sub_eq_zero.mp ((mul_eq_zero.mp rel).resolve_left (sub_ne_zero.mpr hqr))
  have HP : h^2=1+2*p := by
    apply mul_left_cancel₀ ht (b := h^2) (c := 1+2*p)
    change τ*(h^2-1)=2*(τ*p) at HH
    linear_combination HH
  have CC : S^2-4*K=h^2-4*(1+p) := by rw [SS,KK]; dsimp [h]; ring
  refine ⟨hqr,HH,?_⟩
  linear_combination hr.2 - CC - 2*HP

/-- Over every ordered field, in particular ℚ and ℝ, the aligned four-cycle fails
as soon as its spoke is positive and its two opposite diagonals are nonnegative. -/
theorem no_aligned_four_cycle [LinearOrder F] [IsStrictOrderedRing F] {τ b c x u y v : F}
    (bc : b+c=τ*(1-b*c)) (xu : x+u=τ*(1-x*u)) (yv : y+v=τ*(1-y*v))
    (hxu : x ≠ u) (hyv : y ≠ v) (hxy : x ≠ y) (hxv : x ≠ v) (ht : τ ≠ 0)
    (spoke : 0 < 1+τ*x) (diag₁ : 0 ≤ 1+x*u) (diag₂ : 0 ≤ 1+y*v)
    (e₁ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) x y)
    (e₂ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) x v)
    (e₃ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) u y)
    (e₄ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) u v) : False := by
  let h := τ*(b*c)
  obtain ⟨hqr,hh,hd⟩ := aligned_diagonal_identity bc xu yv hxu hyv hxy hxv e₁ e₂ e₃ e₄ ht
  change τ*(h^2-1)=2*h at hh
  change (h^2*(x*u)-1)*(1+y*v)=(1+h^2)*(1+x*u) at hd
  have key : (1-h^2*(x*u))*(1+τ*x)=(1-h*x)^2 := by
    linear_combination -h^2*x*xu - x*hh
  have hq : h^2*(x*u)-1 ≤ 0 := by
    have hh' : 0 ≤ (1-h^2*(x*u))*(1+τ*x) := key ▸ sq_nonneg _
    linarith [nonneg_of_mul_nonneg_left hh' spoke]
  have low := mul_nonpos_of_nonpos_of_nonneg hq diag₂
  rw [hd] at low
  have hp : 0 < 1+h^2 := by positivity
  have hh' := nonpos_of_mul_nonpos_right low hp
  have zero : 1+x*u=0 := le_antisymm hh' diag₁
  rw [zero,mul_zero] at hd
  apply hqr
  rcases mul_eq_zero.mp hd with hbad | hzero
  · exfalso
    nlinarith [congrArg (h^2 * ·) zero, sq_nonneg h]
  · linarith

set_option maxHeartbeats 650000 in
/-- Literal septuple exclusion for the ordinary configuration, in the target Finset predicate. -/
theorem no_aligned_septuple {τ b c x u y v : ℚ}
    (bc : b+c=τ*(1-b*c)) (xu : x+u=τ*(1-x*u)) (yv : y+v=τ*(1-y*v))
    (e₁ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) x y)
    (e₂ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) x v)
    (e₃ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) u y)
    (e₄ : Link (τ*(b*c)) (2*(τ*(b*c))+τ+b+c) ((1+τ*b)*(1+τ*c)*(1+b*c)) u v) :
    ¬ (DiophantineTuple.IsRationalDiophantineTuple [τ,b,c,x,u,y,v].toFinset ∧
         [τ,b,c,x,u,y,v].toFinset.card=7) := by
  rintro ⟨hT,h7⟩
  let L := [τ,b,c,x,u,y,v]
  have nd : L.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m := (L : Multiset ℚ))).mp h7
  simp only [L,List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or,
    List.nodup_nil,and_true] at nd
  have bond (a b : ℚ) (ha : a ∈ L.toFinset) (hb : b ∈ L.toFinset) (hn : a ≠ b) :
      0 ≤ 1+a*b := by
    obtain ⟨r,hr⟩ := hT.2 a ha b hb hn
    rw [add_comm,hr]; exact mul_self_nonneg _
  have sp := bond τ x (by simp [L]) (by simp [L]) (by tauto)
  have spp : 0 < 1+τ*x := by
    apply lt_of_le_of_ne sp
    intro he
    have eq : τ=x := by linear_combination -xu - u*he
    exact nd.1.2.2.1 eq
  exact no_aligned_four_cycle bc xu yv (by tauto) (by tauto) (by tauto) (by tauto)
    (hT.1 τ (by simp)) spp (bond x u (by simp [L]) (by simp [L]) (by tauto))
    (bond y v (by simp [L]) (by simp [L]) (by tauto)) e₁ e₂ e₃ e₄

end ReflectedCycle
