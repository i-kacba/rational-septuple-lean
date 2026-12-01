import Disproof.FourMarkTorsion9
import Disproof.RegularFourLinks
import Disproof.QuintupleIncidence

/-! A mixed Piezas triangle maps to the same conductor-54 elliptic curve as the
nine-torsion four-mark component. Only its finite-abscissa list is external. -/
namespace MixedTriangle
open FourLocalGeometry (quad lead mid fifth)

private theorem leaves {r Y A z Q : ℚ} (hr : r≠0) (hm : r-1≠0) (ht : 2*r-1≠0)
    (q : (r-1)^2*Q=2*r-1) (az : Y*z=A*Q) (collision : (r-1)^2*Y≠2*r-1)
    (V : (1-(r^2-1)*Q)^2*(2*A-9/4-(r^2-1)-Y)=2*
      ((1+(r^2-1)*Q+2*Q)*(A+(r^2-1))+(1+(r^2-1)*Q+2*(r^2-1))*(Y+z)))
    (H : (4*A-4*(r^2-1)-4*Y-3)^2=16*(A+(r^2-1)*Y)) :
    ∃ k : ℚ, k^2=(r-1)*(4*r^3-24*r^2-3*r-1) := by
  let P := r^2-1
  let K := (r-1)^2
  let B := 2*r-1
  let D := 4*(Y*(r-1)-1)
  let N := Y*(r-1)*(4*Y+2*r^2+3*r+4)
  have S : (K-P*B)^2*Y*(2*A-9/4-P-Y) =
      2*((K+P*B+2*B)*K*Y*(A+P)+(K+P*B+2*P*K)*(K*Y^2+A*B)) := by
    change K*Q=B at q
    rw [← q]
    change (1-P*Q)^2*(2*A-9/4-P-Y)=2*((1+P*Q+2*Q)*(A+P)+(1+P*Q+2*P)*(Y+z)) at V
    linear_combination K^2*Y*V+2*(1+P*Q+2*P)*K^2*az
  have E := (mul_eq_zero.mp (show (r^3*(r-1)*(2*r-1))*(D*A-N)=0 by
    dsimp [P,K,B] at S; dsimp [D,N]; linear_combination S)).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr) hm) ht)
  let j := 4*r^4-12*r^3-19*r^2+2*r+1
  let l := -8*r^3-4*r^2+2*r+1
  have H' : (4*N-D*(4*P+4*Y+3))^2-16*D*N-16*D^2*P*Y=0 := by
    rw [← sub_eq_zero.mp E]
    dsimp [P]; linear_combination D^2*H
  have J := (mul_eq_zero.mp (show ((r-1)^2*Y-(2*r-1))*(-16*r^2*Y^2+j*Y+l)=0 by
    dsimp [P,D,N] at H'; dsimp [j,l]; linear_combination H'/16)).resolve_left (sub_ne_zero.mpr collision)
  have W : (-32*r^2*Y+j)^2=(2*r^2+r+1)^2*((r-1)*(4*r^3-24*r^2-3*r-1)) := by
    dsimp [j,l] at J; dsimp [j]; linear_combination -64*r^2*J
  have nz : 2*r^2+r+1≠0 := by nlinarith only [sq_nonneg (4*r+1)]
  refine ⟨(-32*r^2*Y+j)/(2*r^2+r+1),?_⟩
  rw [div_pow]; apply (div_eq_iff (pow_ne_zero 2 nz)).mpr; linear_combination W

private theorem target {r k : ℚ} (hm : r-1≠0) (h : k^2=(r-1)*(4*r^3-24*r^2-3*r-1))
    (tor : FourMarkTorsion9.torsion_abscissae) : r= -1/2 ∨ r=0 ∨ r=1/2 := by
  let x := -6/(r-1)-3
  let w := 6*k/(r-1)^2
  have E : w^2=4*x^3-3*x^2-54*x+117 := by
    dsimp [w,x]; field_simp; linear_combination 36*h
  have T := tor x ((w-x-1)/2) (by linear_combination E/4)
  rcases T with t|t|t|t <;> dsimp [x] at t <;> field_simp at t <;> grind

/-- Two fifths e,f of the board ab|cd, plus the triangle through a,e on b,c,f. -/
theorem no_mixed_triangle {a b c d e f : ℚ} (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (had : a≠d) (hbe : b≠e) (hbc : b≠c) (hbf : b≠f) (hcf : c≠f) (hef : e≠f)
    (sq : IsSquare (1+a*b)) (lead_ne : lead a b c d≠0)
    (M : lead a b c d=4*(1+a*b)*(1+c*d))
    (ve : fifth a b c d e=0) (vf : fifth a b c d f=0)
    (bc : quad a e b c=0) (bf : quad a e b f=0) (cf : quad a e c f=0)
    (tor : FourMarkTorsion9.torsion_abscissae) : False := by
  obtain ⟨u,hu⟩ := sq
  have U : a*b=u^2-1 := by linear_combination hu
  have pair : ((u-1)^2*(c*d)-(2*u-1))*((u+1)^2*(c*d)+(2*u+1))=0 := by
    unfold FourLocalGeometry.lead at M; rw [U] at M; linear_combination M
  obtain ⟨r,P,Q⟩ : ∃ r : ℚ, a*b=r^2-1 ∧ (r-1)^2*(c*d)=2*r-1 := by
    rcases mul_eq_zero.mp pair with H|H
    · exact ⟨u,U,by linear_combination H⟩
    · exact ⟨-u,by linear_combination U,by linear_combination H⟩
  have hr : r≠0 := by
    intro z; rw [z] at P; norm_num at P; apply lead_ne; rw [M,P]; norm_num
  have hm : r-1≠0 := by intro z; rw [z] at Q; norm_num at Q; linarith
  have ht : 2*r-1≠0 := by intro z; rw [z] at Q; exact (mul_ne_zero (pow_ne_zero _ hm) (mul_ne_zero hc hd)) Q
  have prod := RegularFourLinks.triangle_product hbc hbf hcf bc bf cf
  have root : a*e= -3/4 := by linarith
  have S := RegularFourLinks.other_fourths hcf bc bf
  have fs : a*f=2*a^2-3/2-a*b-a*c := by linear_combination a*S+(a*b+1/2)*prod
  have V := (FourLocalGeometry.vieta _ _ _ _ _ _ ve vf hef).1
  have V' : (1-(a*b)*(c*d))^2*(a*e+a*f)=2*((1+(a*b)*(c*d)+2*(c*d))*
      (a^2+a*b)+(1+(a*b)*(c*d)+2*(a*b))*(a*c+a*d)) := by
    unfold FourLocalGeometry.lead FourLocalGeometry.mid at V; linear_combination a*V
  rw [fs,root,P] at V'
  have coll : (r-1)^2*(a*c)≠2*r-1 := by
    intro v
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hm) hc) (sub_ne_zero.mpr had)) (by linear_combination v-Q)
  obtain ⟨k,E⟩ := leaves (Y:=a*c) (z:=a*d) (A:=a^2) hr hm ht Q (by ring) coll
    (by linear_combination V') (by
      rw [← P]; unfold FourLocalGeometry.quad at bc
      have N : (a^2+a*e-a*b-a*c)^2=a^2*(1+b*c) := by
        linear_combination a^2*bc+4*a^2*(1+b*c)*(root)
      rw [root] at N; linear_combination 16*N)
  rcases target hm E tor with R|R|R
  · rw [R] at P; exact hbe (mul_left_cancel₀ ha (by linear_combination P-root))
  · exact hr R
  · apply ht; linarith

end MixedTriangle
