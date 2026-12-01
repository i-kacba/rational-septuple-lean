import Disproof.QuintupleIncidence

/-! A four-omission star with a regular four on one common entry and three omitted
leaves maps to the conductor-66 elliptic curve in `elliptic_obstruction`. -/
namespace FourOmissionElliptic66

open FourOmissions (cut e₁ e₂ e₃)
open FourLocalGeometry (quad fifth)

private def F (P v w : ℚ) := -4*P^2*v - 3*P^2 + v^2*w^4 + w^3*(-2*P*v^2 - 2*v^3) + w^2*(P^2*v^2 - 2*P*v^3 - 12*P*v^2 - 6*P*v + v^4) + w*(-6*P^2*v - 4*P^2 - 6*P*v^2 - 4*P*v)
private def R (P v w : ℚ) := -3*P^2*v^2 - 24*P^2*v - 16*P^2 + 12*P*v^3 + 20*P*v^2 + 8*P*v + 4*v^2*w^3 + w^2*(-8*P*v^2 - 8*v^3 - 3*v^2) + w*(4*P^2*v^2 - 8*P*v^3 - 42*P*v^2 - 24*P*v + 4*v^4 + 4*v^3)
private def resultant (P v : ℚ) := P^2*(v + 1)^3*(144*P^4*v^3 + 128*P^4*v^2 - 1224*P^3*v^4 - 5696*P^3*v^3 - 11880*P^3*v^2 - 10800*P^3*v - 3456*P^3 + 2889*P^2*v^5 + 14052*P^2*v^4 + 28134*P^2*v^3 + 24516*P^2*v^2 + 7641*P^2*v - 1224*P*v^6 - 5696*P*v^5 - 11880*P*v^4 - 10800*P*v^3 - 3456*P*v^2 + 144*v^7 + 128*v^6)

-- Last-column cofactors of the cubic/quartic Sylvester matrix, with their common
-- polynomial factor removed before verification. No division in a specialization.
private theorem eliminate (P v w : ℚ) (hf : F P v w=0) (hr : R P v w=0) :
    resultant P v=0 := by
  unfold F at hf
  unfold R at hr
  unfold resultant
  linear_combination ((8*v*(32*P^2*v^3 + 123*P^2*v^2 + 165*P^2*v + 72*P^2 - 16*P*v^4 - 69*P*v^3 - 111*P*v^2 - 54*P*v + 2*v^5))*w^2
      + (-2*v*(256*P^3*v^3 + 948*P^3*v^2 + 1180*P^3*v + 480*P^3 + 128*P^2*v^4 + 666*P^2*v^3 + 1303*P^2*v^2 + 1113*P^2*v + 342*P^2 - 112*P*v^5 - 576*P*v^4 - 1079*P*v^3 - 765*P*v^2 - 162*P*v + 16*v^6 + 6*v^5))*w^1
      + (256*P^4*v^4 + 768*P^4*v^3 + 768*P^4*v^2 + 256*P^4*v - 640*P^3*v^5 - 4224*P^3*v^4 - 11762*P^3*v^3 - 16166*P^3*v^2 - 10560*P^3*v - 2592*P^3 + 528*P^2*v^6 + 3184*P^2*v^5 + 8443*P^2*v^4 + 11293*P^2*v^3 + 7095*P^2*v^2 + 1629*P^2*v - 160*P*v^7 - 752*P*v^6 - 1436*P*v^5 - 1296*P*v^4 - 432*P*v^3 + 16*v^8 + 16*v^7))*hf
    + ((-2*v*(32*P^2*v^3 + 123*P^2*v^2 + 165*P^2*v + 72*P^2 - 16*P*v^4 - 69*P*v^3 - 111*P*v^2 - 54*P*v + 2*v^5))*w^3
      + (v*(128*P^3*v^3 + 474*P^3*v^2 + 590*P^3*v + 240*P^3 + 64*P^2*v^4 + 285*P^2*v^3 + 467*P^2*v^2 + 309*P^2*v + 63*P^2 - 56*P*v^5 - 264*P*v^4 - 436*P*v^3 - 216*P*v^2 + 8*v^6))*w^2
      + (-64*P^4*v^4 - 192*P^4*v^3 - 192*P^4*v^2 - 64*P^4*v + 160*P^3*v^5 + 1152*P^3*v^4 + 3296*P^3*v^3 + 4484*P^3*v^2 + 2820*P^3*v + 648*P^3 - 132*P^2*v^6 - 780*P^2*v^5 - 2020*P^2*v^4 - 2638*P^2*v^3 - 1614*P^2*v^2 - 360*P^2*v + 40*P*v^7 + 162*P*v^6 + 230*P*v^5 + 108*P*v^4 - 4*v^8)*w^1
      + (P*(-48*P^3*v^4 - 144*P^3*v^3 - 144*P^3*v^2 - 48*P^3*v + 216*P^2*v^5 + 1352*P^2*v^4 + 3520*P^2*v^3 + 4584*P^2*v^2 + 2898*P^2*v + 702*P^2 - 99*P*v^6 - 637*P*v^5 - 1799*P*v^4 - 2565*P*v^3 - 1728*P*v^2 - 432*P*v + 12*v^7 + 32*v^6 + 16*v^5)))*hr

private def constraint (v T : ℚ) := 144*T^2*v+128*T^2-648*T*v^2-3888*T*v-3456*T+729*v^3
private def branch (s T : ℚ) := 4*(3*s-1)*T-27*(s+1)^3

private theorem scale {p q a b c d : ℚ} (hp : p≠0) (hq : q≠0)
    (A : e₁ a b c d=2*(p+q)) (B : e₂ a b c d=(p+q)^2-12-4*(p*q)-6/(p*q))
    (C : e₃ a b c d=(p+q)*(6*(p*q)+4)/(p*q)^2) (D : a*b*c*d= -(3+4*(p*q))/(p*q)^2)
    (reg : quad p a b c=0) : F (p^2) (p*q) (p*d)=0 ∧ R (p^2) (p*q) (p*d)=0 := by
  have Q : d^4-e₁ a b c d*d^3+e₂ a b c d*d^2-e₃ a b c d*d+a*b*c*d=0 := by
    unfold e₁ e₂ e₃; ring
  have P : (p+(e₁ a b c d-d))^2-4*(1+p*(e₁ a b c d-d)
      +(e₂ a b c d-d*(e₁ a b c d-d))
      +p*(e₃ a b c d-d*(e₂ a b c d-d*(e₁ a b c d-d))))=0 := by
    unfold e₁ e₂ e₃; unfold FourLocalGeometry.quad at reg; linear_combination reg
  constructor
  · have eq : F (p^2) (p*q) (p*d)=p^4*(p*q)^2*
        (d^4-e₁ a b c d*d^3+e₂ a b c d*d^2-e₃ a b c d*d+a*b*c*d) := by
      rw [A,B,C,D]; unfold F; field_simp [hp,hq] <;> ring
    rw [eq,Q,mul_zero]
  · have eq : R (p^2) (p*q) (p*d)=p^2*(p*q)^2*
        ((p+(e₁ a b c d-d))^2-4*(1+p*(e₁ a b c d-d)+(e₂ a b c d-d*(e₁ a b c d-d))+
          p*(e₃ a b c d-d*(e₂ a b c d-d*(e₁ a b c d-d))))) := by
      rw [A,B,C]; unfold R; field_simp [hp,hq] <;> ring
    rw [eq,P,mul_zero]

private theorem signed_root {p q : ℚ} (hp : p≠0) (hn : 1+p*q≠0)
    (sq : IsSquare (1+p*q)) (res : resultant (p^2) (p*q)=0) :
    let k := (p*q)*(p-q)/(1+p*q)
    ∃ s : ℚ, 1+p*q=s^2 ∧ branch s (k^2)=0 := by
  dsimp only
  let k := (p*q)*(p-q)/(1+p*q)
  have K : k*(1+p*q)=(p*q)*(p-q) := div_mul_cancel₀ _ hn
  let clear (v x y : ℚ) := (144*v+128)*x^4 -
    (648*v^2+3888*v+3456)*x^2*y^2 +729*v^3*y^4
  have clearK : (1+p*q)^4*constraint (p*q) (k^2) = clear (p*q) ((p*q)*(p-q)) (1+p*q) := by
    rw [← K]; unfold clear constraint; ring
  have E : q^2*resultant (p^2) (p*q) = p^6*(1+p*q)^7*constraint (p*q) (k^2) := by
    calc
      _ = p^6*(1+p*q)^3*clear (p*q) ((p*q)*(p-q)) (1+p*q) := by unfold resultant clear; ring
      _ = _ := by rw [← clearK]; ring
  have C : constraint (p*q) (k^2)=0 := (mul_eq_zero.mp
    (show p^6*(1+p*q)^7*constraint (p*q) (k^2)=0 by rw [← E,res,mul_zero])).resolve_left
      (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hn))
  obtain ⟨s,hs⟩ := sq
  have V : p*q=s^2-1 := by linear_combination hs
  rw [V] at C
  have Z : branch s (k^2)*branch (-s) (k^2)=0 := by
    unfold branch; unfold constraint at C; linear_combination -C
  rcases mul_eq_zero.mp Z with h|h
  · exact ⟨s,by linear_combination hs,h⟩
  · exact ⟨-s,by linear_combination hs,h⟩

private theorem decode {p q s : ℚ} (hs : 1+p*q=s^2) (hn : 1+p*q≠0)
    (ht : p*q≠0) (H : branch s (((p*q)*(p-q)/(1+p*q))^2)=0) :
    ∃ X Y : ℚ, Y^2=X^3+73*X^2+1848*X+17424 ∧ X≠0 ∧ X≠ -24 ∧ X≠ -33 := by
  let k := (p*q)*(p-q)/(1+p*q)
  change branch s (k^2)=0 at H
  unfold branch at H
  have sp : s+1≠0 := by intro h; exact ht (by nlinarith only [hs,h])
  have bad2 : 5*s-2≠0 := by
    intro h; have s2 : s=2/5 := by linarith
    rw [s2] at H
    exact (by decide +kernel : ¬IsSquare (9261/100:ℚ)) ⟨k,by linear_combination -5*H/4⟩
  have third : 3*s-1≠0 := by
    intro h; rw [h] at H; exact (pow_ne_zero 3 sp) (by linarith only [H])
  have K : k*(1+p*q)=(p*q)*(p-q) := by dsimp [k]; field_simp
  have I : 4*(s-1)^2*(3*s-1)*(p+q)^2=(s+1)*(5*s-2)^2*(3*s^2-4*s+4) := by
    -- Replace p*q by s²−1 only after using (p+q)²=(p−q)²+4pq.
    have V : p*q=s^2-1 := by linarith only [hs]
    have K₂ := congrArg (fun z : ℚ => z^2) K
    have H₂ : k^2*s^4=(s^2-1)^2*(p-q)^2 := by
      rw [hs,V] at K₂; simpa only [mul_pow,← pow_mul] using K₂
    have J : (s+1)^2 * (4*(s-1)^2*(3*s-1)*(p+q)^2-
        (s+1)*(5*s-2)^2*(3*s^2-4*s+4))=0 := by
      linear_combination s^4*H-4*(3*s-1)*H₂ + 16*(s^2-1)^2*(3*s-1)*V
    exact sub_eq_zero.mp ((mul_eq_zero.mp J).resolve_left (pow_ne_zero 2 sp))
  let y := 2*(s-1)*(3*s-1)*(p+q)/(5*s-2)
  have square : y^2=(s+1)*(3*s-1)*(3*s^2-4*s+4) := by
    unfold y
    rw [div_pow, div_eq_iff (pow_ne_zero 2 bad2)]
    linear_combination (3*s-1)*I
  refine ⟨-44/(s+1),-44*y/(s+1)^2,?_,by exact div_ne_zero (by norm_num) sp,?_,?_⟩
  · field_simp [sp]; linear_combination 1936*square
  · intro h
    have eq := (div_eq_iff sp).mp h
    have s5 : s=5/6 := by linarith only [eq]
    rw [s5] at H
    exact (by decide +kernel : ¬IsSquare (1331/48:ℚ)) ⟨k,by linear_combination -H/6⟩
  · intro h; have eq := (div_eq_iff sp).mp h
    exact third (by linarith only [eq])

/-- Four regular quintuple omissions through p,q, and one regular four on p and three
leaves, force a rational affine point outside the three torsion abscissae of the stated
elliptic curve. The nonexistence of such a point is a separate arithmetic statement. -/
theorem elliptic_obstruction {p q a b c d : ℚ} (hp : p≠0) (hq : q≠0)
    (hn : a*b*c*d≠0) (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) (hpa : p≠a) (hpb : p≠b)
    (bond : IsSquare (1+p*q)) (reg : quad p a b c=0)
    (A : fifth p q b c d=0) (B : fifth p q a c d=0)
    (C : fifth p q a b d=0) (D : fifth p q a b c=0) :
    ∃ X Y : ℚ, Y^2=X^3+73*X^2+1848*X+17424 ∧ X≠0 ∧ X≠ -24 ∧ X≠ -33 := by
  have z : 1+p*q≠0 := by
    intro H
    exact hcd (QuintupleIncidence.zero_pair_unique (by linarith only [H]) hpa hpb D C)
  have roots : ∀ x∈[a,b,c,d], cut (e₁ a b c d+(p+q)) (e₂ a b c d+(p+q)*e₁ a b c d+p*q)
      ((p*q)*e₃ a b c d+(p+q)*(a*b*c*d)) ((p*q)*(a*b*c*d)) x=0 := by
    intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    unfold cut e₁ e₂ e₃
    unfold FourLocalGeometry.fifth FourLocalGeometry.lead FourLocalGeometry.mid FourLocalGeometry.quad at A B C D
    rcases hx with hx|hx|hx|hx <;> rw [hx]
    · linear_combination a^2*A
    · linear_combination b^2*B
    · linear_combination c^2*C
    · linear_combination d^2*D
  obtain ⟨e,f,g,h⟩ := FourOmissions.four_roots (mul_ne_zero hp hq) hn hab hac had hbc hbd hcd roots
  obtain ⟨mf,mr⟩ := scale hp hq e f g h reg
  obtain ⟨s,hs,eq⟩ := signed_root hp z bond (eliminate _ _ _ mf mr)
  exact decode hs z (mul_ne_zero hp hq) eq

end FourOmissionElliptic66
