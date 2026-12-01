import Disproof.QuintupleIncidence

namespace PiezasIncidence

open FourLocalGeometry (quad fifth lead mid)

private theorem paired {A B p q E F : ℚ} (hL : (1-p*q)^2≠0)
    (matchEq : (1-p*q)^2=4*(1+p)*(1+q))
    (hs : (1-p*q)^2*E=2*((1+p*q+2*q)*A+(1+p*q+2*p)*B))
    (hp : (1-p*q)^2*F=(A-B)^2-4*(1+p)*(1+q)) :
    (A-E)^2-4*(1+p)*(1+F)=0 := by
  let L := (1-p*q)^2
  let N := (1+p*q+2*q)*A+(1+p*q+2*p)*B
  let C := (A-B)^2-4*(1+p)*(1+q)
  have cert : (L*A-2*N)^2-4*(1+p)*L*(L+C)=0 := by
    dsimp [L,N,C]
    linear_combination (( (1-p*q)^2-4*q)*A^2-4*(p*q+1)*A*B-4*p*B^2-4*(p+1)*(p*q-1)^2)*matchEq
  change L*E=2*N at hs
  change L*F=C at hp
  rw [← hs,← hp] at cert
  exact (mul_eq_zero.mp (show L^2*((A-E)^2-4*(1+p)*(1+F))=0 by linear_combination cert)).resolve_left
    (pow_ne_zero 2 hL)

/-- A Piezas board with its two distinct fifths forces a regular quadruple on
each matched pair together with those two fifths. The formula includes zero radicands. -/
theorem induced_fours {a b c d e f : ℚ} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hef : e≠f) (he : fifth a b c d e=0) (hf : fifth a b c d f=0)
    (hm : lead a b c d = 4*(1+a*b)*(1+c*d)) :
    quad a b e f=0 ∧ quad c d e f=0 := by
  have hn := QuintupleIncidence.sibling_lead hab hac hbc hef he hf
  obtain ⟨hs,hp⟩ := FourLocalGeometry.vieta _ _ _ _ _ _ he hf hef
  unfold FourLocalGeometry.quad FourLocalGeometry.mid FourLocalGeometry.lead at *
  constructor
  · exact paired hn hm (by linear_combination hs) hp
  · apply paired (p:=c*d) (q:=a*b) (B:=a+b)
    · simpa only [mul_comm] using hn
    · linear_combination hm
    · linear_combination hs
    · linear_combination hp

end PiezasIncidence
