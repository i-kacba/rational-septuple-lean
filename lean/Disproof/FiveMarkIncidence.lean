import Disproof.RegularFourLinks
import Disproof.ZeroPairIncidence

namespace FiveMarkIncidence

open FourLocalGeometry (quad fifth)

/-- The regular-fourth polynomial is monic, even when a radicand vanishes. -/
theorem no_three_fourths {a b c d e f : ℚ} (hde : d≠e) (hdf : d≠f) (hef : e≠f)
    (D : quad a b c d=0) (E : quad a b c e=0) (F : quad a b c f=0) : False := by
  have H := RegularFourLinks.other_fourths hde D E
  have J := RegularFourLinks.other_fourths hdf D F
  exact hef (by linarith only [H,J])

/-- Through a fixed zero pair, the remaining pairs of regular fours are disjoint. -/
theorem zero_four_matching {p q a b c : ℚ} (h : p*q = -1) (hbc : b≠c)
    (B : quad p q a b=0) (C : quad p q a c=0) : False := by
  have hb := (ZeroPairIncidence.quad_iff h).mp B
  have hc := (ZeroPairIncidence.quad_iff h).mp C
  exact hbc (by linarith only [hb,hc])

private theorem nonzero_bond {p q a b : ℚ} (h : p*q= -1) (ha : p≠a) (hb : p≠b)
    (s : a+b=p+q) : 1+a*b≠0 := by
  intro H
  exact (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb))
    (by linear_combination H-p*s-h : (p-a)*(p-b)=0)

/-- If two disjoint outsider pairs give regular fours through the same zero pair,
their union cannot be a third regular four. -/
theorem zero_four_rectangle {p q a b c d : ℚ} (h : p*q = -1) (ha : p≠a)
    (hb : p≠b) (hc : p≠c) (hd : p≠d) (A : quad p q a b=0)
    (B : quad p q c d=0) (C : quad a b c d=0) : False := by
  have s := (ZeroPairIncidence.quad_iff h).mp A
  have t := (ZeroPairIncidence.quad_iff h).mp B
  unfold FourLocalGeometry.quad at C
  rw [s,t,sub_self] at C
  exact (mul_ne_zero (nonzero_bond h ha hb s) (nonzero_bond h hc hd t))
    (by linear_combination -C/4)

end FiveMarkIncidence
