import Disproof.RankZeroExclusions
import Disproof.DKMSFermatLines
import Disproof.FourMarkSignedConic
import Disproof.QuintupleIncidence

/-! Remaining elliptic endpoints in the zero-pair, reflected DKMS, and signed charts. -/
namespace RankZeroAnchors
open FourLocalGeometry (quad fifth)

theorem quartic {a w : ℚ} (ha : a≠0) (h : w^2=a^4-a^2+1) : a^2=1 := by
  rcases RankZeroExclusions.anchor (x:=a^2) (y:=a*w)
    (by unfold DescentIsogeny.Curve; linear_combination a^2*h) with e|e
  · exact (pow_ne_zero 2 ha e).elim
  · exact e

theorem unit_fibre {x w : ℚ} (hx : x≠0) (h : w^2=2*(1+x^4)) : x^2=1 := by
  rcases DKMSFermatLines.abscissae (x:=2*x^2) (y:=2*x*w) (by linear_combination 4*x^2*h) with e|e
  · exact (mul_ne_zero (by norm_num : (2:ℚ)≠0) (pow_ne_zero 2 hx) e).elim
  · linarith

theorem no_strong_third {a b t : ℚ} (zero : a*b= -1) (third : t=a+b)
    (strong : IsSquare (1+t^2)) : t=0 := by
  obtain ⟨v,V⟩ := strong
  have ha : a≠0 := by intro z; norm_num [z] at zero
  have at' : a*t=a^2-1 := by linear_combination a*third+zero
  have E := quartic (w:=a*v) ha (by linear_combination -a^2*V+(a*t+(a^2-1))*at')
  exact (mul_eq_zero.mp (show a*t=0 by linear_combination at'+E)).resolve_left ha

/-- Two anchored fives meeting in t and a crossing anchored four force t to be strong. -/
theorem crossing_strong {t i j k l : ℚ} (ij : 1+i*j≠0)
    (I : (1+t*i)*k=j-t) (J : (1+t*j)*l=i-t)
    (bonds : ∀ s∈[1+t*i,1+t*j,1+k*l,1+i*j], IsSquare s) : IsSquare (1+t^2) := by
  have E : (1+t*i)*(1+t*j)*(1+k*l)=(1+i*j)*(1+t^2) := by
    linear_combination (1+t*j)*l*I+(j-t)*J
  have sq := ((bonds _ (by simp : 1+t*i∈_)).mul (bonds _ (by simp : 1+t*j∈_))).mul
    (bonds _ (by simp : 1+k*l∈_))
  rw [E] at sq
  have div := sq.div (bonds (1+i*j) (by simp))
  simpa [mul_div_cancel_left₀ _ ij] using div

theorem no_crossing_regular_third {a b t i j k l : ℚ} (zero : a*b= -1)
    (third : t=a+b) (hai : a≠i) (haj : a≠j)
    (F : quad a b i j=0) (G : fifth a b i k t=0) (H : fifth a b j l t=0)
    (bonds : ∀ s∈[1+t*i,1+t*j,1+k*l,1+i*j], IsSquare s) : t=0 := by
  have S : a+b=i+j := by
    unfold FourLocalGeometry.quad at F; rw [zero] at F; norm_num at F; linarith
  have ij : 1+i*j≠0 := by
    intro e
    exact (mul_ne_zero (sub_ne_zero.mpr hai) (sub_ne_zero.mpr haj))
      (by linear_combination a*S+e-zero)
  rw [QuintupleIncidence.zero_pair_fifth zero,sq_eq_zero_iff] at G H
  apply no_strong_third zero third
  exact crossing_strong ij (by linear_combination G+S) (by linear_combination H+S) bonds

theorem reflected_dkms {t w : ℚ} (ht : 0<t) (h : w^2=(3-t^2)*(1+t^2)) : t=1 := by
  obtain e|e|e|e|e := RankZeroExclusions.reciprocal_points (x:=1-t^2) (y:=t*w)
    (by linear_combination t^2*h)
  · exact absurd (show IsSquare (3:ℚ) from ⟨t,by linear_combination e⟩) (by decide +kernel)
  · nlinarith
  · nlinarith
  · nlinarith only [e,sq_nonneg t]
  · nlinarith only [e,sq_nonneg t]

theorem signed_quartic {r y : ℚ} (h : r+3≠0) (h1 : r≠ -1) (h2 : 3*r+1≠0)
    (quartic : y^2=(r+3)*(3*r+1)*(r^2+3*r+1)) : False := by
  apply FourMarkSignedConic.no_ordinary h h1 h2 quartic
  intro x z hh; exact (RankZeroExclusions.signed_points hh).symm

end RankZeroAnchors
