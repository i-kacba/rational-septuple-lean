import Disproof.MirrorPacking

namespace MirrorCollision
open MirrorPacking

def row (v : Formula) (s : List Formula) := s.foldr (fun a z => a+v*z) 0
def matrix (s : List (List ℤ)) := row .y (s.map (fun v => row .x (v.map .num)))

/-- Homogenized polynomial in ascending coefficient order, with specified leading coefficient. -/
def hom {R : Type*} [CommRing R] (l : ℤ) (a b : R) : List ℤ → R
  | [] => l
  | c::cs => (c:R)*b^(cs.length+1)+a*hom l a b cs

def form (l : ℤ) (cs : List ℤ) : Formula := cs.foldr (fun c z => Formula.num c+Formula.y*z) (.num l)

theorem form_value (l : ℤ) (cs : List ℤ) (x y : ℚ) : (form l cs).val x y=hom l y 1 cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => change (c:ℚ)+y*(form l cs).val x y=_; simp only [hom,one_pow,mul_one,ih]

private theorem scale (l : ℤ) (cs : List ℤ) (a b : ℚ) (hb : b≠0) :
    hom l (a/b) 1 cs * b^cs.length=hom l a b cs := by
  induction cs with
  | nil => simp [hom]
  | cons c cs ih =>
    simp only [hom, List.length_cons,one_pow,mul_one,pow_succ]
    rw [← ih]; field_simp [hb] <;> ring

private theorem map_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (l : ℤ) (cs : List ℤ) (a b : R) : f (hom l a b cs)=hom l (f a) (f b) cs := by
  induction cs with
  | nil => simp [hom]
  | cons c cs ih => simp only [hom,map_add,map_mul,map_pow,map_intCast,ih]

theorem no_root (p : ℕ) [NeZero p] (hp : p.Prime) (l : ℤ) (cs : List ℤ)
    (cert : ∀ a b : ZMod p, hom l a b cs=0 → a=0 ∧ b=0) (y : ℚ) : hom l y 1 cs ≠ 0 := by
  intro e
  have h := scale l cs (y.num:ℚ) (y.den:ℚ) (by positivity)
  rw [y.num_div_den,e,zero_mul] at h
  have cast := map_hom (Int.castRingHom ℚ) l cs y.num (y.den:ℤ)
  simp only [Int.coe_castRingHom,Int.cast_natCast] at cast
  have hz : hom l y.num (y.den:ℤ) cs=0 := by exact_mod_cast cast.trans h.symm
  have hm := map_hom (Int.castRingHom (ZMod p)) l cs y.num (y.den:ℤ)
  rw [hz,map_zero] at hm
  obtain ⟨ha,hb⟩ := cert _ _ hm.symm
  have hna := (ZMod.intCast_zmod_eq_zero_iff_dvd y.num p).mp ha
  have hnb := (ZMod.natCast_eq_zero_iff y.den p).mp (by simpa using hb)
  exact hp.not_dvd_one (y.reduced ▸ Nat.dvd_gcd (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hna) hnb)

def quartic {R : Type*} [CommRing R] (f₀ f₁ f₂ f₃ f₄ n d : R) : R :=
  f₀*d^4+f₁*n*d^3+f₂*n^2*d^2+f₃*n^3*d+f₄*n^4

/-- Cross multiplication also covers a vanishing quadratic leading coefficient. -/
theorem second_root (a b c f₀ f₁ f₂ f₃ f₄ z q : ℚ)
    (hq : a*q^2+b*q+c=0) (hz : a*z^2+b*z+c=0) (hne : z≠q)
    (hh : quartic f₀ f₁ f₂ f₃ f₄ z 1=0) : quartic f₀ f₁ f₂ f₃ f₄ (-b-a*q) a=0 := by
  have h : (z-q)*(a*z+a*q+b)=0 := by linear_combination hz-hq
  have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have h'' : -b-a*q=z*a := by linarith
  rw [h'']; unfold quartic at *; linear_combination a^4*hh

end MirrorCollision
