import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Prime support and the unit residue at 7 for a parameter in the square-mean conic. -/

namespace MeanSupport

/-- Clear denominators in the square-mean conic. -/
theorem integral_mean {q : ℚ} (h : IsSquare (2*(1+q^2))) :
    ∃ n : ℤ, 2*((q.den:ℤ)^2+q.num^2)=n^2 := by
  obtain ⟨r,hr⟩ := h
  have hd : (q.den:ℚ) ≠ 0 := by positivity
  have hi : IsSquare (((2*((q.den:ℤ)^2+q.num^2)):ℤ):ℚ) := by
    refine ⟨r*q.den,?_⟩
    push_cast
    conv at hr => lhs; rw [←q.num_div_den]
    field_simp at hr
    linear_combination hr
  obtain ⟨n,hn⟩ := Rat.isSquare_intCast_iff.mp hi
  exact ⟨n,by simpa [sq] using hn⟩

theorem primitive_coordinates {p : ℕ} [Fact p.Prime] (q : ℚ) :
    ¬ ((q.num:ZMod p)=0 ∧ (q.den:ZMod p)=0) := by
  rintro ⟨hn,hd⟩
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp hn
  have b := (ZMod.natCast_eq_zero_iff q.den p).mp hd
  have ha : p ∣ q.num.natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr a)
  have := Nat.dvd_gcd ha b
  rw [q.reduced.gcd_eq_one] at this
  exact (Nat.Prime.not_dvd_one Fact.out) this

/-- Both primitive coordinates are odd. The statement includes signs and arbitrary denominators. -/
theorem odd_coordinates {q : ℚ} (h : IsSquare (2*(1+q^2))) :
    ¬ 2 ∣ q.num ∧ ¬ 2 ∣ q.den := by
  obtain ⟨n,e⟩ := integral_mean h
  let f : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have test : ∀ x y z : ZMod 8, 2*(y^2+x^2)=z^2 → (f x=0 ↔ f y=0) := by decide
  have he := congrArg (Int.castRingHom (ZMod 8)) e
  have par := test q.num q.den n (by simpa using he)
  rw [map_intCast,map_natCast,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.natCast_eq_zero_iff] at par
  have hprim := primitive_coordinates (p:=2) q
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.natCast_eq_zero_iff] at hprim
  tauto

/-- Only primes splitting in Q(√2) occur in a reduced parameter of Problem R / the zero orbit. -/
theorem allowed_prime {q : ℚ} (h : IsSquare (2*(1+q^2)))
    {p : ℕ} [Fact p.Prime] (hp : (p:ℤ) ∣ q.num ∨ p ∣ q.den) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have hp2 : p≠2 := by rintro rfl; obtain ⟨a,b⟩ := odd_coordinates h; tauto
  obtain ⟨n,e⟩ := integral_mean h
  have he := congrArg (Int.castRingHom (ZMod p)) e
  have hE : 2*((q.den:ZMod p)^2+(q.num:ZMod p)^2) = (n:ZMod p)^2 := by simpa using he
  apply (ZMod.exists_sq_eq_two_iff hp2).mp
  have hprim := primitive_coordinates (p:=p) q
  rcases hp with hn|hd
  · have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mpr hn
    have hd : (q.den:ZMod p)≠0 := fun hz => hprim ⟨hn,hz⟩
    rw [hn] at hE
    exact ⟨(n:ZMod p)/q.den,by field_simp; linear_combination hE⟩
  · have hd := (ZMod.natCast_eq_zero_iff q.den p).mpr hd
    have hn : (q.num:ZMod p)≠0 := fun hz => hprim ⟨hz,hd⟩
    rw [hd] at hE
    exact ⟨(n:ZMod p)/q.num,by field_simp; linear_combination hE⟩

/-- At 7, two nonzero reduced coordinates also agree up to sign. -/
theorem seven_unit_classes {q : ℚ} (h : IsSquare (2*(1+q^2)))
    (hn : ¬ (7:ℤ)∣q.num) (hd : ¬ 7∣q.den) :
    (q.num:ZMod 7)=(q.den:ZMod 7) ∨ (q.num:ZMod 7)= -(q.den:ZMod 7) := by
  have test : ∀ a b c : ZMod 7, a≠0 → b≠0 → 2*(b^2+a^2)=c^2 → a=b ∨ a= -b := by decide
  obtain ⟨n,e⟩ := integral_mean h
  exact test q.num q.den n (fun h => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
    (fun h => hd ((ZMod.natCast_eq_zero_iff _ _).mp h))
    (by simpa using congrArg (Int.castRingHom (ZMod 7)) e)

end MeanSupport
