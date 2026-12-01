import Mathlib

/-! Explicit naive-height estimate for doubling on the conductor-66 model. -/
namespace Elliptic66Height

def H (x : ℚ) : ℕ := max x.num.natAbs x.den

private def P (a b : ℤ) := (a^2-297*b^2)^2
private def Q (a b : ℤ) := 4*a*b*((a-13*b)^2+128*b^2)

/-- The two homogeneous polynomials defining the doubling abscissa have a
uniform common-divisor bound on primitive pairs. -/
private theorem common {a b c : ℤ} (red : IsCoprime a b) (p : c ∣ P a b) (q : c ∣ Q a b) :
    c ∣ 180652032 := by
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := q
  have B : c ∣ 180652032*b^7 := by
    refine ⟨(12*a^2*b-208*a*b^2+2048*b^3)*i+
      (-3*a^3-26*a^2*b+1485*a*b^2+15444*b^3)*j,?_⟩
    unfold P at hi; unfold Q at hj
    linear_combination (12*a^2*b-208*a*b^2+2048*b^3)*hi+
      (-3*a^3-26*a^2*b+1485*a*b^2+15444*b^3)*hj
  have A : c ∣ 2048*a^7 := by
    refine ⟨(1058508*b^2*a-61776*b*a^2+2048*a^3)*i+
        (-78594219*b^3-2293434*b^2*a+441045*b*a^2+15444*a^3)*j,?_⟩
    unfold P at hi; unfold Q at hj
    linear_combination (1058508*b^2*a-61776*b*a^2+2048*a^3)*hi+
        (-78594219*b^3-2293434*b^2*a+441045*b*a^2+15444*a^3)*hj
  obtain ⟨r,s,e⟩ := red.pow (m:=7) (n:=7)
  obtain ⟨u,hu⟩ := A
  obtain ⟨v,hv⟩ := B
  exact ⟨88209*r*u+s*v,by linear_combination 88209*r*hu+s*hv-180652032*e⟩

private theorem arch {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    (max a b)^4 ≤ 64*max (P a b) (Q a b) := by
  have hp := le_max_left (P a b) (Q a b)
  have hq := le_max_right (P a b) (Q a b)
  change (a^2-297*b^2)^2 ≤ max (P a b) (Q a b) at hp
  change 4*a*b*((a-13*b)^2+128*b^2) ≤ max (P a b) (Q a b) at hq
  by_cases h : a≥b
  · rw [max_eq_left h]
    by_cases large : 32*b≤a
    · have h2 : (32*b)^2 ≤ a^2 := by gcongr
      have L : a^2 ≤ 2*(a^2-297*b^2) := by nlinarith only [h2,sq_nonneg b]
      have h4 : (a^2)^2 ≤ (2*(a^2-297*b^2))^2 := by gcongr
      nlinarith only [h4,hp,sq_nonneg (a^2-297*b^2)]
    · have h3 : a^3≤(32*b)^3 := by gcongr; omega
      have scaled := mul_le_mul_of_nonneg_left h3 ha.le
      have pos := mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (a-13*b))
      nlinarith only [hq,scaled,pos]
  · have ba : a≤b := by omega
    rw [max_eq_right ba]
    have h2 : a^2 ≤ b^2 := by gcongr
    have L : b^2 ≤ 297*b^2-a^2 := by nlinarith only [h2,sq_nonneg b]
    have h4 : (b^2)^2 ≤ (297*b^2-a^2)^2 := by gcongr
    nlinarith only [h4,hp,sq_nonneg (a^2-297*b^2)]

theorem double_height {w v : ℚ} (hw : 0 < w)
    (hv : v=(w^2-297)^2/(4*w*(w^2-26*w+297))) :
    (H w)^4 ≤ 64*180652032*H v := by
  let a := w.num
  let b : ℤ := w.den
  have ha : 0 < a := Rat.num_pos.mpr hw
  have hb : 0 < b := by dsimp [b]; exact_mod_cast w.den_pos
  have Hq : 0 < Q a b := by unfold Q; positivity
  have castb : (b:ℚ)≠0 := by exact_mod_cast hb.ne'
  have proj : v=Rat.divInt (P a b) (Q a b) := by
    rw [Rat.divInt_eq_div, hv]
    have h := w.num_div_den.symm
    change w=(a:ℚ)/b at h
    have hpos : 0 < w^2-26*w+297 := by nlinarith only [sq_nonneg (w-13)]
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (by decide) hw.ne') hpos.ne')
      (by exact_mod_cast Hq.ne')).mpr
    rw [h]; dsimp [P,Q]; push_cast
    field_simp [castb]; ring
  obtain ⟨c,hc,hd⟩ := Rat.num_den_mk Hq.ne' proj
  have hcpos : 0 < c := by
    have := v.den_pos
    exact pos_of_mul_pos_left (hd ▸ Hq) (by positivity)
  have cd := common w.isCoprime_num_den ⟨v.num,hc⟩ ⟨v.den,hd⟩
  have cb : c ≤ 180652032 := Int.le_of_dvd (by decide) cd
  have vmax1 : v.num ≤ (H v:ℤ) := by
    dsimp [H]; rw [Nat.cast_max,Int.natCast_natAbs]; exact le_trans (le_abs_self _) (le_max_left _ _)
  have vmax2 : (v.den:ℤ) ≤ H v := by exact_mod_cast le_max_right v.num.natAbs v.den
  have maxbound : max (P a b) (Q a b) ≤ 180652032*(H v:ℤ) := by
    rw [max_le_iff,hc,hd]
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_left vmax1 hcpos.le) (by gcongr)
    · exact le_trans (mul_le_mul_of_nonneg_left vmax2 hcpos.le) (by gcongr)
  have hmax : (H w:ℤ)=max a b := by
    simp only [H,Nat.cast_max,Int.natCast_natAbs]; change max |a| b=max a b
    rw [abs_of_pos ha]
  have z : ((H w:ℤ))^4 ≤ 64*180652032*(H v:ℤ) := by
    rw [hmax]; nlinarith only [arch ha hb,maxbound]
  exact_mod_cast z

theorem translate_height {x : ℚ} (hx : 0 < x) : H (297/x) ≤ 297*H x := by
  let a := x.num
  let b : ℤ := x.den
  let u := 297/x
  have ha : 0 < a := Rat.num_pos.mpr hx
  have hb : 0 < b := by dsimp [b]; exact_mod_cast x.den_pos
  have ha' : (a:ℚ)≠0 := by exact_mod_cast ha.ne'
  have eq : u=Rat.divInt (297*b) a := by
    dsimp [u]; rw [Rat.divInt_eq_div,← x.num_div_den]
    change 297/((a:ℚ)/b)=_
    push_cast; field_simp
  obtain ⟨c,hN,hD⟩ := Rat.num_den_mk ha.ne' eq
  have cp : 0 < c := pos_of_mul_pos_left (hD ▸ ha) (by positivity)
  have up : 0 < u.num := Rat.num_pos.mpr (div_pos (by decide) hx)
  have hab : (H x:ℤ)=max a b := by
    simp only [H,Nat.cast_max,Int.natCast_natAbs]; change max |a| b=max a b; rw [abs_of_pos ha]
  have Dpos : 0 < (u.den:ℤ) := by exact_mod_cast u.den_pos
  have hN' : u.num ≤ 297*b := by nlinarith only [hN,mul_nonneg (show 0≤c-1 by omega) up.le]
  have hD' : (u.den:ℤ) ≤ a := by nlinarith only [hD,mul_nonneg (show 0≤c-1 by omega) Dpos.le]
  change H u ≤ _
  have bound : (H u:ℤ) ≤ 297*(H x:ℤ) := by
    rw [hab]; simp only [H,Nat.cast_max,Int.natCast_natAbs,abs_of_pos up,max_le_iff]
    have := le_max_left a b
    have := le_max_right a b
    constructor <;> omega
  exact_mod_cast bound

end Elliptic66Height
