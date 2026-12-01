import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! The split cubic and the inverse of the regular-extension sine chart. -/
namespace RegularGeometry

theorem product_curve (a b α β : ℚ) (hα : α^2=1-a^2) (hβ : β^2=1-b^2) :
    (a^2*α*β)^2 = (-a^2)*(-a^2+1)*(-a^2+(a*b)^2) := by
  rw [mul_pow,mul_pow,hα,hβ]; ring

theorem product_discriminant (t : ℚ) :
    (16:ℚ)*((-1:ℚ)-0)^2*((-t^2)-0)^2*((-1)-(-t^2))^2 =
      16*t^4*(1-t^2)^2 := by ring

theorem sine_lift (a b α β : ℚ) (hα : α^2=1-a^2) (hβ : β^2=1-b^2)
    (hp : 1+a*b ≠ 0) (hm : 1-a*b ≠ 0)
    (sp : IsSquare (1+a*b)) (sm : IsSquare (1-a*b)) :
    let x := α*β/(1+a*b)
    let y := α*β/(1-a*b)
    IsSquare ((1+x)*(1+y)) := by
  dsimp only
  have h : (1+α*β/(1+a*b))*(1+α*β/(1-a*b)) = (α+β)^2/((1+a*b)*(1-a*b)) := by
    field_simp [hp,hm]
    linear_combination (β^2-1)*hα-a^2*hβ
  rw [h]; exact (IsSquare.sq _).div (sp.mul sm)

private theorem circle_pair (x y c e : ℚ) (hc : c^2=1-x^2) (he : e^2=1-y^2) :
    let W := (1+x)*(1+y)
    (W-c*e)^2=2*W*(1+x*y-c*e) ∧
    (x+y)^2-(y*c+x*e)^2=2*x*y*(1+x*y-c*e) := by
  constructor
  · linear_combination e^2*hc+(1-x^2)*he
  · linear_combination -y^2*hc-x^2*he

theorem sine_reconstruct (x y c e r s g : ℚ) (hd : x+y ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hg : g ≠ 0) (hc : c^2=1-x^2) (he : e^2=1-y^2)
    (hr : r^2=2*x/(x+y)) (hs : s^2=2*y/(x+y)) (hw : g^2=(1+x)*(1+y)) :
    let d := x+y
    let a := (y*c+x*e)/d
    let b := (y*c-x*e)/d
    let W := (1+x)*(1+y)
    let α := r*s*(W-c*e)/(2*g)
    let β := r*s*(W+c*e)/(2*g)
    α^2=1-a^2 ∧ β^2=1-b^2 ∧ 1-a*b=r^2 ∧ 1+a*b=s^2 ∧
    (a+b)/(1+a*b)=c ∧ 2*α*β/(1-(a*b)^2)=d := by
  dsimp only
  let d := x+y
  let W := (1+x)*(1+y)
  have hd' : d ≠ 0 := hd
  have hW : W ≠ 0 := by change (1+x)*(1+y) ≠ 0; rw [← hw]; exact pow_ne_zero 2 hg
  have mulrs : r^2*s^2 = 4*x*y/d^2 := by rw [hr,hs]; dsimp [d]; field_simp [hd]; ring
  have hprod : (y*c+x*e)/d*((y*c-x*e)/d)=(y-x)/d := by
    field_simp [hd']; dsimp [d]; linear_combination y^2*hc-x^2*he
  have sqcoord (E : ℚ) (hE : E^2=1-y^2) :
      (r*s*(W-c*E)/(2*g))^2=1-((y*c+x*E)/d)^2 := by
    obtain ⟨h1,h2⟩ := circle_pair x y c E hc hE
    change (W-c*E)^2=2*W*(1+x*y-c*E) at h1
    change d^2-(y*c+x*E)^2=2*x*y*(1+x*y-c*E) at h2
    rw [div_pow,mul_pow,mul_pow,mul_pow,mulrs,h1,hw,div_pow]
    change 4*x*y/d^2*(2*W*(1+x*y-c*E))/(2^2*W)=1-(y*c+x*E)^2/d^2
    calc _ = (2*x*y*(1+x*y-c*E))/d^2 := by field_simp [hd',hW]; ring
         _ = _ := by rw [← h2]; field_simp [hd']
  have he' : (-e)^2=1-y^2 := by simpa using he
  have sqb := sqcoord (-e) he'
  simp only [mul_neg,sub_neg_eq_add,← sub_eq_add_neg] at sqb
  have hsprod : (W-c*e)*(W+c*e)=2*d*W := by
    dsimp [d,W]; linear_combination -e^2*hc-(1-x^2)*he
  have abαβ : (r*s*(W-c*e)/(2*g))*(r*s*(W+c*e)/(2*g))=2*x*y/d := by
    calc _ = (r^2*s^2)*((W-c*e)*(W+c*e))/(4*g^2) := by ring
         _ = _ := by rw [mulrs,hsprod,hw]; change _/(4*W)=_; field_simp [hd',hW]
  change _ ∧ _ ∧ 1-(y*c+x*e)/d*((y*c-x*e)/d)=_ ∧ 1+(y*c+x*e)/d*((y*c-x*e)/d)=_ ∧ _ ∧ _
  rw [hprod]
  refine ⟨sqcoord e he,sqb,?_,?_,?_,?_⟩
  · rw [hr]; dsimp [d]; field_simp [hd]; ring
  · rw [hs]; dsimp [d]; field_simp [hd]; ring
  · change ((y*c+x*e)/d+(y*c-x*e)/d)/(1+(y-x)/d)=c
    have nz : 1+(y-x)/d=2*y/d := by dsimp [d]; field_simp [hd]; ring
    rw [nz]; field_simp [hd',hy]; ring
  · change 2*(r*s*(W-c*e)/(2*g))*(r*s*(W+c*e)/(2*g))/(1-((y-x)/d)^2)=d
    rw [mul_assoc,abαβ]
    have nz : 1-((y-x)/d)^2=4*x*y/d^2 := by dsimp [d]; field_simp [hd]; ring
    rw [nz]; field_simp [hd',hx,hy]; norm_num

theorem sine_chart (x y c e : ℚ) (hx : 0<x) (hy : 0<y)
    (hc : c^2=1-x^2) (he : e^2=1-y^2) :
    let d := x+y
    let a := (y*c+x*e)/d
    let b := (y*c-x*e)/d
    (IsSquare (2*x/d) ∧ IsSquare (2*y/d) ∧ IsSquare ((1+x)*(1+y))) ↔
      ∃ α β : ℚ, α^2=1-a^2 ∧ β^2=1-b^2 ∧
        IsSquare (1-a*b) ∧ IsSquare (1+a*b) ∧ 1-a*b=2*x/d ∧ 1+a*b=2*y/d ∧
        (a+b)/(1+a*b)=c ∧ 2*α*β/(1-(a*b)^2)=d ∧
        x=α*β/(1+a*b) ∧ y=α*β/(1-a*b) := by
  dsimp only
  let d := x+y
  let a := (y*c+x*e)/d
  let b := (y*c-x*e)/d
  have hd : d ≠ 0 := ne_of_gt (add_pos hx hy)
  constructor
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩,⟨g,hg⟩⟩
    have hr' : r^2=2*x/d := by rw [hr]; ring
    have hs' : s^2=2*y/d := by rw [hs]; ring
    have hg' : g^2=(1+x)*(1+y) := by rw [hg]; ring
    have hgn : g ≠ 0 := by intro h; rw [h] at hg'; nlinarith [mul_pos (by linarith : 0<1+x) (by linarith : 0<1+y)]
    let W := (1+x)*(1+y)
    let α := r*s*(W-c*e)/(2*g)
    let β := r*s*(W+c*e)/(2*g)
    obtain ⟨hα,hβ,hm,hp,hc',hd'⟩ := sine_reconstruct x y c e r s g hd hx.ne' hy.ne' hgn hc he hr' hs' hg'
    change 1-a*b=r^2 at hm; change 1+a*b=s^2 at hp
    change 2*α*β/(1-(a*b)^2)=d at hd'
    have hm' := hm.trans hr'; have hp' := hp.trans hs'
    have ha : 1-a*b ≠ 0 := hm' ▸ div_ne_zero (mul_ne_zero (by norm_num) hx.ne') hd
    have hb : 1+a*b ≠ 0 := hp' ▸ div_ne_zero (mul_ne_zero (by norm_num) hy.ne') hd
    have den : 1-(a*b)^2=(1-a*b)*(1+a*b) := by ring
    have hn := (div_eq_iff (mul_ne_zero ha hb)).mp (den ▸ hd')
    have eqx : x=d*(1-a*b)/2 := by rw [hm']; field_simp [hd]
    have eqy : y=d*(1+a*b)/2 := by rw [hp']; field_simp [hd]
    refine ⟨α,β,hα,hβ,hm ▸ IsSquare.sq r,hp ▸ IsSquare.sq s,hm',hp',hc',hd',?_,?_⟩
    · change x=α*β/(1+a*b); apply (eq_div_iff hb).2; rw [eqx]; linear_combination -hn/2
    · change y=α*β/(1-a*b); apply (eq_div_iff ha).2; rw [eqy]; linear_combination -hn/2
  · rintro ⟨α,β,hα,hβ,sm,sp,hm,hp,_,_,ex,ey⟩
    change 1-a*b=2*x/d at hm; change 1+a*b=2*y/d at hp
    have hn₁ : 1-a*b ≠ 0 := hm ▸ div_ne_zero (mul_ne_zero (by norm_num) hx.ne') hd
    have hn₂ : 1+a*b ≠ 0 := hp ▸ div_ne_zero (mul_ne_zero (by norm_num) hy.ne') hd
    refine ⟨hm ▸ sm,hp ▸ sp,?_⟩
    exact (congrArg₂ (fun X Y : ℚ => IsSquare ((1+X)*(1+Y))) ex ey).mpr
      (sine_lift a b α β hα hβ hn₂ hn₁ sp sm)

theorem h_first_cubic (c k y e h : ℚ) (he : e^2=1-y^2) (hh : h^2=1-c*(k+y)) :
    (c*e*h)^2=(c*y+c)*(c*y-c)*(c*y-(1-c*k)) := by
  rw [mul_pow,mul_pow,he,hh]; ring

theorem s_first_cubic (k y e h : ℚ) (hy : 1+y ≠ 0) (hk : k ≠ 0) (hk' : 2-k ≠ 0)
    (he : e^2=1-y^2) (hh : h^2=1-(k+y)^2) :
    let A := 2*k*(2-k)
    let u := 1/(1+y)
    let U := A*u
    (A*u^2*e*h)^2=(U-A/2)*(U-A/(2-k))*(U+A/k) := by
  dsimp only; rw [mul_pow,mul_pow,he,hh]; field_simp [hy,hk,hk']; ring

theorem irregular_example :
    let a : ℚ := 10504/12905
    let b : ℚ := 8700/8989
    let c : ℚ := 5874/14645
    IsSquare (1-a^2) ∧ IsSquare (1-b^2) ∧ IsSquare (1+a*b) ∧ IsSquare (1-a*b) ∧
      IsSquare (1+a*c) ∧ IsSquare (1-a*c) ∧ IsSquare (1+b*c) ∧ IsSquare (1-b*c) ∧
      ¬ IsSquare (1-c^2) := by
  dsimp only
  refine ⟨⟨7497/12905,by norm_num⟩,⟨2261/8989,by norm_num⟩,⟨119/89,by norm_num⟩,
    ⟨41/89,by norm_num⟩,⟨167/145,by norm_num⟩,⟨119/145,by norm_num⟩,
    ⟨119/101,by norm_num⟩,⟨79/101,by norm_num⟩,?_⟩
  intro h
  have bad := (Rat.isSquare_iff.mp h).1
  norm_num at bad

theorem rebased_edge (h x y : ℚ) (hx : 1-h*x ≠ 0) (hy : 1-h*y ≠ 0) :
    1-(x-h)/(1-h*x)*((y-h)/(1-h*y))=(1-h^2)*(1-x*y)/((1-h*x)*(1-h*y)) := by
  apply (eq_div_iff (mul_ne_zero hx hy)).2
  rw [sub_mul,one_mul,div_mul_div_comm,div_mul_cancel₀ _ (mul_ne_zero hx hy)]; ring

theorem matching_ratio (u v r s q A B C D : ℚ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0) :
    ((q*A/(u*v))*(q*B/(r*s)))/((q*C/(u*r))*(q*D/(v*s)))=(A*B)/(C*D) := by
  by_cases hC : C=0
  · simp [hC]
  by_cases hD : D=0
  · simp [hD]
  field_simp [hu,hv,hr,hs,hq,hC,hD]

theorem edge_rescaling (a b c d l : ℚ) :
    (1-l*(1-a*b))*(1-l*(1-c*d))-(1-l*(1-a*c))*(1-l*(1-b*d))=
      l*(1-l)*(a-d)*(b-c) := by ring

end RegularGeometry
