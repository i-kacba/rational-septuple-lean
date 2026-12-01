import Mathlib

namespace FourPiezasChart


/-- The matching equation determines both products from a single signed parameter. -/
theorem products (p q : ℚ) (hg : p*q-1≠0)
    (hm : (p*q-1)^2=4*(1+p)*(1+q)) :
    let r := (1+2*p+p*q)/(p*q-1)
    r^2=1+p ∧ q*(r-1)^2=2*r-1 := by
  let L := p*q-1
  let r := (1+2*p+p*q)/L
  have hr : L*r=1+2*p+p*q := by dsimp [L,r]; field_simp
  have hL : L^2≠0 := pow_ne_zero _ hg
  change r^2=1+p ∧ q*(r-1)^2=2*r-1
  constructor
  · apply mul_left_cancel₀ hL
    calc L^2*r^2=(L*r)^2 := by ring
         _ = L^2*(1+p) := by rw [hr]; dsimp [L]; linear_combination -p*hm
  · apply mul_left_cancel₀ hL
    calc L^2*(q*(r-1)^2)=q*(L*r-L)^2 := by ring
         _ = (2*(L*r)-L)*L := by rw [hr]; dsimp [L]; linear_combination -hm
         _ = L^2*(2*r-1) := by ring

/-- The sum, product, and discriminant hypotheses are the conclusions of
FourLocalGeometry.vieta and FourLocalGeometry.discriminant on the original marks. -/
theorem difference (a b c d e f L N C : ℚ) (hL : L≠0)
    (hs : L*(e+f)=2*N) (hp : L*(e*f)=C)
    (hd : N^2-L*C=4*((1+a*b)*(1+a*c)*(1+a*d)*(1+b*c)*(1+b*d)*(1+c*d)))
    (hm : L=4*(1+a*b)*(1+c*d)) :
    L*(e-f)^2=4*(1+a*c)*(1+a*d)*(1+b*c)*(1+b*d) := by
  apply mul_left_cancel₀ hL
  calc L*(L*(e-f)^2) = (L*(e+f))^2-4*L*(L*(e*f)) := by ring
       _ = 4*(N^2-L*C) := by rw [hs,hp]; ring
       _ = _ := by rw [hd,hm]; ring

/-- Solve for the cross product v from the signed difference coordinate h. -/
theorem cross_chart (a b c d e f k h : ℚ) (hc : c=k*a) (hg : 1+a*c≠0)
    (he : ((a*b)*(c*d)-1)^2*(e-f)^2=4*(1+a*c)*(1+a*d)*(1+b*c)*(1+b*d))
    (hh : 2*(1+a*c)*h=k*((a*b)*(c*d)-1)*a*(e-f)) :
    let M := (a*b)*(c*d)
    let T := (k+c*d)*(1+(a*b)*k)
    h^2*(1+a*c)=T*(a*c+M) := by
  dsimp only
  apply mul_left_cancel₀ (a := 4*(1+a*c)) (mul_ne_zero (by norm_num) hg)
  calc _ = (2*(1+a*c)*h)^2 := by ring
       _ = (k^2*a^2)*(((a*b)*(c*d)-1)^2*(e-f)^2) := by rw [hh]; ring
       _ = _ := by rw [he,hc]; ring

theorem recover_cross (M T v h : ℚ) (hm : M≠1) (ht : T≠0)
    (he : h^2*(1+v)=T*(v+M)) : h^2-T≠0 ∧ v=(T*M-h^2)/(h^2-T) := by
  have h : h^2-T≠0 := by
    intro hz
    rw [sub_eq_zero.mp hz] at he
    exact hm (mul_left_cancel₀ ht (by linear_combination -he : T*M=T*1))
  exact ⟨h,(eq_div_iff h).2 (by linear_combination he)⟩

/-- Evaluate the certified cubic-to-Weierstrass polynomial map on its open chart. -/
theorem elliptic_map (N D U V : ℚ) (hD : D≠0) (hV : V≠0)
    (hm : 2*V^2*N^3-3*U*V*N*D^2-2*U*(U-V)*D^3=0) :
    let x := 4*N/D
    let y := 8*U/V
    y^2+3*x*y-8*y=x^3 := by
  dsimp only
  field_simp [hD,hV]
  linear_combination -32*hm

end FourPiezasChart
