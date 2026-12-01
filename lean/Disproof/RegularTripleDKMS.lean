import Disproof.RankZeroModels
import Disproof.RegularFourLinks
import Disproof.Dyadic

/-! A regular-quadruple link triangle cannot have its three leaves as a DKMS base. -/
namespace RegularTripleDKMS
open DescentHeight DescentClasses DescentIsogeny DescentSmall

private theorem pre {x y : ℚ} (hx : x≠0) (h : Curve 2 9 x y) : Predecessor 2 9 x := by
  apply split_dual (b:=3) (by decide) (by norm_num) hx (by norm_num; exact h)
  · obtain ⟨d,hd,t,eq⟩ := supported (A:=2) (B:=9) (y:=y) (by decide) hx (by simpa [Curve] using h)
    have pos : 0 < x := by
      have q : 0 < x^2+2*x+9 := by nlinarith only [sq_nonneg (x+1)]
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left (h ▸ sq_nonneg y) q) (Ne.symm hx)
    rw [show divisors 9=[1,-1,3,-3] by decide +kernel] at hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact ⟨t,by push_cast at eq; linear_combination eq⟩
    · norm_num at eq; nlinarith only [eq,pos,sq_nonneg t]
    · exact (obstruction 16 8 (by decide) 2 9 3 3 (by decide) (by decide)
        (by decide +kernel) hx (y:=y) (by simpa [Curve] using h) eq).elim
    · norm_num at eq; nlinarith only [eq,pos,sq_nonneg t]
  · norm_num; intro v k hv vk
    obtain ⟨d,hd,t,eq⟩ := supported (A:= -4) (B:= -32) (y:=k) (by decide) hv (by simpa [Curve] using vk)
    rw [show divisors (-32)=[1,-1,2,-2] by decide +kernel] at hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact .inl (.inl ⟨t,by push_cast at eq; linear_combination eq⟩)
    · exact .inr (.inr ⟨t/2,by push_cast at eq; linear_combination eq⟩)
    · exact .inr (.inl ⟨t/2,by push_cast at eq; linear_combination eq⟩)
    · exact .inl (.inr (inverse_square (c:=4) hv eq (by norm_num)))

theorem curve96 {x y : ℚ} (h : Curve 2 9 x y) : x=0 := by
  by_contra hn
  have E : Good [] x := by
    apply exhaust 2 9 [] 326754 12 (by decide) (by decide) (by decide +kernel) ?_ ?_ (by simp) x y hn h
    · intro w wn
      exact doubling 2 9 ⟨10368,11664,78732,0⟩ ⟨-2916,32805,13122,-177147⟩
        ⟨0,12,16,128⟩ ⟨-3,2,45,-36⟩ (D:=10368) (by decide)
        (by intro a b; unfold Cubic.eval P Q; ring) (by intro a b; unfold Cubic.eval P Q; ring)
        (by decide) (by decide) wn
    · intro v k hv vk; exact pre hv vk
  simp [Good] at E

/-- Two squares at offsets 2 and 3 cannot share a square base. -/
theorem no_offsets (s u v : ℚ) (hu : u^2=s^2+2) (hv : v^2=s^2+3) : False := by
  have E : Curve (-1) (-2) (s^2+2) (s*u*v) := by
    unfold Curve; linear_combination s^2*v^2*hu+s^2*(s^2+2)*hv
  have hn : s^2+2≠0 := by positivity
  have D := image E hn
  norm_num at D
  have eq := (div_eq_zero_iff.mp (curve96 D)).resolve_right hn
  have z : s^2*(s^2+3)=0 := by linear_combination eq
  have sz := sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_right (by positivity))
  rw [sz] at hu; norm_num at hu
  exact absurd (show IsSquare (2:ℚ) from ⟨u,by linear_combination -hu⟩) (by decide +kernel)

private theorem arithmetic {p q a b c : ℚ} (prod : 4*p*q+3=0)
    (sum : a+b+c=2*(p+q)) (four : FourLocalGeometry.quad a b c 0=0)
    (tri : (1-a*b*c*(2*a*b*c+a+b+c))^2 =
      4*((1+a*b)*(1+a*c)*(1+b*c))*(1+(a*b*c)^2)) : False := by
  let S := (a+b+c)/2
  let T := ((a+b-c)/2)*((a+c-b)/2)*((b+c-a)/2)
  have st : 1-4*S*T-8*T^2=0 := by
    unfold FourLocalGeometry.quad at four
    have h : a*b*c= -S-T := by dsimp [S,T]; linear_combination -(a+b+c)*four/8
    have H (x y z : ℚ) (e : ((x+y)-z)^2=4*(1+x*y)) :
        1+x*y=((x+y-z)/2)^2 := by linear_combination -e/4
    have A := H a b c (by linear_combination four)
    have B := H a c b (by linear_combination four)
    have C := H b c a (by linear_combination four)
    have K : (1+a*b)*(1+a*c)*(1+b*c)=T^2 := by rw [A,B,C]; dsimp [T]; ring
    have J : 2*a*b*c+a+b+c=2*(a*b*c)+2*S := by dsimp [S]; ring
    rw [J,K,h] at tri
    linear_combination tri
  apply no_offsets S (4*T+S) (p-q)
  · linear_combination -2*st
  · dsimp [S]; linear_combination -(a+b+c+2*(p+q))*sum/4-prod

theorem no_triangle_dkms_base {p q a b c j k l : ℚ} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ab : FourLocalGeometry.quad p q a b=0) (ac : FourLocalGeometry.quad p q a c=0)
    (bc : FourLocalGeometry.quad p q b c=0) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (links : ∀ e∈[(j,k),(j,l),(k,l)],
      (a*b*c*e.1*e.2+(2*a*b*c+a+b+c)-e.1-e.2)^2=
        4*((1+a*b)*(1+a*c)*(1+b*c))*(1+e.1*e.2)) : False := by
  have prod := RegularFourLinks.triangle_product hab hac hbc ab ac bc
  have S := RegularFourLinks.other_fourths hbc ab ac
  apply arithmetic prod (by linear_combination S+a*prod)
    (RegularFourLinks.triangle_leaves hab hac hbc ab ac bc)
  let f : ℚ →+* ℚ_[2] := Rat.castHom _
  apply f.injective
  simp only [map_pow,map_sub,map_one,map_mul,map_add,map_ofNat]
  apply DyadicDisproof.triangle_identity (x:=f j) (y:=f k) (z:=f l)
    (f.injective.ne hjk) (f.injective.ne hjl) (f.injective.ne hkl)
  all_goals unfold DyadicDisproof.Link
  all_goals first
    | simpa [f] using congrArg f (links (j,k) (by simp))
    | simpa [f] using congrArg f (links (j,l) (by simp))
    | simpa [f] using congrArg f (links (k,l) (by simp))

end RegularTripleDKMS
