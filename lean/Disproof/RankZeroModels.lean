import Disproof.DescentIsogeny
import Disproof.DescentClasses

/-! Complete rational abscissae for five curves used by the component exclusions.
The cubic certificates are homogeneous Bézout identities for the doubling polynomials. -/
namespace RankZeroModels

open DescentHeight DescentClasses DescentIsogeny DescentSmall

private theorem unit_square {A : ℤ} {x y : ℚ} (hx : x≠0) (h : Curve A 1 x y)
    (pos : 0 < x) : IsSquare x := by
  obtain ⟨d,hd,t,eq⟩ := supported (A:=A) (B:=1) (y:=y) (by decide) hx (by simpa [Curve] using h)
  rw [show divisors 1=[1,-1] by decide +kernel] at hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl|rfl <;> norm_num at eq
  · exact ⟨t,by linear_combination eq⟩
  · nlinarith only [eq,pos,sq_nonneg t]

private theorem class14 {x y : ℚ} (hx : x≠0) (h : Curve (-11) 32 x y) :
    IsSquare x ∨ IsSquare (32/x) := by
  obtain ⟨d,hd,t,eq⟩ := supported (A:= -11) (B:=32) (y:=y) (by decide) hx (by simpa [Curve] using h)
  have p : 0 < x := by
    have q : 0 < x^2+(-11)*x+32 := by nlinarith only [sq_nonneg (2*x-11)]
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left (h ▸ sq_nonneg y) q) hx.symm
  rw [show divisors 32=[1,-1,2,-2] by decide +kernel] at hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> norm_num at eq
  · left; exact ⟨t,by linear_combination eq⟩
  · nlinarith only [eq,p,sq_nonneg t]
  · right; exact inverse_square (c:=4) hx eq (by norm_num)
  · nlinarith only [eq,p,sq_nonneg t]

private theorem dual14 {x y : ℚ} (hx : x≠0) (h : Curve 22 (-7) x y) :
    IsSquare x ∨ IsSquare (-7/x) := by
  obtain ⟨d,hd,t,eq⟩ := supported (A:=22) (B:= -7) (y:=y) (by decide) hx (by simpa [Curve] using h)
  rw [show divisors (-7)=[1,-1,7,-7] by decide +kernel] at hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · left; exact ⟨t,by push_cast at eq; linear_combination eq⟩
  · exact (obstruction 16 8 (by decide) 22 (-7) (-1) 7 (by decide) (by decide)
      (by decide +kernel) hx (y:=y) (by simpa [Curve] using h) eq).elim
  · exact (obstruction 16 8 (by decide) 22 (-7) 7 (-1) (by decide) (by decide)
      (by decide +kernel) hx (y:=y) (by simpa [Curve] using h) eq).elim
  · right; exact inverse_square (c:=1) hx eq (by norm_num)

private theorem pre14 {x y : ℚ} (hx : x≠0) (h : Curve (-11) 32 x y) :
    Predecessor (-11) 32 x := by
  apply two_classes (by norm_num) (by norm_num) hx h (class14 hx h)
  norm_num; intro v k hv vk; exact dual14 hv vk

private theorem pre20 {x y : ℚ} (hx : x≠0) (h : Curve 1 (-1) x y) :
    Predecessor 1 (-1) x := by
  apply two_classes (by norm_num) (by norm_num) hx h
  · obtain ⟨d,hd,t,eq⟩ := supported (A:=1) (B:= -1) (y:=y) (by decide) hx (by simpa [Curve] using h)
    rw [show divisors (-1)=[1,-1] by decide +kernel] at hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl
    · left; exact ⟨t,by push_cast at eq; linear_combination eq⟩
    · right; exact inverse_square (c:=1) hx eq (by norm_num)
  · norm_num; intro v k hv vk
    obtain ⟨d,hd,t,eq⟩ := supported (A:= -2) (B:=5) (y:=k) (by decide) hv (by simpa [Curve] using vk)
    have p : 0 < v := by
      have q : 0 < v^2+(-2)*v+5 := by nlinarith only [sq_nonneg (v-1)]
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left (vk ▸ sq_nonneg k) q) (Ne.symm hv)
    rw [show divisors 5=[1,-1,5,-5] by decide +kernel] at hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> norm_num at eq
    · left; exact ⟨t,by linear_combination eq⟩
    · nlinarith only [eq,p,sq_nonneg t]
    · right; exact inverse_square (c:=1) hv eq (by norm_num)
    · nlinarith only [eq,p,sq_nonneg t]

private theorem pre48 {x y : ℚ} (hx : x≠0) (h : Curve (1) 1 x y) :
    Predecessor (1) 1 x := by
  have pos : 0 < x := by
    by_contra! hle
    have hn : x < 0 := lt_of_le_of_ne hle hx
    unfold Curve at h
    nlinarith only [h,hn,sq_nonneg y, mul_neg_of_neg_of_pos hn (show 0 < x^2+1*x+1 by nlinarith only [sq_nonneg (2*x+1)])]
  apply split_dual (b:=1) (by decide) (by norm_num) hx (by simpa [Curve] using h) (unit_square (A:=1) hx (by simpa [Curve] using h) pos)
  norm_num; intro v k hv vk
  obtain ⟨d,hd,t,eq⟩ := supported (A:= -2) (B:= -3) (y:=k) (by decide) hv (by simpa [Curve] using vk)
  rw [show divisors (-3)=[1,-1,3,-3] by decide +kernel] at hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact .inl (.inl ⟨t,by push_cast at eq; linear_combination eq⟩)
  · exact .inr (.inr ⟨t/1,by push_cast at eq; linear_combination eq⟩)
  · exact .inr (.inl ⟨t/1,by push_cast at eq; linear_combination eq⟩)
  · exact .inl (.inr (inverse_square (c:=1) hv eq (by norm_num)))

private theorem pre80 {x y : ℚ} (hx : x≠0) (h : Curve (-3) 1 x y) :
    Predecessor (-3) 1 x := by
  have pos : 0 < x := by
    by_contra! hle
    have hn : x < 0 := lt_of_le_of_ne hle hx
    unfold Curve at h
    have p : 0 < x^2+(-3)*x+1 := by nlinarith only [sq_nonneg x,hle]
    exact (not_lt_of_ge (sq_nonneg y)) (h ▸ mul_neg_of_neg_of_pos hn p)
  apply split_dual (b:=1) (by decide) (by norm_num) hx (by simpa [Curve] using h) (unit_square (A:= -3) hx (by simpa [Curve] using h) pos)
  norm_num; intro v k hv vk
  obtain ⟨d,hd,t,eq⟩ := supported (A:= 6) (B:= 5) (y:=k) (by decide) hv (by simpa [Curve] using vk)
  rw [show divisors (5)=[1,-1,5,-5] by decide +kernel] at hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact .inl (.inl ⟨t,by push_cast at eq; linear_combination eq⟩)
  · exact .inr (.inl ⟨t/1,by push_cast at eq; linear_combination eq⟩)
  · exact .inl (.inr (inverse_square (c:=1) hv eq (by norm_num)))
  · exact .inr (.inr ⟨t/1,by push_cast at eq; linear_combination eq⟩)

private theorem pre24 {x y : ℚ} (hx : x≠0) (h : Curve (-34) 1 x y) :
    Predecessor (-34) 1 x := by
  have pos : 0 < x := by
    by_contra! hle
    have hn : x < 0 := lt_of_le_of_ne hle hx
    unfold Curve at h
    have p : 0 < x^2+(-34)*x+1 := by nlinarith only [sq_nonneg x,hle]
    exact (not_lt_of_ge (sq_nonneg y)) (h ▸ mul_neg_of_neg_of_pos hn p)
  apply split_dual (b:=1) (by decide) (by norm_num) hx (by simpa [Curve] using h) (unit_square (A:= -34) hx (by simpa [Curve] using h) pos)
  norm_num; intro v k hv vk
  obtain ⟨d,hd,t,eq⟩ := supported (A:= 68) (B:= 1152) (y:=k) (by decide) hv (by simpa [Curve] using vk)
  rw [show divisors (1152)=[1,-1,2,-2,3,-3,6,-6] by decide +kernel] at hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (.inl ⟨t,by push_cast at eq; linear_combination eq⟩)
  · exact .inr (.inr ⟨t/6,by push_cast at eq; linear_combination eq⟩)
  · exact .inl (.inr (inverse_square (c:=24) hv eq (by norm_num)))
  · exact .inr (.inl ⟨t/4,by push_cast at eq; linear_combination eq⟩)
  · exact (obstruction 9 3 (by decide) 68 1152 (3) (384) (by decide) (by decide)
      (by decide +kernel) hv (y:=k) (by simpa [Curve] using vk) eq).elim
  · exact (obstruction 9 3 (by decide) 68 1152 (-3) (-384) (by decide) (by decide)
      (by decide +kernel) hv (y:=k) (by simpa [Curve] using vk) eq).elim
  · exact (obstruction 9 3 (by decide) 68 1152 (6) (192) (by decide) (by decide)
      (by decide +kernel) hv (y:=k) (by simpa [Curve] using vk) eq).elim
  · exact (obstruction 9 3 (by decide) 68 1152 (-6) (-192) (by decide) (by decide)
      (by decide +kernel) hv (y:=k) (by simpa [Curve] using vk) eq).elim

/-- Complete list of nonzero affine abscissae on the chosen conductor-14 model. -/
theorem curve14 (x y : ℚ) (hx : x≠0) (h : Curve (-11) (32) x y) :
    Good [4,8] x := by
  apply exhaust (-11) (32) [4,8] 133656576 41 (by decide) (by decide) (by decide +kernel) ?_ ?_ ?_ x y hx h
  · intro w wn
    exact doubling (-11) (32) ⟨28672,-2883584,12582912,0⟩ ⟨720896,5242880,-11534336,-100663296⟩ ⟨0,12,-88,28⟩ ⟨-3,-11,160,704⟩ (D:=28672) (by decide)
      (by intro a b; unfold Cubic.eval P Q; ring) (by intro a b; unfold Cubic.eval P Q; ring)
      (by decide) (by decide) wn
  · intro u k hu uk; exact pre14 hu uk
  · intro w hw z hz e
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl|rfl <;> norm_num [dbl] at e <;> rcases e with e|e
    all_goals first
      | exact ⟨4,by decide,by norm_num; exact e.symm⟩
      | exact ⟨8,by decide,by norm_num; have he := (eq_div_iff hz).mp e; linarith only [he]⟩

/-- Complete list of nonzero affine abscissae on the chosen conductor-20 model. -/
theorem curve20 (x y : ℚ) (hx : x≠0) (h : Curve (1) (-1) x y) :
    Good [-1,1] x := by
  apply exhaust (1) (-1) [-1,1] 51 2 (by decide) (by decide) (by decide +kernel) ?_ ?_ ?_ x y hx h
  · intro w wn
    exact doubling (1) (-1) ⟨20,8,-12,0⟩ ⟨-2,-5,-1,-3⟩ ⟨0,-12,-8,20⟩ ⟨3,-1,5,-2⟩ (D:=20) (by decide)
      (by intro a b; unfold Cubic.eval P Q; ring) (by intro a b; unfold Cubic.eval P Q; ring)
      (by decide) (by decide) wn
  · intro u k hu uk; exact pre20 hu uk
  · intro w hw z hz e
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl|rfl <;> norm_num [dbl] at e <;> rcases e with e|e
    all_goals first
      | exact ⟨1,by decide,by norm_num; exact e.symm⟩
      | exact ⟨-1,by decide,by norm_num; have he := (eq_div_iff hz).mp e; linarith only [he]⟩

/-- Complete list of nonzero affine abscissae on the chosen conductor-48 model. -/
theorem curve48 (x y : ℚ) (hx : x≠0) (h : Curve (1) (1) x y) :
    Good [] x := by
  apply exhaust (1) (1) [] 43 2 (by decide) (by decide) (by decide +kernel) ?_ ?_ ?_ x y hx h
  · intro w wn
    exact doubling (1) (1) ⟨12,8,12,0⟩ ⟨-2,5,1,-3⟩ ⟨0,12,8,12⟩ ⟨-3,1,5,-2⟩ (D:=12) (by decide)
      (by intro a b; unfold Cubic.eval P Q; ring) (by intro a b; unfold Cubic.eval P Q; ring)
      (by decide) (by decide) wn
  · intro u k hu uk; exact pre48 hu uk
  · simp

/-- Complete list of nonzero affine abscissae on the chosen conductor-80 model. -/
theorem curve80 (x y : ℚ) (hx : x≠0) (h : Curve (-3) (1) x y) :
    Good [] x := by
  apply exhaust (-3) (1) [] 73 3 (by decide) (by decide) (by decide +kernel) ?_ ?_ ?_ x y hx h
  · intro w wn
    exact doubling (-3) (1) ⟨20,24,-12,0⟩ ⟨-6,-5,3,3⟩ ⟨0,-12,24,20⟩ ⟨3,3,-5,-6⟩ (D:=20) (by decide)
      (by intro a b; unfold Cubic.eval P Q; ring) (by intro a b; unfold Cubic.eval P Q; ring)
      (by decide) (by decide) wn
  · intro u k hu uk; exact pre80 hu uk
  · simp

/-- Complete list of nonzero affine abscissae on the chosen conductor-24 model. -/
theorem curve24 (x y : ℚ) (hx : x≠0) (h : Curve (-34) (1) x y) :
    Good [] x := by
  apply exhaust (-34) (1) [] 5002 5 (by decide) (by decide) (by decide +kernel) ?_ ?_ ?_ x y hx h
  · intro w wn
    exact doubling (-34) (1) ⟨4608,272,-12,0⟩ ⟨-68,-5,34,3⟩ ⟨0,-12,272,4608⟩ ⟨3,34,-5,-68⟩ (D:=4608) (by decide)
      (by intro a b; unfold Cubic.eval P Q; ring) (by intro a b; unfold Cubic.eval P Q; ring)
      (by decide) (by decide) wn
  · intro u k hu uk; exact pre24 hu uk
  · simp

end RankZeroModels
