import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Dyadic obstructions on integral triples and on pairs of a reflection. -/
namespace DyadicDisproof
noncomputable section

abbrev Q := ℚ_[2]
abbrev R := ℤ_[2]
abbrev red : R →+* ZMod 4 := PadicInt.toZModPow 2
abbrev red8 : R →+* ZMod 8 := PadicInt.toZModPow 3

/-- Squares in the local field that belong to its valuation ring have integral roots. -/
theorem integral_root {a : R} (h : IsSquare (a : Q)) : IsSquare a := by
  obtain ⟨s,hs⟩ := h
  have hn := congrArg norm hs
  rw [norm_mul] at hn
  have hs' : ‖s‖ ≤ 1 := by nlinarith [a.2, norm_nonneg s]
  exact ⟨⟨s,hs'⟩, Subtype.ext hs⟩

def Bond (x y : Q) := IsSquare (1+x*y)

theorem bond4 {a b : R} (h : Bond a b) : IsSquare (1+red a * red b) := by
  have h' : IsSquare (1+a*b) := integral_root (a := 1+a*b) h
  simpa using h'.map red

theorem triple_even {a b c : R} (h₁ : Bond a b) (h₂ : Bond a c) (h₃ : Bond b c) :
    red (a*b*c)=0 ∨ red (a*b*c)=2 := by
  have finite : ∀ a b c : ZMod 4, IsSquare (1+a*b) → IsSquare (1+a*c) →
    IsSquare (1+b*c) → a*b*c=0 ∨ a*b*c=2 := by decide
  simpa using finite _ _ _ (bond4 h₁) (bond4 h₂) (bond4 h₃)

/-- A Piezas board already needs a nonintegral entry, before taking the two fifths. -/
theorem no_integral_piezas_board {a b c d : R}
    (h₁ : Bond a b) (h₂ : Bond a c) (h₃ : Bond b c) :
    ((a:Q)*b*c*d-1)^2 ≠ 4*(1+(a:Q)*b)*(1+(c:Q)*d) := by
  intro he
  have e : (a*b*c*d-1)^2 = 4*(1+a*b)*(1+c*d) := Subtype.ext he
  have em := congrArg red e
  simp only [map_pow,map_sub,map_one,map_ofNat,map_mul,map_add] at em
  have ev := triple_even h₁ h₂ h₃
  simp only [map_mul] at ev
  have finite : ∀ h d a b : ZMod 4, (h=0 ∨ h=2) →
    (h*d-1)^2 ≠ 4*a*b := by decide
  exact finite _ _ _ _ ev em

/-- The regular-quintuple equation with a fixed base triple. -/
def Link (h S K x y : Q) : Prop := (h*x*y+S-x-y)^2=4*K*(1+x*y)

def A (h x : Q) := (h*x-1)^2
def B (h S K x : Q) := 2*(h*x-1)*(S-x)-4*K*x
def C (S K x : Q) := (S-x)^2-4*K

theorem roots {h S K x u v : Q} (huv : u ≠ v) (hu : Link h S K x u)
    (hv : Link h S K x v) : B h S K x = -A h x*(u+v) ∧ C S K x = A h x*(u*v) := by
  unfold A B C Link at *
  have ha : (u-v)*(2*(h*x-1)*(S-x)-4*K*x+(h*x-1)^2*(u+v))=0 := by
    linear_combination hu-hv
  have hb := (mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr huv)
  exact ⟨by linear_combination hb, by linear_combination hu-u*hb⟩

theorem link_comm {h S K x y : Q} (e : Link h S K x y) : Link h S K y x := by
  unfold Link at *
  linear_combination e

/-- A triangle of links forces the following identity, even with nonintegral exterior vertices. -/
theorem triangle_identity {h S K x y z : Q} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (exy : Link h S K x y) (exz : Link h S K x z) (eyz : Link h S K y z) :
    (1-h*S)^2=4*K*(1+h^2) := by
  obtain ⟨bx,cx⟩ := roots hyz exy exz
  obtain ⟨by',cy⟩ := roots hxz (link_comm exy) eyz
  obtain ⟨bz,cz⟩ := roots hxy (link_comm exz) (link_comm eyz)
  unfold B A C at *
  let e₁ := x+y+z
  let e₂ := x*y+x*z+y*z
  let e₃ := x*y*z
  have l₁ : (x-y)*(1+2*h*S-4*K-2*h*e₁+h^2*e₂)=0 := by
    dsimp [e₁,e₂]; linear_combination bx-by'
  have L₁ := (mul_eq_zero.mp l₁).resolve_left (sub_ne_zero.mpr hxy)
  have L₂ : -2*S+e₁-h^2*e₃=0 := by
    dsimp [e₁,e₂,e₃] at *; linear_combination bx - x*L₁
  have l₃ : (x-y)*(S^2-4*K+2*h*e₃-e₂)=0 := by
    dsimp [e₁,e₂,e₃] at *; linear_combination x*cx-y*cy-(x^2-y^2)*L₂
  have L₃ := (mul_eq_zero.mp l₃).resolve_left (sub_ne_zero.mpr hxy)
  linear_combination L₁ + 2*h*L₂ + h^2*L₃

def delta (h S K : Q) :=
  8*K^2*h^2-2*K*S^2*h^2-4*K*S*h^3+4*K*h^2+2*K+S^3*h^3-3*S^2*h^2+3*S*h-1

/-- Four links forming a rectangle force the symmetric biquadratic coefficient matrix
to have determinant zero. Its determinant is twice delta. -/
theorem rectangle_identity {h S K x z y w : Q} (hxz : x ≠ z) (hyw : y ≠ w)
    (exy : Link h S K x y) (exw : Link h S K x w)
    (ezy : Link h S K z y) (ezw : Link h S K z w) : delta h S K=0 := by
  let M : Matrix (Fin 3) (Fin 3) Q :=
    !![S^2-4*K, -2*S, 1; -2*S, 2+2*h*S-4*K, -2*h; 1, -2*h, h^2]
  let V (i j : Q) : Matrix (Fin 3) (Fin 3) Q := !![1,i,i^2; 1,j,j^2; 0,0,1]
  have detV (i j : Q) : (V i j).det=j-i := by
    simp [V, Matrix.det_fin_three]
  have detM : M.det=2*delta h S K := by
    simp [M,Matrix.det_fin_three,delta]; ring
  let N := V x z * M * (V y w).transpose
  have entry (i j : Fin 3) (a b : Q) (hi : (V x z) i = ![1,a,a^2])
      (hj : (V y w) j = ![1,b,b^2]) (he : Link h S K a b) : N i j=0 := by
    unfold N
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, hi,hj,M]
    unfold Link at he
    linear_combination he
  have E00 := entry 0 0 x y rfl rfl exy
  have E01 := entry 0 1 x w rfl rfl exw
  have E10 := entry 1 0 z y rfl rfl ezy
  have E11 := entry 1 1 z w rfl rfl ezw
  have hn : N.det=0 := by simp [Matrix.det_fin_three,E00,E01,E10,E11]
  change ((V x z)*M*(V y w).transpose).det=0 at hn
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,detV,detV,detM] at hn
  rcases mul_eq_zero.mp hn with hl | hr
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left
      (sub_ne_zero.mpr hxz.symm))).resolve_left (by norm_num)
  · exact (sub_ne_zero.mpr hyw.symm hr).elim

/-- An integral Diophantine base triple admits no DKMS triangle of regular links. -/
theorem no_integral_base_triangle {a b c : R} {x y z : Q}
    (h₁ : Bond a b) (h₂ : Bond a c) (h₃ : Bond b c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let h : Q := ↑(a*b*c)
    let S : Q := ↑(2*(a*b*c)+a+b+c)
    let K : Q := ↑((1+a*b)*(1+a*c)*(1+b*c))
    ¬ (Link h S K x y ∧ Link h S K x z ∧ Link h S K y z) := by
  dsimp only
  rintro ⟨e₁,e₂,e₃⟩
  let h := a*b*c
  let S := 2*h+a+b+c
  let K := (1+a*b)*(1+a*c)*(1+b*c)
  have he : (1-h*S)^2=4*K*(1+h^2) := Subtype.ext (triangle_identity hxy hxz hyz e₁ e₂ e₃)
  have em := congrArg red he
  simp only [map_pow,map_sub,map_one,map_ofNat,map_mul,map_add] at em
  have finite : ∀ h S K : ZMod 4, (h=0 ∨ h=2) → (1-h*S)^2≠4*K*(1+h^2) := by decide
  exact finite _ _ _ (triple_even h₁ h₂ h₃) em

/-- An integral Diophantine base triple admits no four-cycle of distinct regular links. -/
theorem no_integral_base_rectangle {a b c : R} {x z y w : Q}
    (h₁ : Bond a b) (h₂ : Bond a c) (h₃ : Bond b c) (hxz : x ≠ z) (hyw : y ≠ w) :
    let h : Q := ↑(a*b*c)
    let S : Q := ↑(2*(a*b*c)+a+b+c)
    let K : Q := ↑((1+a*b)*(1+a*c)*(1+b*c))
    ¬ (Link h S K x y ∧ Link h S K x w ∧ Link h S K z y ∧ Link h S K z w) := by
  dsimp only
  rintro ⟨e₁,e₂,e₃,e₄⟩
  let h := a*b*c
  let S := 2*h+a+b+c
  let K := (1+a*b)*(1+a*c)*(1+b*c)
  have he : 8*K^2*h^2-2*K*S^2*h^2-4*K*S*h^3+4*K*h^2+2*K+S^3*h^3-3*S^2*h^2+3*S*h-1=0 :=
    Subtype.ext (rectangle_identity hxz hyw e₁ e₂ e₃ e₄)
  have em := congrArg red he
  simp only [map_pow,map_sub,map_one,map_ofNat,map_mul,map_add,map_zero] at em
  have finite : ∀ h S K : ZMod 4, (h=0 ∨ h=2) →
    8*K^2*h^2-2*K*S^2*h^2-4*K*S*h^3+4*K*h^2+2*K+S^3*h^3-3*S^2*h^2+3*S*h-1 ≠ 0 := by decide
  exact finite _ _ _ (triple_even h₁ h₂ h₃) em

/-- A square of the form a+2tx−x² with integral a,t forces x integral. -/
theorem integral_of_square_difference {a t : R} {x : Q}
    (h : IsSquare ((a:Q)+2*t*x-x^2)) : ‖x‖ ≤ 1 := by
  by_contra hx
  have hn : 1 < ‖x‖ := lt_of_not_ge hx
  have hx0 : x ≠ 0 := by intro h; norm_num [h] at hn
  have hi : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hn
  let w : R := ⟨x⁻¹,hi.le⟩
  obtain ⟨k,hk⟩ := (PadicInt.norm_lt_one_iff_dvd w).mp hi
  have hw : IsSquare (a*w^2+2*t*w-1) := by
    apply integral_root
    have e : (((a*w^2+2*t*w-1 : R) : Q)) = ((a:Q)+2*t*x-x^2)*(x⁻¹)^2 := by
      push_cast
      change (a:Q)*(x⁻¹)^2+2*(t:Q)*x⁻¹-1=_
      field_simp
    rw [e]
    exact h.mul (IsSquare.sq _)
  have hr := hw.map red
  rw [hk] at hr
  simp only [map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,map_natCast] at hr
  have finite : ∀ a t k : ZMod 4, ¬ IsSquare (a*(2*k)^2+2*t*(2*k)-1) := by decide
  exact finite _ _ _ hr

/-- A reflected pair supplies the quadratic numerator as the product of two bonds. -/
theorem reflection_squares {τ x y : Q} (rel : x+y=τ*(1-x*y))
    (hx : Bond τ x) (hxy : Bond x y) : IsSquare (1+2*τ*x-x^2) := by
  have h := hx.mul hxy
  have e : (1+τ*x)*(1+x*y)=1+2*τ*x-x^2 := by linear_combination x*rel
  rwa [← e]

theorem integral_reflection {τ : R} {x y : Q} (rel : x+y=(τ:Q)*(1-x*y))
    (hx : Bond τ x) (hxy : Bond x y) : ‖x‖ ≤ 1 :=
  integral_of_square_difference (a := 1) (t := τ) (reflection_squares rel hx hxy)

abbrev red2 : R →+* ZMod 2 := PadicInt.toZModPow 1

theorem even_of_even_norm {a : R} (ha : ‖a‖ < 1) : red2 a=0 := by
  obtain ⟨k,hk⟩ := (PadicInt.norm_lt_one_iff_dvd a).mp ha
  rw [hk]
  simp only [map_mul,map_natCast]
  rw [show ((2 : ℕ) : ZMod 2)=0 by decide,zero_mul]

/-- A bottom entry is an odd integral unit divided by λ. A high entry is λ times an even integer. -/
def Bottom (l : R) (x : Q) := ∃ a : R, red2 a=1 ∧ x*(l:Q)=(a:Q)
def High (l : R) (x : Q) := ∃ a : R, red2 a=0 ∧ x=(l:Q)*a

theorem high_of_bottom {l X Y : R} {x y : Q} (hX : x*(l:Q)=(X:Q)) (oneX : red2 X=1) (zeroY : red2 Y=0)
    (prod : x*y=1-(X:Q)-Y) : High l y := by
  have hunit : IsUnit X := by
    by_contra hn
    have he := even_of_even_norm (PadicInt.not_isUnit_iff.mp hn)
    rw [oneX] at he
    exact one_ne_zero he
  obtain ⟨v,hv⟩ := hunit
  let a := (1-X-Y)*(↑(v⁻¹):R)
  have ax : a*X=1-X-Y := by dsimp [a]; nth_rw 2 [← hv]; simp [mul_assoc]
  refine ⟨a,by simp [a,oneX,zeroY],?_⟩
  have eax := congrArg ((↑) : R → Q) ax
  push_cast at eax
  have hX0 : (X:Q) ≠ 0 := PadicInt.coe_ne_zero.mpr (by
    intro hz; rw [hz,map_zero] at oneX; exact zero_ne_one oneX)
  apply mul_right_cancel₀ hX0
  linear_combination (l:Q)*prod - (l:Q)*eax - y*hX

/-- In a reflected pair over a nonintegral anchor τ=1/λ, precisely one member is bottom
and its mate is high. The statement records the parity separation needed by regularity. -/
theorem nonintegral_reflection {l : R} {x y : Q} (hl : (l:Q) ≠ 0) (he : ‖l‖<1)
    (rel : x+y=(l:Q)⁻¹*(1-x*y))
    (hx : Bond (l:Q)⁻¹ x) (hy : Bond (l:Q)⁻¹ y) (hxy : Bond x y) :
    (Bottom l x ∧ High l y) ∨ (High l x ∧ Bottom l y) := by
  have swap : y+x=(l:Q)⁻¹*(1-y*x) := by simpa [add_comm,mul_comm] using rel
  have hxy' : Bond y x := by simpa [Bond,mul_comm] using hxy
  have scale (s : Q) (g : IsSquare (1+2*(l:Q)⁻¹*s-s^2)) : ‖s*(l:Q)‖ ≤ 1 := by
    apply integral_of_square_difference (a := l^2) (t := 1)
    have eq : (↑(l^2):Q)+2*(↑(1:R):Q)*(s*l)-(s*l)^2=
      (1+2*(l:Q)⁻¹*s-s^2)*(l:Q)^2 := by push_cast; field_simp
    rw [eq]
    exact g.mul (IsSquare.sq _)
  let X : R := ⟨x*l,scale x (reflection_squares rel hx hxy)⟩
  let Y : R := ⟨y*l,scale y (reflection_squares swap hy hxy')⟩
  have prod : x*y=1-(X:Q)-Y := by
    change x*y=1-x*l-y*l
    field_simp at rel
    linear_combination rel
  have hXY : X*Y = l^2*(1-X-Y) := by
    apply Subtype.ext
    change x*(l:Q)*(y*l)=(l:Q)^2*(1-x*l-y*l)
    linear_combination (l:Q)^2*prod
  have sp (s : Q) (V : R) (hV : (V:Q)=s*l) (edge : Bond (l:Q)⁻¹ s) :
      IsSquare (l^2+V) := by
    apply integral_root
    have eq : (↑(l^2+V):Q)=(1+(l:Q)⁻¹*s)*(l:Q)^2 := by push_cast; rw [hV]; field_simp
    rw [eq]; exact edge.mul (IsSquare.sq _)
  have XX := (sp x X rfl hx).map red
  have YY := (sp y Y rfl hy).map red
  have DD : IsSquare ((2:R)-X-Y) := by
    apply integral_root; change IsSquare ((2:Q)-X-Y)
    rwa [show (2:Q)-X-Y=1+x*y by rw [prod]; ring]
  have DD' := DD.map red
  have PP := congrArg red hXY
  obtain ⟨k,hk⟩ := (PadicInt.norm_lt_one_iff_dvd l).mp he
  simp only [hk,map_add,map_sub,map_pow,map_mul,map_one,map_ofNat,map_natCast] at XX YY DD' PP
  have finite : ∀ k X Y : ZMod 4, IsSquare ((2*k)^2+X) → IsSquare ((2*k)^2+Y) →
      IsSquare (2-X-Y) → X*Y=(2*k)^2*(1-X-Y) →
      (X=1 ∧ Y=0) ∨ (X=0 ∧ Y=1) := by decide
  have mod2 (a : R) (n : ℕ) (eq : red a = n) : red2 a=n := by
    have eq2 := congrArg (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) eq
    have comp : (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).comp red = red2 := by
      exact PadicInt.zmod_cast_comp_toZModPow 1 2 (by decide)
    change ((ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).comp red) a = _ at eq2
    simpa [comp] using eq2
  rcases finite (red k) _ _ XX YY DD' PP with ⟨h1,h0⟩ | ⟨h0,h1⟩
  · have U := mod2 X 1 h1
    exact Or.inl ⟨⟨X,U,rfl⟩,high_of_bottom rfl U (mod2 Y 0 h0) prod⟩
  · have U := mod2 Y 1 h1
    exact Or.inr ⟨high_of_bottom rfl U (mod2 X 0 h0) (by simpa [mul_comm,sub_sub,add_comm] using prod),⟨Y,U,rfl⟩⟩

def Reg (a b c x y : Q) := Link (a*b*c) (2*(a*b*c)+a+b+c) ((1+a*b)*(1+a*c)*(1+b*c)) x y
def Board (a b c d : Q) := (a*b*c*d-1)^2=4*(1+a*b)*(1+c*d)

theorem no_mixed_regular {l : R} (hl : (l:Q) ≠ 0) {a b c d e : Q}
    (ha : Bottom l a) (hb : Bottom l b) (hc : Bottom l c) (hd : High l d) (he : High l e) :
    ¬ Reg a d e b c := by
  obtain ⟨A,hA,hAa⟩ := ha
  obtain ⟨B,hB,hBb⟩ := hb
  obtain ⟨C,hC,hCc⟩ := hc
  obtain ⟨D,hD,rfl⟩ := hd
  obtain ⟨E,hE,rfl⟩ := he
  rw [show a=(A:Q)/l by exact (eq_div_iff hl).mpr hAa,
      show b=(B:Q)/l by exact (eq_div_iff hl).mpr hBb,
      show c=(C:Q)/l by exact (eq_div_iff hl).mpr hCc]
  intro reg
  unfold Reg Link at reg
  have h : (A*B*C*D*E+2*A*l^2*D*E+A+l^2*(D+E)-B-C)^2 =
      4*(1+A*D)*(1+A*E)*(1+l^2*D*E)*(l^2+B*C) := by
    apply Subtype.ext
    push_cast
    field_simp at reg
    simp only [show ((2:R):Q)=2 from rfl, show ((4:R):Q)=4 from rfl]
    linear_combination reg
  have hm := congrArg red2 h
  simp only [map_add,map_mul,map_sub,map_pow,map_one,map_ofNat,hA,hB,hC,hD,hE] at hm
  norm_num at hm
  exact (by decide : ∀ t : ZMod 2, (1:ZMod 2)≠4*(t+1)) _ hm

theorem no_one_bottom_board {l : R} (hl : (l:Q) ≠ 0) {a b c d : Q}
    (ha : Bottom l a) (hb : High l b) (hc : High l c) (hd : High l d) : ¬ Board a b c d := by
  obtain ⟨A,hA,hAa⟩ := ha
  obtain ⟨B,hB,rfl⟩ := hb
  obtain ⟨C,hC,rfl⟩ := hc
  obtain ⟨D,hD,rfl⟩ := hd
  rw [show a=(A:Q)/l by exact (eq_div_iff hl).mpr hAa]
  intro eq
  unfold Board at eq
  have h : (A*B*C*D*l^2-1)^2=4*(1+A*B)*(1+l^2*C*D) := by
    apply Subtype.ext
    push_cast
    ring_nf at eq ⊢
    field_simp [hl] at eq
    simp only [show ((4:R):Q)=4 from rfl]
    linear_combination eq
  have hm := congrArg red2 h
  simp only [map_add,map_mul,map_sub,map_pow,map_one,map_ofNat,hA,hB,hC,hD] at hm
  norm_num at hm
  exact (by decide : (1:ZMod 2) ≠ 4) hm

theorem no_four_bottom_board {l : R} (hl : (l:Q) ≠ 0) (hl2 : red2 l=0) {a b c d : Q}
    (ha : Bottom l a) (hb : Bottom l b) (hc : Bottom l c) (hd : Bottom l d) : ¬ Board a b c d := by
  obtain ⟨A,hA,hAa⟩ := ha
  obtain ⟨B,hB,hBb⟩ := hb
  obtain ⟨C,hC,hCc⟩ := hc
  obtain ⟨D,hD,hDd⟩ := hd
  rw [show a=(A:Q)/l by exact (eq_div_iff hl).mpr hAa,
      show b=(B:Q)/l by exact (eq_div_iff hl).mpr hBb,
      show c=(C:Q)/l by exact (eq_div_iff hl).mpr hCc,
      show d=(D:Q)/l by exact (eq_div_iff hl).mpr hDd]
  intro eq
  unfold Board at eq
  have h : (A*B*C*D-l^4)^2=4*l^4*(l^2+A*B)*(l^2+C*D) := by
    apply Subtype.ext
    push_cast
    field_simp at eq
    simp only [show ((4:R):Q)=4 from rfl]
    linear_combination eq
  have hm := congrArg red2 h
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,hA,hB,hC,hD,hl2] at hm
  norm_num at hm

def Zone (l : R) (b : Bool) (x : Q) : Prop := if b then Bottom l x else High l x
def Pairs (V : Fin 7 → Q) := ∀ i j, i ≠ j → Bond (V i) (V j)
def Mirror (V : Fin 7 → Q) := ∃ σ : Equiv.Perm (Fin 7),
  let τ := V (σ 0)
  let pair (i j : Fin 7) := V (σ i)+V (σ j)=τ*(1-V (σ i)*V (σ j))
  pair 1 2 ∧ pair 3 4 ∧ pair 5 6

def Shape (V : Fin 7 → Q) : Prop := (∀ i, ‖V i‖≤1) ∨ ∃ (l : R) (b : Fin 7 → Bool),
  (l:Q) ≠ 0 ∧ red2 l=0 ∧ (∑ i, (b i).toNat)=4 ∧ ∀ i, Zone l (b i) (V i)

theorem reflected_shape {V : Fin 7 → Q} (p : Pairs V) (m : Mirror V) : Shape V := by
  obtain ⟨σ,m₁,m₂,m₃⟩ := m
  let τ := V (σ 0)
  have edges (i j : Fin 7) (ne : i ≠ j) := p (σ i) (σ j) (σ.injective.ne ne)
  by_cases ht : ‖τ‖ ≤ 1
  · left
    have both (i j : Fin 7) (hi : 0 ≠ i) (hj : 0 ≠ j) (ij : i ≠ j)
        (rel : V (σ i)+V (σ j)=τ*(1-V (σ i)*V (σ j))) :
        ‖V (σ i)‖≤1 ∧ ‖V (σ j)‖≤1 :=
      ⟨integral_reflection (τ := ⟨τ,ht⟩) rel (edges _ _ hi) (edges _ _ ij),
       integral_reflection (τ := ⟨τ,ht⟩) (by simpa [mul_comm,add_comm] using rel)
         (edges _ _ hj) (edges _ _ ij.symm)⟩
    have h1 := both 1 2 (by decide) (by decide) (by decide) m₁
    have h2 := both 3 4 (by decide) (by decide) (by decide) m₂
    have h3 := both 5 6 (by decide) (by decide) (by decide) m₃
    intro j
    obtain ⟨i,rfl⟩ := σ.surjective j
    fin_cases i <;> first | exact ht | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2 | exact h3.1 | exact h3.2
  · right
    have hh : ‖τ⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (lt_of_not_ge ht)
    let l : R := ⟨τ⁻¹,hh.le⟩
    have tn : τ ≠ 0 := by rintro hz; simp [hz] at ht
    have ln : (l:Q) ≠ 0 := inv_ne_zero tn
    have ti : (l:Q)⁻¹=τ := inv_inv _
    have pair (i j : Fin 7) (hi : 0 ≠ i) (hj : 0 ≠ j) (ij : i ≠ j)
        (rel : V (σ i)+V (σ j)=τ*(1-V (σ i)*V (σ j))) :
        ∃ c : Bool, Zone l c (V (σ i)) ∧ Zone l (!c) (V (σ j)) := by
      rcases nonintegral_reflection ln hh (ti.symm ▸ rel) (ti.symm ▸ edges _ _ hi)
        (ti.symm ▸ edges _ _ hj) (edges _ _ ij) with ⟨u,v⟩|⟨u,v⟩
      · exact ⟨true,u,v⟩
      · exact ⟨false,u,v⟩
    obtain ⟨a,ha,ha'⟩ := pair 1 2 (by decide) (by decide) (by decide) m₁
    obtain ⟨b,hb,hb'⟩ := pair 3 4 (by decide) (by decide) (by decide) m₂
    obtain ⟨c,hc,hc'⟩ := pair 5 6 (by decide) (by decide) (by decide) m₃
    let f : Fin 7 → Bool := ![true,a,!a,b,!b,c,!c]
    refine ⟨l,fun i => f (σ.symm i),ln,even_of_even_norm hh,?_,?_⟩
    · rw [show (∑ i, (f (σ.symm i)).toNat) = ∑ i, (f i).toNat from
          Equiv.sum_comp σ.symm (fun i => (f i).toNat)]
      simp only [Fin.sum_univ_succ,f,Matrix.cons_val_zero,Matrix.cons_val_succ]
      cases a <;> cases b <;> cases c <;> decide
    · intro j
      obtain ⟨i,rfl⟩ := σ.surjective j
      change Zone l (f (σ.symm (σ i))) (V (σ i))
      rw [Equiv.symm_apply_apply]
      have ha0 : Bottom l τ := ⟨1,map_one _,by change τ*τ⁻¹=1; exact mul_inv_cancel₀ tn⟩
      fin_cases i <;> first | exact ha0 | exact ha | exact ha' | exact hb | exact hb' | exact hc | exact hc'

/-- Three bottom and two high vertices cannot form a regular quintuple, in any order. -/
theorem regular_count {l : R} (hl : (l:Q) ≠ 0) {a b c d e : Q} {s t u v w : Bool}
    (ha : Zone l s a) (hb : Zone l t b) (hc : Zone l u c)
    (hd : Zone l v d) (he : Zone l w e) (reg : Reg a b c d e) :
    s.toNat+t.toNat+u.toNat+v.toNat+w.toNat ≠ 3 := by
  intro h
  cases s <;> cases t <;> cases u <;> cases v <;> cases w <;> try contradiction
  · exact no_mixed_regular hl hc hd he ha hb (by unfold Reg Link at reg ⊢; linear_combination reg)
  · exact no_mixed_regular hl hb hd he ha hc (by unfold Reg Link at reg ⊢; linear_combination reg)
  · exact no_mixed_regular hl hb hc he ha hd (by unfold Reg Link at reg ⊢; linear_combination reg)
  · exact no_mixed_regular hl hb hc hd ha he (by unfold Reg Link at reg ⊢; linear_combination reg)
  · exact no_mixed_regular hl ha hd he hb hc (by unfold Reg Link at reg ⊢; linear_combination reg)
  · exact no_mixed_regular hl ha hc he hb hd (by unfold Reg Link at reg ⊢; linear_combination reg)
  · exact no_mixed_regular hl ha hc hd hb he (by unfold Reg Link at reg ⊢; linear_combination reg)
  · exact no_mixed_regular hl ha hb he hc hd (by unfold Reg Link at reg ⊢; linear_combination reg)
  · exact no_mixed_regular hl ha hb hd hc he (by unfold Reg Link at reg ⊢; linear_combination reg)
  · exact no_mixed_regular hl ha hb hc hd he (by unfold Reg Link at reg ⊢; linear_combination reg)

theorem board_count {l : R} (hl : (l:Q) ≠ 0) (hl2 : red2 l=0) {a b c d : Q} {s t u v : Bool}
    (ha : Zone l s a) (hb : Zone l t b) (hc : Zone l u c) (hd : Zone l v d)
    (br : Board a b c d) : s.toNat+t.toNat+u.toNat+v.toNat ≠ 1 ∧
    s.toNat+t.toNat+u.toNat+v.toNat ≠ 4 := by
  cases s <;> cases t <;> cases u <;> cases v <;> first | decide | skip
  · exact (no_one_bottom_board hl hd hc hb ha (by unfold Board at br ⊢; linear_combination br)).elim
  · exact (no_one_bottom_board hl hc hd ha hb (by unfold Board at br ⊢; linear_combination br)).elim
  · exact (no_one_bottom_board hl hb ha hd hc (by unfold Board at br ⊢; linear_combination br)).elim
  · exact (no_one_bottom_board hl ha hb hc hd (by unfold Board at br ⊢; linear_combination br)).elim
  · exact (no_four_bottom_board hl hl2 ha hb hc hd br).elim

theorem explicit_count {b : Fin 7 → Bool} (h : (∑ i,(b i).toNat)=4) :
    (b 0).toNat+(b 1).toNat+(b 2).toNat+(b 3).toNat+(b 4).toNat+(b 5).toNat+(b 6).toNat=4 := by
  simpa [Fin.sum_univ_succ,Nat.add_assoc] using h

theorem high_integral {l : R} {x : Q} (h : High l x) : ‖x‖ ≤ 1 := by
  obtain ⟨a,_,rfl⟩ := h
  exact (l*a).2

/-- All placements of a Piezas mark in a reflected seven-tuple over ℚ₂. The witnessing
permutation in Mirror allows any alignment with the four marked board positions. -/
theorem no_reflected_piezas {V : Fin 7 → Q} (p : Pairs V) (m : Mirror V)
    (br : Board (V 0) (V 1) (V 2) (V 3))
    (e₄ : Reg (V 0) (V 1) (V 2) (V 3) (V 4))
    (e₅ : Reg (V 0) (V 1) (V 2) (V 3) (V 5)) : False := by
  rcases reflected_shape p m with integral | ⟨l,b,hl,hl2,cnt,zone⟩
  · exact no_integral_piezas_board (a := ⟨_,integral 0⟩) (b := ⟨_,integral 1⟩)
      (c := ⟨_,integral 2⟩) (d := ⟨_,integral 3⟩)
      (p 0 1 (by decide)) (p 0 2 (by decide)) (p 1 2 (by decide)) br
  · have q₄ := regular_count hl (zone 0) (zone 1) (zone 2) (zone 3) (zone 4) e₄
    have q₅ := regular_count hl (zone 0) (zone 1) (zone 2) (zone 3) (zone 5) e₅
    have qb := board_count hl hl2 (zone 0) (zone 1) (zone 2) (zone 3) br
    have all4 := explicit_count cnt
    have bound (i : Fin 7) : (b i).toNat ≤ 1 := by cases b i <;> decide
    have h4 := bound 4
    have h5 := bound 5
    have h6 := bound 6
    omega

def BaseIntegral (V : Fin 7 → Q) := ‖V 0‖≤1 ∧ ‖V 1‖≤1 ∧ ‖V 2‖≤1

theorem base_of_false {V : Fin 7 → Q} {b : Fin 7 → Bool} {l : R}
    (zone : ∀ i, Zone l (b i) (V i)) (h : b 0=false ∧ b 1=false ∧ b 2=false) : BaseIntegral V := by
  have get (i : Fin 7) (hi : b i=false) : ‖V i‖ ≤ 1 := by
    have z := zone i
    rw [hi] at z
    exact high_integral z
  exact ⟨get 0 h.1,get 1 h.2.1,get 2 h.2.2⟩


/-- All relative placements of the realized DKMS star in a reflected seven-tuple over ℚ₂. -/
theorem no_reflected_triangle {V : Fin 7 → Q} (p : Pairs V) (m : Mirror V) (inj : Function.Injective V)
    (e1 : Reg (V 0) (V 1) (V 2) (V 3) (V 4))
    (e2 : Reg (V 0) (V 1) (V 2) (V 3) (V 5))
    (e3 : Reg (V 0) (V 1) (V 2) (V 4) (V 5)) : False := by
  have hbase : BaseIntegral V := by
    rcases reflected_shape p m with integ | ⟨l,b,hl,_,cnt,zone⟩
    · exact ⟨integ 0,integ 1,integ 2⟩
    · have finite : ∀ a b c d e f g : Bool, a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+g.toNat=4 →
          a.toNat+b.toNat+c.toNat+d.toNat+e.toNat≠3 →
          a.toNat+b.toNat+c.toNat+d.toNat+f.toNat≠3 →
          a.toNat+b.toNat+c.toNat+e.toNat+f.toNat≠3 → a=false ∧ b=false ∧ c=false := by decide
      have H1 := regular_count hl (zone 0) (zone 1) (zone 2) (zone 3) (zone 4) e1
      have H2 := regular_count hl (zone 0) (zone 1) (zone 2) (zone 3) (zone 5) e2
      have H3 := regular_count hl (zone 0) (zone 1) (zone 2) (zone 4) (zone 5) e3
      exact base_of_false zone (finite _ _ _ _ _ _ _ (explicit_count cnt) H1 H2 H3)
  exact no_integral_base_triangle (a := ⟨_,hbase.1⟩) (b := ⟨_,hbase.2.1⟩)
    (c := ⟨_,hbase.2.2⟩) (p 0 1 (by decide)) (p 0 2 (by decide)) (p 1 2 (by decide))
    (inj.ne (by decide : (3:Fin 7)≠4)) (inj.ne (by decide : (3:Fin 7)≠5)) (inj.ne (by decide : (4:Fin 7)≠5))
    ⟨e1,e2,e3⟩

/-- All relative placements of the regular-quintuple four-cycle in a reflected seven-tuple over ℚ₂. -/
theorem no_reflected_rectangle {V : Fin 7 → Q} (p : Pairs V) (m : Mirror V) (inj : Function.Injective V)
    (e1 : Reg (V 0) (V 1) (V 2) (V 3) (V 5))
    (e2 : Reg (V 0) (V 1) (V 2) (V 3) (V 6))
    (e3 : Reg (V 0) (V 1) (V 2) (V 4) (V 5))
    (e4 : Reg (V 0) (V 1) (V 2) (V 4) (V 6)) : False := by
  have hbase : BaseIntegral V := by
    rcases reflected_shape p m with integ | ⟨l,b,hl,_,cnt,zone⟩
    · exact ⟨integ 0,integ 1,integ 2⟩
    · have finite : ∀ a b c d e f g : Bool, a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+g.toNat=4 →
          a.toNat+b.toNat+c.toNat+d.toNat+f.toNat≠3 →
          a.toNat+b.toNat+c.toNat+d.toNat+g.toNat≠3 →
          a.toNat+b.toNat+c.toNat+e.toNat+f.toNat≠3 →
          a.toNat+b.toNat+c.toNat+e.toNat+g.toNat≠3 → a=false ∧ b=false ∧ c=false := by decide
      have H1 := regular_count hl (zone 0) (zone 1) (zone 2) (zone 3) (zone 5) e1
      have H2 := regular_count hl (zone 0) (zone 1) (zone 2) (zone 3) (zone 6) e2
      have H3 := regular_count hl (zone 0) (zone 1) (zone 2) (zone 4) (zone 5) e3
      have H4 := regular_count hl (zone 0) (zone 1) (zone 2) (zone 4) (zone 6) e4
      exact base_of_false zone (finite _ _ _ _ _ _ _ (explicit_count cnt) H1 H2 H3 H4)
  exact no_integral_base_rectangle (a := ⟨_,hbase.1⟩) (b := ⟨_,hbase.2.1⟩)
    (c := ⟨_,hbase.2.2⟩) (p 0 1 (by decide)) (p 0 2 (by decide)) (p 1 2 (by decide))
    (inj.ne (by decide : (3:Fin 7)≠4)) (inj.ne (by decide : (5:Fin 7)≠6))
    ⟨e1,e2,e3,e4⟩

def RationalMirror (V : Fin 7 → ℚ) := ∃ σ : Equiv.Perm (Fin 7),
  let τ := V (σ 0)
  let pair (i j : Fin 7) := V (σ i)+V (σ j)=τ*(1-V (σ i)*V (σ j))
  pair 1 2 ∧ pair 3 4 ∧ pair 5 6

def RationalReg (a b c x y : ℚ) := (a*b*c*x*y+(2*(a*b*c)+a+b+c)-x-y)^2=
  4*((1+a*b)*(1+a*c)*(1+b*c))*(1+x*y)

def RationalSeven (V : Fin 7 → ℚ) := DiophantineTuple.IsRationalDiophantineTuple
  (Finset.univ.image V) ∧ (Finset.univ.image V).card = 7

theorem cast_regular {a b c d e : ℚ} (h : RationalReg a b c d e) :
    Reg (a:Q) (b:Q) (c:Q) (d:Q) (e:Q) := by
  unfold Reg Link
  unfold RationalReg at h
  exact_mod_cast h

theorem cast_reflection {V : Fin 7 → ℚ} (h : RationalMirror V) :
    Mirror (fun i => (V i : Q)) := by
  obtain ⟨σ,h1,h2,h3⟩ := h
  exact ⟨σ,by dsimp only; exact_mod_cast h1,by dsimp only; exact_mod_cast h2,by dsimp only; exact_mod_cast h3⟩

theorem cast_seven {V : Fin 7 → ℚ} (h : RationalSeven V) :
    Pairs (fun i => (V i : Q)) ∧ Function.Injective (fun i => (V i : Q)) := by
  obtain ⟨ht,hc⟩ := h
  have hI := Finset.card_image_iff.mp (show (Finset.univ.image V).card = (Finset.univ : Finset (Fin 7)).card by simpa using hc)
  have inj : Function.Injective V := fun _ _ eq => hI (by simp) (by simp) eq
  refine ⟨?_,fun i j he => inj (by change (V i:Q)=(V j:Q) at he; exact_mod_cast he)⟩
  intro i j hne
  obtain ⟨s,hs⟩ := ht.2 (V i) (by simp) (V j) (by simp) (inj.ne hne)
  exact ⟨(s:Q),by change 1+(V i:Q)*(V j:Q)=(s:Q)*s; exact_mod_cast (by linarith : 1+V i*V j=s*s)⟩

theorem no_rational_reflected_piezas {V : Fin 7 → ℚ} (m : RationalMirror V)
    (board : (V 0*V 1*V 2*V 3-1)^2=4*(1+V 0*V 1)*(1+V 2*V 3))
    (e₄ : RationalReg (V 0) (V 1) (V 2) (V 3) (V 4))
    (e₅ : RationalReg (V 0) (V 1) (V 2) (V 3) (V 5)) : ¬ RationalSeven V := by
  intro h
  apply no_reflected_piezas (cast_seven h).1 (cast_reflection m) _ (cast_regular e₄) (cast_regular e₅)
  unfold Board; exact_mod_cast board

theorem no_rational_reflected_DKMS {V : Fin 7 → ℚ} (m : RationalMirror V)
    (e₁ : RationalReg (V 0) (V 1) (V 2) (V 3) (V 4))
    (e₂ : RationalReg (V 0) (V 1) (V 2) (V 3) (V 5))
    (e₃ : RationalReg (V 0) (V 1) (V 2) (V 4) (V 5)) : ¬ RationalSeven V := by
  intro h
  exact no_reflected_triangle (cast_seven h).1 (cast_reflection m) (cast_seven h).2
    (cast_regular e₁) (cast_regular e₂) (cast_regular e₃)

theorem no_rational_reflected_four_cycle {V : Fin 7 → ℚ} (m : RationalMirror V)
    (e₁ : RationalReg (V 0) (V 1) (V 2) (V 3) (V 5))
    (e₂ : RationalReg (V 0) (V 1) (V 2) (V 3) (V 6))
    (e₃ : RationalReg (V 0) (V 1) (V 2) (V 4) (V 5))
    (e₄ : RationalReg (V 0) (V 1) (V 2) (V 4) (V 6)) : ¬ RationalSeven V := by
  intro h
  exact no_reflected_rectangle (cast_seven h).1 (cast_reflection m) (cast_seven h).2
    (cast_regular e₁) (cast_regular e₂) (cast_regular e₃) (cast_regular e₄)

/-- In any local Diophantine tuple with two dyadic units, each remaining entry lies in 8ℤ₂.
The input consists of only the three pair bonds, so this includes tuples with zero radicands. -/
theorem two_units_force_eight {a b : R} {x : Q} (ua : IsUnit a) (ub : IsUnit b)
    (hab : Bond a b) (hax : Bond a x) (hbx : Bond b x) :
    ∃ y : R, x=8*(y:Q) := by
  have hx : ‖x‖≤1 := by
    by_contra hn
    have h0 : x ≠ 0 := by rintro hz; simp [hz] at hn
    have hi : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (lt_of_not_ge hn)
    let w : R := ⟨x⁻¹,hi.le⟩
    obtain ⟨k,hk⟩ := (PadicInt.norm_lt_one_iff_dvd w).mp hi
    have sq : IsSquare ((w+a)*(w+b)) := by
      apply integral_root
      have e : (((w+a)*(w+b):R):Q)=(1+(a:Q)*x)*(1+(b:Q)*x)*(x⁻¹)^2 := by
        change (x⁻¹+(a:Q))*(x⁻¹+(b:Q))=_
        field_simp
      rw [e]; exact (hax.mul hbx).mul (IsSquare.sq _)
    have e := sq.map red
    rw [hk] at e
    simp only [map_add,map_mul,map_natCast] at e
    have finite : ∀ a b k : ZMod 4, IsUnit a → IsUnit b → IsSquare (1+a*b) →
        ¬ IsSquare ((2*k+a)*(2*k+b)) := by
      simp only [isUnit_iff_dvd_one,dvd_iff_exists_eq_mul_right]; decide
    exact finite _ _ _ (ua.map red) (ub.map red) (bond4 hab) e
  let X : R := ⟨x,hx⟩
  have edge {q r : R} (h : Bond q r) : IsSquare (1+red8 q*red8 r) := by
    simpa using (integral_root (a := 1+q*r) h).map red8
  let Sq (q : ZMod 8) := q=0 ∨ q=1 ∨ q=4
  have sq8 {q : ZMod 8} (h : IsSquare q) : Sq q := by
    obtain ⟨w,rfl⟩ := h
    exact (by decide : ∀ w : ZMod 8, w*w=0 ∨ w*w=1 ∨ w*w=4) w
  have odd8 {q : ZMod 8} (h : IsUnit q) : q*q=1 := by
    obtain ⟨w,hw⟩ := isUnit_iff_dvd_one.mp h
    exact (by decide : ∀ a b : ZMod 8, 1=a*b → a*a=1) _ _ hw
  have finite : ∀ a b x : ZMod 8, a*a=1 → b*b=1 → Sq (1+a*b) → Sq (1+a*x) → Sq (1+b*x) → x=0 := by
    unfold Sq; decide
  have zero := finite _ _ _ (odd8 (ua.map red8)) (odd8 (ub.map red8)) (sq8 (edge hab))
    (sq8 (edge (r := X) hax)) (sq8 (edge (r := X) hbx))
  have mem : X ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 3) := zero
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at mem
  obtain ⟨v,hv⟩ := mem
  exact ⟨v,by change (X:Q)=_; rw [hv]; change (2:Q)^3*(v:Q)=8*v; ring⟩

end
end DyadicDisproof
