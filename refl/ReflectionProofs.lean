import ReflectionStatements
import TwistedFour
import TwistedNormalization
import SignedScale
import Septuple.Reflection

/-! Bridges from the rational search predicates to the central reflection theorem. -/
namespace ReflectionStatements

private theorem square_cancel {x y z : ℚ} (h : x*y=z) (hy : y ≠ 0)
    (hz : IsSquare z) (hys : IsSquare y) : IsSquare x :=
  (eq_div_iff hy).mpr h ▸ hz.div hys

private theorem square_scale {x y k : ℚ} (h : x*k^2=y) (hk : k ≠ 0) :
    IsSquare x ↔ IsSquare y :=
  ⟨fun hx => h ▸ hx.mul (IsSquare.sq k),
   fun hy => square_cancel h (pow_ne_zero _ hk) hy (IsSquare.sq k)⟩

private theorem listRaw (a b c : ℚ) : Raw [a,b,c] ↔
    (IsSquare (1-a^2) ∧ IsSquare (1-b^2) ∧ IsSquare (1-c^2)) ∧
    (IsSquare (1-a*b) ∧ IsSquare (1-a*c)) ∧ IsSquare (1-b*c) := by
  simp [Raw]

theorem fixedTriangle_proof : FixedTriangle := by
  intro a b c x h
  simp [Raw] at h ⊢
  tauto

theorem triangleCubic_proof : TriangleCubic := by
  intro a b c x h
  have ha : a ≠ 0 := by intro he; simp [he] at h
  have hb : b ≠ 0 := by intro he; simp [he] at h
  have hc : c ≠ 0 := by intro he; simp [he] at h
  dsimp only
  have e₁ : (-a*b*c*x+b*c)/(b*c)=1-a*x := by field_simp; ring
  have e₂ : (-a*b*c*x+a*c)/(a*c)=1-b*x := by field_simp; ring
  have e₃ : (-a*b*c*x+a*b)/(a*b)=1-c*x := by field_simp; ring
  rw [e₁,e₂,e₃]
  constructor
  · rintro ⟨ha',hb',hc'⟩
    refine ⟨ha',hb',hc',?_⟩
    obtain ⟨ra,hra⟩ := ha'
    obtain ⟨rb,hrb⟩ := hb'
    obtain ⟨rc,hrc⟩ := hc'
    refine ⟨a*b*c*ra*rb*rc,?_⟩
    rw [TwistedFour.neighbour_cubic,hra,hrb,hrc]
    ring
  · exact fun h' => ⟨h'.1,h'.2.1,h'.2.2.1⟩

theorem angularSeven_proof : AngularSeven := by
  intro s k a b c
  dsimp only
  intro hcircle hchart hord
  obtain ⟨hk,_⟩ := hchart
  let τ := s/k
  let X := coord s k
  have hτ : IsSquare (1+τ^2) := by
    refine ⟨1/k,?_⟩
    dsimp [τ]; field_simp; linear_combination hcircle
  have one (i : ℚ) : IsSquare (1+τ*X i) ↔ IsSquare (1+s*i) :=
    square_scale (TwistedNormalization.angular_tests s k i i hk hcircle).1 hk
  have self (i : ℚ) : IsSquare (1+2*τ*X i-(X i)^2) ↔ IsSquare (1-i^2) :=
    square_scale (TwistedNormalization.angular_tests s k i i hk hcircle).2.1 hk
  have plus (i j : ℚ) : IsSquare (1+X i*X j) ↔ IsSquare (1+s*(i+j)+i*j) :=
    square_scale (TwistedNormalization.angular_tests s k i j hk hcircle).2.2.1 hk
  have minus (i j : ℚ) : IsSquare (1+τ*(X i+X j)-X i*X j) ↔ IsSquare (1-i*j) :=
    square_scale (TwistedNormalization.angular_tests s k i j hk hcircle).2.2.2 hk
  let L := [τ,X a,X b,X c,Septuple.ι τ (X a),Septuple.ι τ (X b),Septuple.ι τ (X c)]
  change Ordinary L at hord
  change Tuple 7 L ↔ _
  simp only [Raw,plusTests,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.pairwise_cons,List.Pairwise.nil,and_true,IsEmpty.forall_iff,implies_true]
  constructor
  · intro ht
    obtain ⟨_,⟨oa,ob,oc⟩,⟨sa,sb,sc⟩,⟨pab,pac,pbc⟩,mab,mac,mbc⟩ :=
      Septuple.reflection_conditions ht.1 hord.1
    exact ⟨⟨⟨(self a).mp sa,(self b).mp sb,(self c).mp sc⟩,
      ⟨(minus a b).mp mab,(minus a c).mp mac⟩,(minus b c).mp mbc⟩,
      ⟨(one a).mp oa,(one b).mp ob,(one c).mp oc⟩,
      ⟨(plus a b).mp pab,(plus a c).mp pac⟩,(plus b c).mp pbc⟩
  · rintro ⟨⟨⟨sa,sb,sc⟩,⟨mab,mac⟩,mbc⟩,⟨oa,ob,oc⟩,⟨pab,pac⟩,pbc⟩
    exact Septuple.reflection_septuple hτ ((one a).mpr oa) ((one b).mpr ob) ((one c).mpr oc)
      ((self a).mpr sa) ((self b).mpr sb) ((self c).mpr sc)
      ((plus a b).mpr pab) ((plus a c).mpr pac) ((plus b c).mpr pbc)
      ((minus a b).mpr mab) ((minus a c).mpr mac) ((minus b c).mpr mbc) hord.1 hord.2

theorem regularFour_proof : RegularFour := by
  intro a b α β hb
  obtain ⟨hα,hβ,hplus,hminus,st,sm⟩ := hb
  let c := w a b
  let d := regD a b α β
  have hc : c*(1+a*b)=a+b := div_mul_cancel₀ _ hplus
  have den : 1-(a*b)^2=(1+a*b)*(1-a*b) := by ring
  have hden : 1-(a*b)^2 ≠ 0 := den ▸ mul_ne_zero hplus hminus
  have sden : IsSquare (1-(a*b)^2) := den ▸ st.mul sm
  have hd : d*(1-(a*b)^2)=2*α*β := div_mul_cancel₀ _ hden
  have sa : IsSquare (1-a^2) := ⟨α,by rw [← hα,pow_two]⟩
  have sb : IsSquare (1-b^2) := ⟨β,by rw [← hβ,pow_two]⟩
  obtain ⟨eac,ebc,ec,-⟩ := TwistedNormalization.rectangle a b c 0 (-c) hc (by ring)
  have ac := square_cancel eac hplus sa st
  have bc := square_cancel ebc hplus sb st
  have sc := square_cancel ec (pow_ne_zero _ hplus) (sa.mul sb) (IsSquare.sq _)
  obtain ⟨ad,amd,bd,bmd⟩ := TwistedFour.regular_bonds a b α β d hα hβ hd
  have sad := square_cancel ad hden (IsSquare.sq _) sden
  have samd := square_cancel amd hden (IsSquare.sq _) sden
  have sbd := square_cancel bd hden (IsSquare.sq _) sden
  have sbmd := square_cancel bmd hden (IsSquare.sq _) sden
  change (Raw [a,b,c,d] ↔ IsSquare (1-d^2) ∧ IsSquare (1-c*d)) ∧ _
  change _ ∧ (IsSquare (1-d^2) → Signed3 a b (-d))
  simp [Raw,Signed3,sub_eq_add_neg] at *
  tauto

theorem circleQuotient_proof : CircleQuotient := by
  intro c k μ hc hk
  let v := k/c
  obtain ⟨h1,h2,h3⟩ := TwistedFour.angle_quotient c k μ v hk (div_mul_cancel₀ _ hc)
  have hcs := pow_ne_zero 2 hc
  refine ⟨square_cancel (show (1+v^2)*c^2=1 by rwa [mul_comm]) hcs (IsSquare.one) (IsSquare.sq c), ?_⟩
  rw [h2,h3]
  constructor
  · intro h
    exact ⟨square_cancel (mul_comm _ _) hcs h.1 (IsSquare.sq _),
      square_cancel (mul_comm _ _) hcs h.2 (IsSquare.sq _)⟩
  · exact fun h => ⟨(IsSquare.sq _).mul h.1,(IsSquare.sq _).mul h.2⟩

theorem signedSeven_proof : SignedSeven := by
  intro a b c P hs hp hz hbc ho
  obtain ⟨raw,ab,ac,bc⟩ := hs
  obtain ⟨hj,hP,chart'⟩ := hz
  obtain ⟨⟨sa,sb,sc⟩,_⟩ := (listRaw a b c).mp raw
  let j := J a b c
  let n := N a b c
  let l := n/j
  have hn : j^2-n^2=(1-a^2)*(1-b^2)*(1-c^2) := by dsimp [j,n,J,N]; ring
  have circ : l^2+(P/j)^2=1 := by
    change j ≠ 0 at hj
    dsimp [l]; field_simp; linear_combination hp-hn
  rw [show signedOut a b c P=entries l (P/j) [-a,-b,-c] from rfl,
    angularSeven_proof l (P/j) (-a) (-b) (-c) circ chart' ho]
  have negRaw : Raw [-a,-b,-c] := by simpa [Raw,sub_eq_add_neg] using raw
  have single (x v : ℚ) (h : j-n*x=v) : 1+l*(-x)=v/j := by
    change j ≠ 0 at hj; dsimp [l]; field_simp; linear_combination h
  have pair (x y v : ℚ) (h : j*(1+x*y)-n*(x+y)=v) :
      1+l*(-x + -y)+(-x)*(-y)=v/j := by
    change j ≠ 0 at hj; dsimp [l]; field_simp; linear_combination h
  have ea := single a ((1-a^2)*(1+b*c)) (by dsimp [j,n,J,N]; ring)
  have eb := single b ((1-b^2)*(1+a*c)) (by dsimp [j,n,J,N]; ring)
  have ec := single c ((1-c^2)*(1+a*b)) (by dsimp [j,n,J,N]; ring)
  have eab := pair a b ((1-a^2)*(1-b^2)) (by dsimp [j,n,J,N]; ring)
  have eac := pair a c ((1-a^2)*(1-c^2)) (by dsimp [j,n,J,N]; ring)
  have ebc := pair b c ((1-b^2)*(1-c^2)) (by dsimp [j,n,J,N]; ring)
  have sa0 : 1-a^2 ≠ 0 := by
    intro h; rw [h] at hp; simp at hp; exact hP hp
  constructor
  · rintro ⟨_,sing,_⟩
    have h := sing (-a) (by simp)
    rw [ea] at h
    exact (SignedScale.square_quotient (sa.mul bc) (mul_ne_zero sa0 hbc) hj).mp h
  · intro sj
    refine ⟨negRaw,?_⟩
    simp only [plusTests,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      List.pairwise_cons,List.Pairwise.nil,and_true,IsEmpty.forall_iff,implies_true]
    rw [ea,eb,ec,eab,eac,ebc]
    exact ⟨⟨(sa.mul bc).div sj,(sb.mul ac).div sj,(sc.mul ab).div sj⟩,
      ⟨(sa.mul sb).div sj,(sa.mul sc).div sj⟩,(sb.mul sc).div sj⟩

theorem regularSeven_proof : RegularSeven := by
  intro a b α β base
  dsimp only
  let c := w a b
  let d := regD a b α β
  intro sD
  obtain ⟨e,he⟩ := sD
  refine ⟨e,by simpa [pow_two] using he.symm,?_⟩
  intro e' he' chart' hnon ordinary
  have dSq : IsSquare (1-d^2) := ⟨e,he⟩
  have ss := (regularFour_proof a b α β base).2 dSq
  obtain ⟨hα,hβ,ht,_,st,_⟩ := base
  have hp : (α*β*e')^2=(1-a^2)*(1-b^2)*(1-(-d)^2) := by
    rw [mul_pow,mul_pow,hα,hβ,he',neg_sq]
  rw [signedSeven_proof a b (-d) (α*β*e') ss hp chart' (by simpa [d,sub_eq_add_neg] using hnon) ordinary]
  have hc : c*(1+a*b)=a+b := div_mul_cancel₀ _ ht
  have hJ : J a b (-d)=(1+a*b)*(1-c*d) := by
    unfold J; linear_combination d*hc
  rw [hJ]
  constructor
  · intro h; exact square_cancel (mul_comm _ _) ht h st
  · exact fun h => st.mul h

theorem threeSines_proof : ThreeSines := by
  intro a b α β base
  dsimp only
  let d := regD a b α β
  let p := (1-a*b)/2
  let q := (1+a*b)/2
  intro hd hS
  change p*d+q*d=d ∧ IsSquare (d^2) ∧ IsSquare (1-d^2) ∧ IsSquare (1-p^2*d^2) ∧
    IsSquare (1-q^2*d^2) ∧ IsSquare (2*(p*d)/d) ∧ IsSquare (2*(q*d)/d)
  obtain ⟨hα,hβ,hp,hm,sp,sm⟩ := base
  have den : 1-(a*b)^2≠0 := by rw [show 1-(a*b)^2=(1+a*b)*(1-a*b) by ring]; exact mul_ne_zero hp hm
  change d ≠ 0 at hd
  have dh : d*(1-(a*b)^2)=2*α*β := div_mul_cancel₀ _ den
  have hx : p*d=α*β/(1+a*b) := by apply (eq_div_iff hp).2; dsimp [p]; linear_combination dh/2
  have hy : q*d=α*β/(1-a*b) := by apply (eq_div_iff hm).2; dsimp [q]; linear_combination dh/2
  have hs := TwistedFour.two_sines a b α β hα hβ
  have sx : IsSquare (1-p^2*d^2) := by
    refine ⟨(a+b)/(1+a*b),?_⟩; rw [← mul_pow,hx]; field_simp; linear_combination -hs.1
  have sy : IsSquare (1-q^2*d^2) := by
    refine ⟨(a-b)/(1-a*b),?_⟩; rw [← mul_pow,hy]; field_simp; linear_combination -hs.2
  refine ⟨by dsimp [p,q]; ring,IsSquare.sq d,hS,sx,sy,?_,?_⟩
  · rwa [show 2*(p*d)/d=1-a*b by dsimp [p]; field_simp [hd]]
  · rwa [show 2*(q*d)/d=1+a*b by dsimp [q]; field_simp [hd]]

theorem nineScaleTests_proof : NineScaleTests := by
  intro l u v w'
  dsimp only
  intro hchart ho
  have circ (x : ℚ) : C x ^ 2 + K x ^ 2 = 1 := TwistedNormalization.circle x
  have self (x : ℚ) : IsSquare (1-C x^2) :=
    ⟨K x,by linear_combination -(circ x)⟩
  have minus (x y : ℚ) : 1-C x*C y=M x y/(D x*D y) := TwistedNormalization.minus_edge x y
  have one (x y : ℚ) : 1+C x*C y=D (x*y)/(D x*D y) := TwistedNormalization.scale_single x y
  have plus (x y z : ℚ) : 1+C x*(C y+C z)+C y*C z=D (x*y*z)/(D x*D y*D z) :=
    TwistedNormalization.scale_pair x y z
  simp only [List.map_cons,List.map_nil]
  rw [angularSeven_proof (C l) (K l) (C u) (C v) (C w') (circ l) hchart ho]
  simp [Raw,plusTests,self,minus,one,plus]

theorem fixedAnchor_proof : FixedAnchor := by
  intro a b c x k raw hk hab hac chart' ho
  have circ : (-a)^2+k^2=1 := by rw [hk]; ring
  rw [angularSeven_proof (-a) k b c x circ chart' ho]
  have rb := div_mul_cancel₀ (a-b) hab
  have rc := div_mul_cancel₀ (a-c) hac
  have eb : 1+ -a*(b+x)+b*x=(1-a*b)*(1-r a b*x) := by
    convert TwistedFour.fixed_match a b x (r a b) rb using 1; ring
  have ec : 1+ -a*(c+x)+c*x=(1-a*c)*(1-r a c*x) := by
    convert TwistedFour.fixed_match a c x (r a c) rc using 1; ring
  simp [Raw] at raw
  have sb := raw.2.1.1
  have sc := raw.2.1.2.1
  have iffB : IsSquare ((1-a*b)*(1-r a b*x)) ↔ IsSquare (1-r a b*x) :=
    ⟨fun h => square_cancel (mul_comm _ _) hab h sb,fun h => sb.mul h⟩
  have iffC : IsSquare ((1-a*c)*(1-r a c*x)) ↔ IsSquare (1-r a c*x) :=
    ⟨fun h => square_cancel (mul_comm _ _) hac h sc,fun h => sc.mul h⟩
  simp only [Raw,plusTests,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,List.Pairwise.nil,and_true,IsEmpty.forall_iff,implies_true]
  rw [eb,ec,iffB,iffC]
  simp only [neg_mul,← sub_eq_add_neg]
  tauto

theorem movingAnchor_proof : MovingAnchor := by
  intro a b c x k raw hk hab hac hbc chart' ho
  have circ : (-x)^2+k^2=1 := by rw [hk]; ring
  rw [angularSeven_proof (-x) k a b c circ chart' ho]
  have pair (i j : ℚ) (hij : 1+i*j ≠ 0) : 1+ -x*(i+j)+i*j=(1+i*j)*(1-w i j*x) := by
    convert TwistedFour.moving_match i j x (w i j) (div_mul_cancel₀ _ hij) using 1; ring
  simp only [Raw,plusTests,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,List.Pairwise.nil,and_true,IsEmpty.forall_iff,implies_true] at raw ⊢
  rw [pair a b hab,pair a c hac,pair b c hbc]
  simp only [neg_mul,← sub_eq_add_neg,mul_comm x]
  tauto

theorem twistedNine_proof : TwistedNine := by
  intro z u v w' hz
  dsimp only
  intro hchart ho
  have circ (x : ℚ) : C x^2+K x^2=1 := TwistedNormalization.circle x
  have self (x : ℚ) : IsSquare (1-C x^2) := ⟨K x,by linear_combination -(circ x)⟩
  have minus (x y : ℚ) : 1-C x*C y=M x y/(D x*D y) := TwistedNormalization.minus_edge x y
  have plus (x y : ℚ) : 1+C z*(C x+C y)+C x*C y=D (z*x*y)/(D z*D x*D y) :=
    TwistedNormalization.scale_pair z x y
  have neg : C (1/z) = -C z := by
    unfold C; field_simp [hz,show 1+z^2 ≠ 0 by positivity,show z^2+1 ≠ 0 by positivity]; ring
  have one (x : ℚ) : 1+C z*C x=M (1/z) x/(D (1/z)*D x) := by
    rw [← minus,neg]; ring
  rw [angularSeven_proof (C z) (K z) (C u) (C v) (C w') (circ z) hchart ho]
  simp [Raw,plusTests,self,one,minus,plus]
  tauto

theorem rebaseClique_proof : RebaseClique := by
  intro L h hh hraw hden
  let R := fun x : ℚ => (x-h)/(1-h*x)
  obtain ⟨hself,hpair⟩ := hraw
  let symm : Std.Symm (fun x y : ℚ => IsSquare (1-x*y)) := ⟨fun x y e => by rwa [mul_comm]⟩
  have edge (x y : ℚ) (hx : x ∈ L) (hy : y ∈ L) : IsSquare (1-x*y) := by
    by_cases e : x=y
    · subst y; simpa [pow_two] using hself x hx
    · exact hpair.forall hx hy e
  have out (x y : ℚ) (hx : x ∈ L) (hy : y ∈ L) : IsSquare (1-R x*R y) := by
    have eqn : 1-R x*R y=(1-h^2)*(1-x*y)/((1-h*x)*(1-h*y)) := by
      dsimp [R]
      have hnz := mul_ne_zero (hden x hx) (hden y hy)
      apply (eq_div_iff hnz).2
      rw [sub_mul,one_mul,div_mul_div_comm,div_mul_cancel₀ _ hnz]; ring
    rw [eqn]; exact ((hself h hh).mul (edge x y hx hy)).div ((edge h x hh hx).mul (edge h y hh hy))
  constructor
  · intro e he; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    simpa [R,pow_two] using out x x hx hx
  · rw [List.pairwise_map]
    exact hpair.imp_of_mem fun hx hy _ => out _ _ hx hy

theorem signedShape_proof : SignedShape := by
  intro a b c P hp hchart hab hac hbc
  obtain ⟨hj,hP,_⟩ := hchart
  let j := J a b c
  let n := N a b c
  let l := n/j
  let k := P/j
  have anchor : l/k=n/P := by dsimp [l,k]; change j ≠ 0 at hj; field_simp
  have rep (x y z : ℚ) (he : n-j*x=(1-x^2)*(y+z)) :
      coord l k (-x)=(1-x^2)*(y+z)/P := by
    change j ≠ 0 at hj; unfold coord l k; field_simp; linear_combination he
  have adj (x y z : ℚ) (he : n-j*x=(1-x^2)*(y+z))
      (hf : P^2+n*(n-j*x)=j*(1-x^2)*(1+y*z)) (hne : 1+y*z≠0)
      (hg : P^2=(1-x^2)*(1-y^2)*(1-z^2)) :
      mate (l/k) (coord l k (-x))=x*(1-y^2)*(1-z^2)/(P*(1+y*z)) := by
    change j ≠ 0 at hj
    have hs : 1-x^2≠0 := by intro e; rw [e] at hg; simp at hg; exact hP hg
    have qa : 1+n/P*((n-j*x)/P)=j*(1-x^2)*(1+y*z)/P^2 := by
      field_simp [hP]; linear_combination hf
    have qb : n/P-(n-j*x)/P=j*x/P := by ring
    rw [anchor,rep x y z he,← he,mate,qa,qb]
    have hq : j*(1-x^2)*(1+y*z)/P^2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero hj hs) hne) (pow_ne_zero _ hP)
    apply (div_eq_div_iff hq (mul_ne_zero hP hne)).2
    field_simp [hP]
    linear_combination x*hg
  have eb : P^2=(1-b^2)*(1-a^2)*(1-c^2) := by rw [hp]; ring
  have ec : P^2=(1-c^2)*(1-a^2)*(1-b^2) := by rw [hp]; ring
  have rA := rep a b c (by dsimp [J,N,j,n]; ring)
  have rB := rep b a c (by dsimp [J,N,j,n]; ring)
  have rC := rep c a b (by dsimp [J,N,j,n]; ring)
  have mA := adj a b c (by dsimp [J,N,j,n]; ring) (by rw [hp]; dsimp [J,N,j,n]; ring) hbc hp
  have mB := adj b a c (by dsimp [J,N,j,n]; ring) (by rw [hp]; dsimp [J,N,j,n]; ring) hac eb
  have mC := adj c a b (by dsimp [J,N,j,n]; ring) (by rw [hp]; dsimp [J,N,j,n]; ring) hab ec
  change [l/k,coord l k (-a),coord l k (-b),coord l k (-c),mate (l/k) (coord l k (-a)),
    mate (l/k) (coord l k (-b)),mate (l/k) (coord l k (-c))]=_
  rw [mA,mB,mC,rA,rB,rC,anchor]

theorem rotatedWitness_proof : RotatedWitness := by
  have hd : rotatedExample.Nodup := by norm_num [rotatedExample,List.nodup_cons]
  have hn : ∀ x ∈ rotatedExample, x ≠ 0 := by norm_num [rotatedExample]
  have he : rotatedExample.Pairwise (fun x y => IsSquare (x*y+1)) := by
    simp only [rotatedExample,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq,List.Pairwise.nil,and_true,IsEmpty.forall_iff,implies_true]
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
    · exact ⟨65473/45695,by norm_num⟩
    · exact ⟨327365/309127,by norm_num⟩
    · exact ⟨327365/301439,by norm_num⟩
    · exact ⟨1255436798751775/25599557661119,by norm_num⟩
    · exact ⟨851149/322715,by norm_num⟩
    · exact ⟨2422501/773965,by norm_num⟩
    · exact ⟨1735888770687167/5056045691905,by norm_num⟩
    · exact ⟨39283800/27675359,by norm_num⟩
    · exact ⟨569825627449405/4886312152319,by norm_num⟩
    · exact ⟨4726886638725835/33353525710081,by norm_num⟩
  refine ⟨Septuple.tuple_of_pairwise _ hd hn he,?_,?_⟩
  · norm_num [rotatedExample]
  · norm_num [mate]

end ReflectionStatements
