import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Proofs of the pending refl targets `FixedSeven`, `RotatedMate` and `RotatedFive` (refl/REPORT.md
"Lean statements"). The definitions are copied verbatim from ROOT/refl/ReflectionStatements.lean. -/
namespace ReflectionStatements

def Ordinary (L : List ℚ) : Prop := L.Nodup ∧ ∀ x ∈ L, x ≠ 0
def Tuple (n : ℕ) (L : List ℚ) : Prop :=
  DiophantineTuple.IsRationalDiophantineTuple L.toFinset ∧ L.toFinset.card = n
def mate (h x : ℚ) : ℚ := (h-x)/(1+h*x)

def FixedSeven : Prop := ∀ f a b c : ℚ,
  let L := [a,b,c]
  let Df := 1+f^2
  let xs := (L ++ L.map Neg.neg).map (fun z => (f+z)/(1-f*z))
  let out := [f] ++ xs
  (∀ z ∈ L, 1-f*z ≠ 0 ∧ 1+f*z ≠ 0) → Ordinary out →
  (Tuple 7 out ↔ (∀ z ∈ L, IsSquare (Df*(1-f*z)) ∧
    IsSquare (Df*(1+f*z)) ∧ IsSquare (Df*(1-z^2))) ∧
    L.Pairwise (fun x y => IsSquare (Df*(1+x*y)) ∧ IsSquare (Df*(1-x*y))))

def rotation (v x : ℚ) : ℚ := (x-v)/(1+v*x)
def RotatedFive : Prop := ∀ f : ℚ, 0<f → f<1 → IsSquare (1+f^2) →
  let s := 2*f/(1+f^2)
  let k := (1-f^2)/(1+f^2)
  let h := s/k
  let a := (s-1)*(s^2-4*s-4)/(k*(s-2)^2)
  let b := (s+1)*(s^2+4*s-4)/(k*(s+2)^2)
  let r := 4*s/(4-s^2)
  let v := (s*(1+r^2)-2*r)/k
  let m := h*a*b*v
  let z := 2*((h+a+b+v)*(1+m)+2*(h*a*(b+v)+b*v*(h+a)))/(1-m)^2
  let L := [0,h,a,b,z]
  let out := L.map (rotation v)
  k ≠ 0 → s-2 ≠ 0 → s+2 ≠ 0 → 4-s^2 ≠ 0 → 1-m ≠ 0 →
  (∀ x ∈ L, 1+v*x ≠ 0) → Ordinary out →
  1-rotation v 0*rotation v h ≠ 0 → 1-rotation v a*rotation v b ≠ 0 →
  Tuple 5 out ∧ (rotation v 0+rotation v h)/(1-rotation v 0*rotation v h) =
    (rotation v a+rotation v b)/(1-rotation v a*rotation v b)

def RotatedMate : Prop := ∀ h a v z : ℚ,
  let b := mate h a
  let z' := mate h z
  let L := [0,h,a,b,z,z']
  let out := L.map (rotation v)
  IsSquare (1+h^2) → IsSquare (1+v^2) → Tuple 5 [h,a,b,v,z] →
  1+h*a ≠ 0 → 1+h*z ≠ 0 → (∀ x ∈ L, 1+v*x ≠ 0) → Ordinary out →
  (Tuple 6 out ↔ IsSquare (1+v*z') ∧ IsSquare (1+z*z'))


/- Common helpers -/

theorem tuple_iff {L : List ℚ} (hL : Ordinary L) {n : ℕ} (hn : L.length = n) :
    Tuple n L ↔ L.Pairwise fun x y => IsSquare (x * y + 1) := by
  constructor
  · rintro ⟨ht, -⟩
    exact hL.1.imp_of_mem fun ha hb hne =>
      ht.2 _ (List.mem_toFinset.mpr ha) _ (List.mem_toFinset.mpr hb) hne
  · intro hsq
    have : Std.Symm fun x y : ℚ => IsSquare (x * y + 1) := ⟨fun a b h => by rwa [mul_comm]⟩
    refine ⟨⟨fun x hx => hL.2 x (List.mem_toFinset.mp hx), fun x hx y hy hxy => ?_⟩, ?_⟩
    · exact hsq.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy
    · rw [List.toFinset_card_of_nodup hL.1, hn]

theorem nodup_of_tuple {L : List ℚ} {n : ℕ} (h : Tuple n L) (hn : L.length = n) : L.Nodup := by
  have : (L : Multiset ℚ).toFinset.card = Multiset.card (L : Multiset ℚ) := by
    rw [Multiset.coe_card]; exact h.2.trans hn.symm
  exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp this)

theorem sq_congr {x y : ℚ} (h : x = y) : IsSquare x ↔ IsSquare y := h ▸ Iff.rfl

theorem sq_scale_iff {X c : ℚ} (hc : c ≠ 0) : IsSquare (X * c ^ 2) ↔ IsSquare X := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / c, ?_⟩
    rw [div_mul_div_comm, ← hr]
    field_simp
  · rintro ⟨r, hr⟩
    exact ⟨r * c, by rw [hr]; ring⟩

theorem sq_mul_iff {X S : ℚ} (hS : IsSquare S) (hS0 : S ≠ 0) : IsSquare (X * S) ↔ IsSquare X :=
  ⟨fun h => by simpa [hS0] using h.div hS, fun h => h.mul hS⟩

/- FixedSeven -/

theorem fixed_one {f u : ℚ} (hu : 1 - f * u ≠ 0) :
    IsSquare (f * ((f + u) / (1 - f * u)) + 1) ↔ IsSquare ((1 + f ^ 2) * (1 - f * u)) := by
  have e : f * ((f + u) / (1 - f * u)) + 1 =
      ((1 + f ^ 2) * (1 - f * u)) * (1 / (1 - f * u)) ^ 2 := by
    field_simp; ring
  rw [e, sq_scale_iff (one_div_ne_zero hu)]

theorem fixed_two {f u w : ℚ} (hu : 1 - f * u ≠ 0) (hw : 1 - f * w ≠ 0)
    (su : IsSquare ((1 + f ^ 2) * (1 - f * u))) (sw : IsSquare ((1 + f ^ 2) * (1 - f * w))) :
    IsSquare ((f + u) / (1 - f * u) * ((f + w) / (1 - f * w)) + 1) ↔
      IsSquare ((1 + f ^ 2) * (1 + u * w)) := by
  have hD : (1 + f ^ 2) ≠ 0 := by positivity
  have e : (f + u) / (1 - f * u) * ((f + w) / (1 - f * w)) + 1 =
      ((1 + f ^ 2) * (1 + u * w)) * (((1 + f ^ 2) * (1 - f * u)) * ((1 + f ^ 2) * (1 - f * w))) *
        (1 / ((1 + f ^ 2) * (1 - f * u) * (1 - f * w))) ^ 2 := by
    field_simp; ring
  rw [e, sq_scale_iff (one_div_ne_zero (mul_ne_zero (mul_ne_zero hD hu) hw)),
    sq_mul_iff (su.mul sw) (mul_ne_zero (mul_ne_zero hD hu) (mul_ne_zero hD hw))]

theorem fixedSeven_proof : FixedSeven := by
  intro f a b c
  dsimp only
  intro hden hord
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hden
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩ := hden
  have neg : ∀ {u : ℚ}, 1 + f * u ≠ 0 → 1 - f * -u ≠ 0 := fun h => by rwa [mul_neg, sub_neg_eq_add]
  have ha2' := neg ha2
  have hb2' := neg hb2
  have hc2' := neg hc2
  have cneg : ∀ u : ℚ, IsSquare ((1 + f ^ 2) * (1 - f * -u)) ↔ IsSquare ((1 + f ^ 2) * (1 + f * u)) :=
    fun u => sq_congr (by ring)
  have cpp : ∀ u w : ℚ, IsSquare ((1 + f ^ 2) * (1 + -u * -w)) ↔ IsSquare ((1 + f ^ 2) * (1 + u * w)) :=
    fun u w => sq_congr (by ring)
  have cpn : ∀ u w : ℚ, IsSquare ((1 + f ^ 2) * (1 + u * -w)) ↔ IsSquare ((1 + f ^ 2) * (1 - u * w)) :=
    fun u w => sq_congr (by ring)
  have cnp : ∀ u w : ℚ, IsSquare ((1 + f ^ 2) * (1 + -u * w)) ↔ IsSquare ((1 + f ^ 2) * (1 - u * w)) :=
    fun u w => sq_congr (by ring)
  have cself : ∀ u : ℚ, IsSquare ((1 + f ^ 2) * (1 + u * -u)) ↔ IsSquare ((1 + f ^ 2) * (1 - u ^ 2)) :=
    fun u => sq_congr (by ring)
  rw [tuple_iff hord (by simp)]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.pairwise_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil,
    and_true, IsEmpty.forall_iff, implies_true]
  constructor
  · rintro ⟨⟨fa, fb, fc, fna, fnb, fnc⟩, ⟨pab, pac, pana, panb, panc⟩, ⟨pbc, pbna, pbnb, pbnc⟩,
      ⟨pcna, pcnb, pcnc⟩, -, -⟩
    have Aa := (fixed_one ha1).mp fa
    have Ab := (fixed_one hb1).mp fb
    have Ac := (fixed_one hc1).mp fc
    have Ana := (fixed_one ha2').mp fna
    have Anb := (fixed_one hb2').mp fnb
    have Anc := (fixed_one hc2').mp fnc
    refine ⟨⟨⟨Aa, (cneg a).mp Ana, (cself a).mp ((fixed_two ha1 ha2' Aa Ana).mp pana)⟩,
      ⟨Ab, (cneg b).mp Anb, (cself b).mp ((fixed_two hb1 hb2' Ab Anb).mp pbnb)⟩,
      ⟨Ac, (cneg c).mp Anc, (cself c).mp ((fixed_two hc1 hc2' Ac Anc).mp pcnc)⟩⟩,
      ⟨⟨(fixed_two ha1 hb1 Aa Ab).mp pab, (cpn a b).mp ((fixed_two ha1 hb2' Aa Anb).mp panb)⟩,
        ⟨(fixed_two ha1 hc1 Aa Ac).mp pac, (cpn a c).mp ((fixed_two ha1 hc2' Aa Anc).mp panc)⟩⟩,
      ⟨(fixed_two hb1 hc1 Ab Ac).mp pbc, (cpn b c).mp ((fixed_two hb1 hc2' Ab Anc).mp pbnc)⟩⟩
  · rintro ⟨⟨⟨Aa, Ana, Sa⟩, ⟨Ab, Anb, Sb⟩, ⟨Ac, Anc, Sc⟩⟩,
      ⟨⟨Pab, Mab⟩, ⟨Pac, Mac⟩⟩, ⟨Pbc, Mbc⟩⟩
    have Ana' := (cneg a).mpr Ana
    have Anb' := (cneg b).mpr Anb
    have Anc' := (cneg c).mpr Anc
    refine ⟨⟨(fixed_one ha1).mpr Aa, (fixed_one hb1).mpr Ab, (fixed_one hc1).mpr Ac,
        (fixed_one ha2').mpr Ana', (fixed_one hb2').mpr Anb', (fixed_one hc2').mpr Anc'⟩,
      ⟨(fixed_two ha1 hb1 Aa Ab).mpr Pab, (fixed_two ha1 hc1 Aa Ac).mpr Pac,
        (fixed_two ha1 ha2' Aa Ana').mpr ((cself a).mpr Sa),
        (fixed_two ha1 hb2' Aa Anb').mpr ((cpn a b).mpr Mab),
        (fixed_two ha1 hc2' Aa Anc').mpr ((cpn a c).mpr Mac)⟩,
      ⟨(fixed_two hb1 hc1 Ab Ac).mpr Pbc,
        (fixed_two hb1 ha2' Ab Ana').mpr ((cpn b a).mpr (by rwa [mul_comm b a])),
        (fixed_two hb1 hb2' Ab Anb').mpr ((cself b).mpr Sb),
        (fixed_two hb1 hc2' Ab Anc').mpr ((cpn b c).mpr Mbc)⟩,
      ⟨(fixed_two hc1 ha2' Ac Ana').mpr ((cpn c a).mpr (by rwa [mul_comm c a])),
        (fixed_two hc1 hb2' Ac Anb').mpr ((cpn c b).mpr (by rwa [mul_comm c b])),
        (fixed_two hc1 hc2' Ac Anc').mpr ((cself c).mpr Sc)⟩,
      ⟨(fixed_two ha2' hb2' Ana' Anb').mpr ((cpp a b).mpr Pab),
        (fixed_two ha2' hc2' Ana' Anc').mpr ((cpp a c).mpr Pac)⟩,
      (fixed_two hb2' hc2' Anb' Anc').mpr ((cpp b c).mpr Pbc)⟩

/- RotatedMate -/

theorem rot_mul_add_one {v x y : ℚ} (hx : 1 + v * x ≠ 0) (hy : 1 + v * y ≠ 0) :
    rotation v x * rotation v y + 1 = (1 + v ^ 2) * (1 + x * y) / ((1 + v * x) * (1 + v * y)) := by
  have hx' : 1 + x * v ≠ 0 := by rwa [mul_comm]
  have hy' : 1 + y * v ≠ 0 := by rwa [mul_comm]
  unfold rotation
  field_simp
  ring

theorem rot_sq {v x y : ℚ} (hx : 1 + v * x ≠ 0) (hy : 1 + v * y ≠ 0) (hv : IsSquare (1 + v ^ 2))
    (hxy : IsSquare (1 + x * y)) (svx : IsSquare (1 + v * x)) (svy : IsSquare (1 + v * y)) :
    IsSquare (rotation v x * rotation v y + 1) := by
  rw [rot_mul_add_one hx hy]
  exact (hv.mul hxy).div (svx.mul svy)

theorem rot_sq_iff {v x y : ℚ} (hx : 1 + v * x ≠ 0) (hy : 1 + v * y ≠ 0) (hv : IsSquare (1 + v ^ 2))
    (svx : IsSquare (1 + v * x)) (svy : IsSquare (1 + v * y)) :
    IsSquare (rotation v x * rotation v y + 1) ↔ IsSquare (1 + x * y) := by
  refine ⟨fun h => ?_, fun h => rot_sq hx hy hv h svx svy⟩
  have hv0 : 1 + v ^ 2 ≠ 0 := by positivity
  have hx' : 1 + x * v ≠ 0 := by rwa [mul_comm]
  have hy' : 1 + y * v ≠ 0 := by rwa [mul_comm]
  rw [rot_mul_add_one hx hy] at h
  have e : 1 + x * y = (1 + v ^ 2) * (1 + x * y) / ((1 + v * x) * (1 + v * y)) *
      ((1 + v * x) * (1 + v * y)) / (1 + v ^ 2) := by
    field_simp
  rw [e]
  exact (h.mul (svx.mul svy)).div hv

theorem rot_zero_sq_iff {v y : ℚ} (hy : 1 + v * y ≠ 0) (hv : IsSquare (1 + v ^ 2)) :
    IsSquare (rotation v 0 * rotation v y + 1) ↔ IsSquare (1 + v * y) := by
  have hv0 : 1 + v ^ 2 ≠ 0 := by positivity
  have e : rotation v 0 * rotation v y + 1 = (1 + v ^ 2) / (1 + v * y) := by
    unfold rotation
    field_simp
    ring
  rw [e]
  refine ⟨fun h => ?_, fun h => hv.div h⟩
  have e' : 1 + v * y = (1 + v ^ 2) / ((1 + v ^ 2) / (1 + v * y)) := by field_simp
  rw [e']
  exact hv.div h

theorem rotatedMate_proof : RotatedMate := by
  intro h a v z
  dsimp only
  intro hh hv ht5 hha hhz hL hord
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨-, hvh, hva, hvb, hvz, hvz'⟩ := hL
  have hnd5 := nodup_of_tuple ht5 (by simp)
  have hp5 := (tuple_iff ⟨hnd5, fun x hx => ht5.1.1 x (List.mem_toFinset.mpr hx)⟩ (by simp)).mp ht5
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hp5
  obtain ⟨⟨sha, shb, shv, shz⟩, ⟨sab, sav, saz⟩, ⟨sbv, sbz⟩, svz⟩ := hp5
  have hha' : 1 + a * h ≠ 0 := by rwa [mul_comm]
  have hhz' : 1 + z * h ≠ 0 := by rwa [mul_comm]
  -- squares of the radicands against z' = mate h z
  have ehz : 1 + h * mate h z = (1 + h ^ 2) / (1 + h * z) := by unfold mate; field_simp; ring
  have eaz : 1 + a * mate h z = (1 + h * a) * (1 + mate h a * z) / (1 + h * z) := by
    unfold mate; field_simp; ring
  have ebz : 1 + mate h a * mate h z =
      (1 + h ^ 2) * (1 + a * z) / ((1 + h * a) * (1 + h * z)) := by
    unfold mate; field_simp; ring
  have Sha : IsSquare (1 + h * a) := by rwa [add_comm]
  have Shb : IsSquare (1 + h * mate h a) := by rwa [add_comm]
  have Shz : IsSquare (1 + h * z) := by rwa [add_comm]
  have Sab : IsSquare (1 + a * mate h a) := by rwa [add_comm]
  have Saz : IsSquare (1 + a * z) := by rwa [add_comm]
  have Sbz : IsSquare (1 + mate h a * z) := by rwa [add_comm]
  have Svh : IsSquare (1 + v * h) := by rw [add_comm, mul_comm]; exact shv
  have Sva : IsSquare (1 + v * a) := by rw [add_comm, mul_comm]; exact sav
  have Svb : IsSquare (1 + v * mate h a) := by rw [add_comm, mul_comm]; exact sbv
  have Svz : IsSquare (1 + v * z) := by rwa [add_comm]
  have Shz' : IsSquare (1 + h * mate h z) := by rw [ehz]; exact hh.div Shz
  have Saz' : IsSquare (1 + a * mate h z) := by rw [eaz]; exact (Sha.mul Sbz).div Shz
  have Sbz' : IsSquare (1 + mate h a * mate h z) := by
    rw [ebz]; exact (hh.mul Saz).div (Sha.mul Shz)
  rw [tuple_iff hord (by simp)]
  simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
    implies_true]
  constructor
  · rintro ⟨⟨-, -, -, -, r0z'⟩, -, -, -, rzz'⟩
    have Svz' := (rot_zero_sq_iff hvz' hv).mp r0z'
    exact ⟨Svz', (rot_sq_iff hvz hvz' hv Svz Svz').mp rzz'⟩
  · rintro ⟨Svz', Szz'⟩
    exact ⟨⟨(rot_zero_sq_iff hvh hv).mpr Svh, (rot_zero_sq_iff hva hv).mpr Sva,
        (rot_zero_sq_iff hvb hv).mpr Svb, (rot_zero_sq_iff hvz hv).mpr Svz,
        (rot_zero_sq_iff hvz' hv).mpr Svz'⟩,
      ⟨rot_sq hvh hva hv Sha Svh Sva, rot_sq hvh hvb hv Shb Svh Svb,
        rot_sq hvh hvz hv Shz Svh Svz, rot_sq hvh hvz' hv Shz' Svh Svz'⟩,
      ⟨rot_sq hva hvb hv Sab Sva Svb, rot_sq hva hvz hv Saz Sva Svz,
        rot_sq hva hvz' hv Saz' Sva Svz'⟩,
      ⟨rot_sq hvb hvz hv Sbz Svb Svz, rot_sq hvb hvz' hv Sbz' Svb Svz'⟩,
      rot_sq hvz hvz' hv Szz' Svz Svz'⟩

/- RotatedFive. Everything is a rational function of f, with g² = 1 + f² for the four radicands
1 + ha, 1 + hb, 1 + va, 1 + vb. Closed forms and witnesses: `ROOT/lean/refl_work/rot5_gen.py`. -/

theorem rot_angle {v x y x' y' : ℚ} (hx : 1 + v * x ≠ 0) (hy : 1 + v * y ≠ 0)
    (hx' : 1 + v * x' ≠ 0) (hy' : 1 + v * y' ≠ 0)
    (h1 : 1 - rotation v x * rotation v y ≠ 0) (h2 : 1 - rotation v x' * rotation v y' ≠ 0)
    (hT : (x + y) * (1 - x' * y') = (x' + y') * (1 - x * y)) :
    (rotation v x + rotation v y) / (1 - rotation v x * rotation v y) =
      (rotation v x' + rotation v y') / (1 - rotation v x' * rotation v y') := by
  have hx2 : 1 + x * v ≠ 0 := by rwa [mul_comm]
  have hy2 : 1 + y * v ≠ 0 := by rwa [mul_comm]
  have hx2' : 1 + x' * v ≠ 0 := by rwa [mul_comm]
  have hy2' : 1 + y' * v ≠ 0 := by rwa [mul_comm]
  rw [div_eq_div_iff h1 h2]
  unfold rotation
  linear_combination (norm := skip)
    ((1 + v ^ 2) ^ 2 / ((1 + v * x) * (1 + v * y) * (1 + v * x') * (1 + v * y'))) * hT
  field_simp
  ring

set_option maxHeartbeats 4000000 in
theorem rotatedFive_proof : RotatedFive := by
  intro f hf0 hf1 hsq
  obtain ⟨g, hg⟩ := hsq
  intro s k h a b r v m z L out hk hs2 hs2' h4 hm1 hL hord hd1 hd2
  have ds : s = 2*f/(1+f^2) := rfl
  have dk : k = (1-f^2)/(1+f^2) := rfl
  have dh : h = s/k := rfl
  have da : a = (s-1)*(s^2-4*s-4)/(k*(s-2)^2) := rfl
  have db : b = (s+1)*(s^2+4*s-4)/(k*(s+2)^2) := rfl
  have dr : r = 4*s/(4-s^2) := rfl
  have dv : v = (s*(1+r^2)-2*r)/k := rfl
  have dm : m = h*a*b*v := rfl
  have dz : z = 2*((h+a+b+v)*(1+m)+2*(h*a*(b+v)+b*v*(h+a)))/(1-m)^2 := rfl
  have dL : L = [0,h,a,b,z] := rfl
  have dout : out = L.map (rotation v) := rfl
  clear_value out L z m v r b a h k s
  subst dout dL
  -- opaque factors, so that `field_simp` sees products of nonzero atoms
  obtain ⟨G, hG⟩ : ∃ G : ℚ, G = f ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A : ℚ, A = f - 1 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : ℚ, A = f + 1 := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q : ℚ, Q = f ^ 2 - f + 1 := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q : ℚ, Q = f ^ 2 + f + 1 := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ P : ℚ, P = f^8 - 2*f^7 + 4*f^5 + f^4 + 4*f^3 - 2*f + 1 := ⟨_, rfl⟩
  obtain ⟨Pp, hPp⟩ : ∃ P : ℚ, P = f^8 + 2*f^7 - 4*f^5 + f^4 - 4*f^3 + 2*f + 1 := ⟨_, rfl⟩
  have nG : G ≠ 0 := by rw [hG]; positivity
  have nA1 : A1 ≠ 0 := by rw [hA1]; intro h0; linarith
  have nA2 : A2 ≠ 0 := by rw [hA2]; intro h0; linarith
  have nQ1 : Q1 ≠ 0 := by rw [hQ1]; intro h0; nlinarith [sq_nonneg (2 * f - 1)]
  have nQ2 : Q2 ≠ 0 := by rw [hQ2]; intro h0; nlinarith
  have ds' : s = 2 * f / G := by rw [ds, hG]; ring
  have dk' : k = -(A1 * A2) / G := by rw [dk, hG, hA1, hA2]; ring
  have hg' : g * g = G := by rw [hG, ← hg]; ring
  have hs2e : s - 2 = -2*Q1/G := by
    rw [ds']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have hs2pe : s + 2 = 2*Q2/G := by
    rw [ds']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have h4e : 4 - s ^ 2 = 4*Q1*Q2/G^2 := by
    rw [ds']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have eh : h = -2*f/(A1*A2) := by
    rw [dh, ds', dk']
    field_simp
  have ea : a = -A1*(f^4 + 2*f^3 + f^2 + 2*f + 1)/(A2*Q1^2) := by
    rw [da, hs2e, ds', dk']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have eb : b = A2*(f^4 - 2*f^3 + f^2 - 2*f + 1)/(A1*Q2^2) := by
    rw [db, hs2pe, ds', dk']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have er : r = 2*f*G/(Q1*Q2) := by
    rw [dr, h4e, ds']
    field_simp
  have ev : v = 2*f*(f^4 - f^2 - 1)*(f^4 + f^2 - 1)/(A1*A2*Q1^2*Q2^2) := by
    rw [dv, er, ds', dk']
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have em : m = 4*f^2*(f^4 - f^2 - 1)*(f^4 + f^2 - 1)*(f^4 - 2*f^3 + f^2 - 2*f + 1)*(f^4 + 2*f^3 + f^2 + 2*f + 1)/(A1^2*A2^2*Q1^4*Q2^4) := by
    rw [dm, eh, ea, eb, ev]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have e1m : 1 - m = G^2*Pm*Pp/(A1^2*A2^2*Q1^4*Q2^4) := by
    rw [em]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have nP : Pm * Pp ≠ 0 := by
    intro h0; apply hm1; rw [e1m, mul_assoc, h0, mul_zero, zero_div]
  have nPm : Pm ≠ 0 := left_ne_zero_of_mul nP
  have nPp : Pp ≠ 0 := right_ne_zero_of_mul nP
  have ez : z = -8*f*A1*A2*(f^2 - f - 1)*Q1^3*(f^2 + f - 1)*Q2^3*(f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)*(f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(Pm^2*Pp^2) := by
    rw [dz, e1m, em, eh, ea, eb, ev]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  have S_v2 : IsSquare (1 + v ^ 2) := ⟨G*(f^8 + 2*f^6 - 5*f^4 + 2*f^2 + 1)/(A1*A2*Q1^2*Q2^2), by
    rw [ev]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_vh : IsSquare (1 + v * h) := ⟨G*(f^2 - f - 1)*(f^2 + f - 1)/(A1*A2*Q1*Q2), by
    rw [ev, eh]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_va : IsSquare (1 + v * a) := ⟨g * ((f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)/(A2*Q1^2*Q2)), by
    rw [show g * ((f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)/(A2*Q1^2*Q2)) * (g * ((f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)/(A2*Q1^2*Q2))) = (g * g) * (((f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)/(A2*Q1^2*Q2)) * ((f^6 - f^5 - 2*f^4 - f^3 - 2*f^2 - f + 1)/(A2*Q1^2*Q2))) by ring, hg', ev, ea]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_vb : IsSquare (1 + v * b) := ⟨g * ((f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(A1*Q1*Q2^2)), by
    rw [show g * ((f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(A1*Q1*Q2^2)) * (g * ((f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(A1*Q1*Q2^2))) = (g * g) * (((f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(A1*Q1*Q2^2)) * ((f^6 + f^5 - 2*f^4 + f^3 - 2*f^2 + f + 1)/(A1*Q1*Q2^2))) by ring, hg', ev, eb]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_vz : IsSquare (1 + v * z) := ⟨(f^8 - 4*f^7 + 2*f^6 + 3*f^4 + 2*f^2 - 4*f + 1)*(f^8 + 4*f^7 + 2*f^6 + 3*f^4 + 2*f^2 + 4*f + 1)/(Pm*Pp), by
    rw [ev, ez]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_ha : IsSquare (1 + h * a) := ⟨g * (Q2/(A2*Q1)), by
    rw [show g * (Q2/(A2*Q1)) * (g * (Q2/(A2*Q1))) = (g * g) * ((Q2/(A2*Q1)) * (Q2/(A2*Q1))) by ring, hg', eh, ea]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_hb : IsSquare (1 + h * b) := ⟨g * (Q1/(A1*Q2)), by
    rw [show g * (Q1/(A1*Q2)) * (g * (Q1/(A1*Q2))) = (g * g) * ((Q1/(A1*Q2)) * (Q1/(A1*Q2))) by ring, hg', eh, eb]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_hz : IsSquare (1 + h * z) := ⟨(f^16 + 4*f^14 - 22*f^12 - 16*f^10 + 19*f^8 - 16*f^6 - 22*f^4 + 4*f^2 + 1)/(Pm*Pp), by
    rw [eh, ez]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_ab : IsSquare (1 + a * b) := ⟨2*f*G/(Q1*Q2), by
    rw [ea, eb]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_az : IsSquare (1 + a * z) := ⟨(f^16 + 4*f^15 - 4*f^14 - 8*f^13 - 6*f^12 - 20*f^11 + 28*f^9 + 3*f^8 + 28*f^7 - 20*f^5 - 6*f^4 - 8*f^3 - 4*f^2 + 4*f + 1)/(Pm*Pp), by
    rw [ea, ez]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have S_bz : IsSquare (1 + b * z) := ⟨(f^16 - 4*f^15 - 4*f^14 + 8*f^13 - 6*f^12 + 20*f^11 - 28*f^9 + 3*f^8 - 28*f^7 + 20*f^5 - 6*f^4 + 8*f^3 - 4*f^2 - 4*f + 1)/(Pm*Pp), by
    rw [eb, ez]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring⟩
  have hT : (0 + h) * (1 - a * b) = (a + b) * (1 - 0 * h) := by
    rw [eh, ea, eb]
    field_simp
    subst hG hA1 hA2 hQ1 hQ2 hPm hPp
    ring
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨h0, hvh, hva, hvb, hvz⟩ := hL
  refine ⟨?_, rot_angle h0 hvh hva hvb hd1 hd2 hT⟩
  rw [tuple_iff hord (by simp)]
  simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
    implies_true]
  exact ⟨⟨(rot_zero_sq_iff hvh S_v2).mpr S_vh, (rot_zero_sq_iff hva S_v2).mpr S_va,
      (rot_zero_sq_iff hvb S_v2).mpr S_vb, (rot_zero_sq_iff hvz S_v2).mpr S_vz⟩,
    ⟨rot_sq hvh hva S_v2 S_ha S_vh S_va, rot_sq hvh hvb S_v2 S_hb S_vh S_vb,
      rot_sq hvh hvz S_v2 S_hz S_vh S_vz⟩,
    ⟨rot_sq hva hvb S_v2 S_ab S_va S_vb, rot_sq hva hvz S_v2 S_az S_va S_vz⟩,
    rot_sq hvb hvz S_v2 S_bz S_vb S_vz⟩

end ReflectionStatements
