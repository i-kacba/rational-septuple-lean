import Mathlib.Tactic

/-! Finite affine geometry of the 120 odd theta characteristics of a symplectic eight-space. -/
namespace TrigonalDescent

set_option maxHeartbeats 0

private def parity (n : Nat) : Nat :=
  let a := n ^^^ (n >>> 8)
  let b := a ^^^ (a >>> 4)
  let c := b ^^^ (b >>> 2)
  (c ^^^ (c >>> 1)) % 2

def oddTheta (q : Nat) := decide (q < 256) && parity ((q % 16) &&& (q >>> 4)) == 1
private def affine (mask q : Nat) := parity (mask &&& (256+q))
private def points := (List.range 256).filter oddTheta
private def anchors : List Nat := [17, 19, 21, 25, 34, 35, 49, 68, 136]
private def dual : List Nat := [254, 466, 68, 136, 449, 17, 496, 64, 128]

/-- The nonzero affine function vanishing on the fixed odd refinements of the
transvection exchanging indices q and q XOR 1 is unique. -/
theorem transvection_hyperplane :
    ((List.range 512).filter (fun m => points.all (fun q =>
      oddTheta (q ^^^ 1) || affine m q == 0))) = [0,272] := by decide +kernel

private def samples (mask : Nat) := (anchors.zipIdx).foldl
  (fun z v => z ||| (affine mask v.1 <<< v.2)) 0
private def interpolate (bits : Nat) := (dual.zipIdx).foldl
  (fun z v => if bits.testBit v.2 then z ^^^ v.1 else z) 0

/-- Every assignment of nine bits on the anchors extends to an affine function. -/
theorem interpolation : ∀ b : Fin 512, samples (interpolate b.val) = b.val := by decide +kernel

private def triples : List (Nat × Nat × Nat) := [
  (17,19,21),(17,19,25),(17,19,68),(17,19,136),(17,21,25),
  (17,21,34),(17,21,35),(17,21,49),(17,21,136),(17,25,34),
  (17,25,35),(17,25,49),(17,25,68),(17,34,68),(17,34,136),
  (17,49,68),(17,49,136),(17,68,136),(19,21,25),(19,21,136),
  (19,25,68),(19,35,68),(19,35,136),(19,68,136),(21,25,34),
  (21,25,35),(21,25,49),(21,34,136),(21,35,68),(21,49,136),
  (25,34,68),(25,35,136),(25,49,68),(34,35,68),(34,35,136),
  (34,68,136),(35,49,68),(35,49,136),(35,68,136),(49,68,136),
  (17,19,69),(17,19,86),(17,19,137),(17,19,154),(17,21,137),
  (17,21,154),(17,21,178),(17,21,184),(17,23,100),(17,23,108),
  (17,23,119),(17,23,127),(17,23,137),(17,23,154),(17,23,238),
  (17,23,239),(17,23,253),(17,25,69),(17,25,86),(17,25,114),
  (17,25,116),(17,27,69),(17,27,86),(17,27,168),(17,27,172),
  (17,27,187),(17,27,191),(17,27,238),(17,27,239),(17,27,253),
  (17,29,221),(17,29,223),(17,29,238),(17,29,239),(17,29,253),
  (17,34,86),(17,34,154),(17,38,100),(17,38,108),(17,38,154),
  (17,38,239),(17,38,253),(17,39,253),(17,42,86),(17,42,168),
  (17,42,172),(17,42,239),(17,42,253),(17,43,253),(17,69,142),
  (17,69,172),(17,78,137),(17,78,154),(17,86,142),(17,108,137),
  (19,38,86),(19,38,100),(19,38,108),(19,38,253),(19,42,154),
  (19,42,168),(19,42,172),(19,42,253),(19,46,86),(19,46,154),
  (19,69,100),(19,69,108),(19,69,168),(19,137,172),(23,69,108),
  (23,108,137)]

private def extend (S : List Nat) (v : Nat × Nat × Nat) : List Nat :=
  let (a,b,c) := v
  let d := a ^^^ b ^^^ c
  if a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ oddTheta d then d :: S else S

theorem affine_closure : (points.all (triples.foldl extend anchors).contains) = true := by decide +kernel

/-- A function vanishing on the anchors and satisfying the four-point
relations vanishes on all odd theta characteristics. -/
theorem determined_by_anchors (f : Nat → ZMod 2)
    (init : ∀ x ∈ anchors, f x = 0)
    (quad : ∀ a b c, oddTheta a → oddTheta b → oddTheta c → oddTheta (a ^^^ b ^^^ c) →
      f (a ^^^ b ^^^ c) = f a + f b + f c) : ∀ x ∈ points, f x = 0 := by
  have keep (L : List (Nat × Nat × Nat)) (S : List Nat)
      (h : ∀ x ∈ S, oddTheta x = true ∧ f x = 0) :
      ∀ x ∈ L.foldl extend S, oddTheta x = true ∧ f x = 0 := by
    induction L generalizing S with
    | nil => exact h
    | cons t ts ih =>
      apply ih
      rcases t with ⟨a,b,c⟩
      dsimp only [extend]
      split
      · rename_i hcond
        obtain ⟨ha,hb,hc,hd⟩ := hcond
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hd, by rw [quad _ _ _ (h _ ha).1 (h _ hb).1 (h _ hc).1 hd,
                            (h _ ha).2, (h _ hb).2, (h _ hc).2]; simp⟩
        · exact h x hx
      · exact h
  have ha : anchors.all oddTheta = true := by decide +kernel
  intro x hx
  have hmem := (List.all_eq_true.mp affine_closure) x hx
  exact (keep triples anchors (fun q hq => ⟨List.all_eq_true.mp ha q hq, init q hq⟩)
    x (by simpa using hmem)).2

/-- The cocycle form of injectivity on H¹ when the quotient has no fixed vectors. -/
theorem lift_coboundary {G V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (i : V →+ W) (inj : Function.Injective i) (actV : G → V → V) (actW : G → W → W)
    (equivariance : ∀ g v, i (actV g v) = actW g (i v))
    (fixed : ∀ w : W, (∀ g, ∃ v, actW g w - w = i v) → ∃ v, w = i v)
    (z : G → V) (w : W) (hw : ∀ g, i (z g) = actW g w - w) :
    ∃ v, ∀ g, z g = actV g v - v := by
  obtain ⟨v,rfl⟩ := fixed w (fun g => ⟨z g,(hw g).symm⟩)
  exact ⟨v, fun g => inj (by rw [map_sub, equivariance, hw])⟩

/-- Bits 0 to 2 select the three orbits of length eight. Bits 3 to 5
select the orbits of length 32. The last two lie over the degree-64 place. -/
private def wildWeight (m : Nat) := ([(8:Nat),8,8,32,32,32].zipIdx).foldl
  (fun s z => s + if m.testBit z.2 then z.1 else 0) 0

theorem wild_subset : ((List.range 64).filter (fun m => wildWeight m == 56)) = [15,23,39] := by
  decide +kernel

/-- An odd-order element fixes a symplectic summand of dimension 2m. The
two entries count odd refinements there, according to the complement's parity. -/
private def counts (m : Nat) := (List.range (2^(2*m))).partition (fun n =>
  parity ((n % (2^m)) &&& (n >>> m)) == 1)

theorem odd_order_counts : (List.range 5).map (fun m =>
    ((counts m).1.length, (counts m).2.length)) = [(0,1),(1,3),(6,10),(28,36),(120,136)] := by
  decide +kernel

theorem difference_pairs_in_four_space :
    let odd := (counts 2).1
    (List.range 16).all (fun t => t == 0 ||
      (odd.filter (fun q => odd.contains (q ^^^ t))).length == 2) = true := by decide +kernel

/-- The parity count for real conjugation. In rank r, the radical has dimension r.
When the refinement vanishes on the radical, its associated nondegenerate
symmetric form there is alternating and r is even. -/
theorem real_involution_count : ∀ r : Fin 5,
    let k := r.val
    let h := counts (4-k)
    (2^(7-k) = 8 ∨ (k % 2 = 0 ∧ (2^k*h.1.length = 8 ∨ 2^k*h.2.length = 8))) → k = 4 := by
  decide +kernel

end TrigonalDescent
