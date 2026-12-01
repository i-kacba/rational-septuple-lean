import Mathlib
import FormalConjectures.Wikipedia.DiophantineTuple

/-! The normalization is the definition of Z_I in González-Jiménez–Xarles,
arXiv:1301.5122 §2. Their point classifications enter only as named hypotheses. -/
namespace ProgressionShapes
open DiophantineTuple

def Z (I : Finset ℕ) : Set (ℤ × ℤ) := {p |
  Squarefree (Int.gcd p.1 p.2) ∧ p.1 ≠ 0 ∧ ∀ i ∈ I, IsSquare (p.1 * (i:ℤ) + p.2)}

def Represents (U V y : ℚ) (p : ℤ × ℤ) : Prop :=
  ∃ d : ℚ, d ≠ 0 ∧ (p.1:ℚ) = d^2 * (V*y) ∧ (p.2:ℚ) = d^2 * (1+U*y)

theorem normalize {I : Finset ℕ} {h q : ℚ} (hq : q ≠ 0)
    (hs : ∀ i ∈ I, IsSquare (q*i+h)) :
    ∃ p ∈ Z I, ∃ d : ℚ, d ≠ 0 ∧ (p.1:ℚ)=d^2*q ∧ (p.2:ℚ)=d^2*h := by
  let N : ℚ := h.den*q.den
  let Q : ℤ := q.num*q.den*(h.den:ℤ)^2
  let A : ℤ := h.num*h.den*(q.den:ℤ)^2
  have hn : N ≠ 0 := by dsimp [N]; positivity
  have hQ : (Q:ℚ)=N^2*q := by
    dsimp [Q,N]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hA : (A:ℚ)=N^2*h := by
    dsimp [A,N]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hQ' : Q ≠ 0 := by
    intro e; rw [e,Int.cast_zero] at hQ; exact (mul_ne_zero (pow_ne_zero _ hn) hq) hQ.symm
  obtain ⟨g,b,c,hg,hbc,hb,hc⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left A hQ')
  obtain ⟨s,m,_,hm,hms,hfree⟩ := Nat.sq_mul_squarefree_of_pos hg
  have hm' : (m:ℚ) ≠ 0 := by positivity
  have E (B v : ℤ) (t : ℚ) (e : B=v*g) (eq : (B:ℚ)=N^2*t) :
      ((v*(s:ℤ):ℤ):ℚ)=(N/m)^2*t := by
    rw [e, ← hms] at eq
    push_cast at eq ⊢
    field_simp [hm']
    linear_combination eq
  have eb := E _ _ _ hb hQ
  have ec := E _ _ _ hc hA
  refine ⟨(b*s,c*s), ⟨?_,?_,?_⟩, N/m, div_ne_zero hn hm', eb,ec⟩
  · simpa [Int.gcd_mul_right,hbc] using hfree
  · intro e; change b*(s:ℤ)=0 at e; rw [e,Int.cast_zero] at eb
    exact (mul_ne_zero (pow_ne_zero _ (div_ne_zero hn hm')) hq) eb.symm
  · intro i hi
    obtain ⟨w, hw⟩ := hs i hi
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(N/m)*w, ?_⟩
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at *
    linear_combination (i:ℚ)*eb + ec + (N/m)^2*hw

/-- An outside entry, or a strong entry among the positions, gives a progression. -/
theorem progression {T : Finset ℚ} (ht : IsRationalDiophantineTuple T)
    {I : Finset ℕ} {U V y : ℚ} (hV : V ≠ 0) (hy : y ∈ T)
    (core : ∀ i ∈ I, U+V*i ∈ T)
    (self : ∀ i ∈ I, y=U+V*i → IsSquare (y*y+1)) :
    ∃ p ∈ Z I, Represents U V y p := by
  apply normalize (mul_ne_zero hV (ht.1 _ hy))
  intro i hi
  rw [show V*y*(i:ℚ)+(1+U*y) = y*(U+V*i)+1 by ring]
  by_cases e : y=U+V*i
  · simpa only [← e] using self i hi e
  · exact ht.2 y hy _ (core i hi) e

theorem same_progression {U V y z : ℚ} {p : ℤ × ℤ} (hV : V ≠ 0)
    (hy : Represents U V y p) (hz : Represents U V z p) : y=z := by
  obtain ⟨a,ha,ay,ay'⟩ := hy
  obtain ⟨b,hb,bz,bz'⟩ := hz
  have e : a^2 * V * (y-z)=0 := by
    linear_combination (1+U*z)*(ay.symm.trans bz) - V*z*(ay'.symm.trans bz')
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero _ ha) hV))

theorem pentad_two {T : Finset ℚ} (ht : IsRationalDiophantineTuple T) (h7 : T.card=7)
    {I : Finset ℕ} (h5 : I.card=5) {U V : ℚ} (hV : V ≠ 0)
    (core : ∀ i ∈ I, U+V*i ∈ T) :
    ∃ y ∈ T \ I.image (fun i : ℕ => U+V*i), ∃ z ∈ T \ I.image (fun i : ℕ => U+V*i),
      y≠z ∧ ∃ p ∈ Z I, ∃ r ∈ Z I, p≠r ∧ Represents U V y p ∧ Represents U V z r := by
  let C := I.image (fun i : ℕ => U+V*i)
  have hc : C ⊆ T := by intro x hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx; exact core i hi
  have hcard : C.card ≤ 5 := h5 ▸ Finset.card_image_le
  have two : 1 < (T \ C).card := by rw [Finset.card_sdiff_of_subset hc,h7]; omega
  obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp two
  have prog (w : ℚ) (hw : w∈T \ C) : ∃ p∈Z I, Represents U V w p := by
    obtain ⟨hw,hw'⟩ := Finset.mem_sdiff.mp hw
    exact progression ht hV hw core fun i hi e =>
      (hw' (Finset.mem_image.mpr ⟨i,hi,e.symm⟩)).elim
  obtain ⟨p,hp,yp⟩ := prog y hy
  obtain ⟨r,hr,zr⟩ := prog z hz
  exact ⟨y,hy,z,hz,hyz,p,hp,r,hr,fun e => hyz (same_progression hV (e ▸ yp) zr),yp,zr⟩

theorem excluded_shape {T : Finset ℚ} (ht : IsRationalDiophantineTuple T) (h7 : T.card=7)
    {I : Finset ℕ} (h5 : I.card=5) (published : (Z I).Subsingleton)
    {U V : ℚ} (hV : V ≠ 0) : ¬ ∀ i ∈ I, U+V*i ∈ T := by
  intro core
  obtain ⟨_,_,_,_,_,p,hp,r,hr,ne,_⟩ := pentad_two ht h7 h5 hV core
  exact ne (published hp hr)

/-- Table 1 coverage expressed as a hypothesis on the actual index sets. -/
def WindowCover (n k : ℕ) := ∀ J ⊆ Finset.range n, J.card=k →
  ∃ I ⊆ J, I.card=5 ∧ (Z I).Subsingleton

theorem window {T : Finset ℚ} (ht : IsRationalDiophantineTuple T) (h7 : T.card=7)
    {U V : ℚ} (hV : V ≠ 0) {n k : ℕ} (published : WindowCover n k) :
    ((Finset.range n).filter (fun i : ℕ => U+V*i ∈ T)).card < k := by
  by_contra! h
  obtain ⟨J,hJ,hk⟩ := Finset.exists_subset_card_eq h
  obtain ⟨I,hI,h5,hZ⟩ := published J (hJ.trans (Finset.filter_subset ..)) hk
  exact excluded_shape ht h7 h5 hZ hV fun i hi => (Finset.mem_filter.mp (hJ (hI hi))).2

/-- Includes compatible exterior entries and every strong entry on the core. -/
theorem witness_bound {T W : Finset ℚ} (ht : IsRationalDiophantineTuple T) (sub : W ⊆ T)
    {I : Finset ℕ} {U V : ℚ} (hV : V ≠ 0) (core : ∀ i ∈ I, U+V*i ∈ T)
    (self : ∀ y ∈ W, ∀ i ∈ I, y=U+V*i → IsSquare (y*y+1))
    (L : Finset (ℤ × ℤ)) (published : Z I ⊆ (L:Set (ℤ × ℤ))) : W.card ≤ L.card := by
  classical
  have avail (y : ℚ) (hy : y ∈ W) : ∃ p ∈ L, Represents U V y p := by
    obtain ⟨p,hp,e⟩ := progression ht hV (sub hy) core (self y hy)
    exact ⟨p,published hp,e⟩
  let f (y : ℚ) := if hy : y∈W then (avail y hy).choose else (0,0)
  have spec (y : ℚ) (hy : y∈W) : f y ∈ L ∧ Represents U V y (f y) := by
    simpa [f,hy] using (avail y hy).choose_spec
  exact Finset.card_le_card_of_injOn f (fun y hy => (spec y hy).1)
    fun y hy z hz e => same_progression hV (e ▸ (spec y hy).2) (spec z hz).2

theorem short_windows {T : Finset ℚ} (ht : IsRationalDiophantineTuple T) (h7 : T.card=7)
    {U V : ℚ} (hV : V ≠ 0) (ten : WindowCover 10 5) (fifteen : WindowCover 15 6)
    (twentythree : WindowCover 23 7) :
    let count := fun n => ((Finset.range n).filter (fun i : ℕ => U+V*i ∈ T)).card
    count 10 ≤ 4 ∧ count 15 ≤ 5 ∧ count 23 ≤ 6 :=
  ⟨Nat.le_of_lt_succ (window ht h7 hV ten), Nat.le_of_lt_succ (window ht h7 hV fifteen),
    Nat.le_of_lt_succ (window ht h7 hV twentythree)⟩

def exception : Finset ℕ := {0,13,24,33,49}

theorem exceptional_exteriors {T : Finset ℚ} (ht : IsRationalDiophantineTuple T)
    (h7 : T.card=7) {U V : ℚ} (hV : V ≠ 0) (core : ∀ i ∈ exception, U+V*i ∈ T)
    (published : ∀ p ∈ Z exception, p = (-1,49) ∨ p = (24,49)) :
    ∃ y ∈ T \ exception.image (fun i : ℕ => U+V*i),
      ∃ z ∈ T \ exception.image (fun i : ℕ => U+V*i),
        y≠z ∧ (U+49*V)*y = -1 ∧ (49*V-24*U)*z = 24 := by
  have ratio {y : ℚ} {p : ℤ × ℤ} (e : Represents U V y p) :
      ((p.2:ℚ)*V-(p.1:ℚ)*U)*y=(p.1:ℚ) := by
    obtain ⟨d,_,eq,ea⟩ := e
    rw [eq,ea]; ring
  obtain ⟨y,hy,z,hz,ne,p,hp,r,hr,distinct,yp,zr⟩ :=
    pentad_two ht h7 (I:=exception) (by decide) hV core
  have Y := ratio yp
  have Z' := ratio zr
  rcases published p hp with rfl|rfl <;> rcases published r hr with rfl|rfl <;>
    first | exact (distinct rfl).elim | skip
  all_goals norm_num at Y Z'
  all_goals first | exact ⟨y,hy,z,hz,ne,by linarith only [Y],Z'⟩ |
            exact ⟨z,hz,y,hy,ne.symm,by linarith only [Z'],Y⟩

theorem exceptional_no_strong {T : Finset ℚ} (ht : IsRationalDiophantineTuple T)
    (h7 : T.card=7) {U V : ℚ} (hV : V ≠ 0) (core : ∀ i ∈ exception, U+V*i ∈ T)
    (published : ∀ p ∈ Z exception, p = (-1,49) ∨ p = (24,49))
    {i : ℕ} (hi : i ∈ exception) : ¬ IsSquare ((U+V*i)*(U+V*i)+1) := by
  intro strong
  obtain ⟨s,hs,es⟩ := progression ht hV (core i hi) core (fun _ _ _ => strong)
  obtain ⟨y,hy,z,hz,_,p,hp,r,hr,distinct,yp,zr⟩ :=
    pentad_two ht h7 (I:=exception) (by decide) hV core
  have two : s=p ∨ s=r := by
    rcases published p hp with rfl|rfl <;> rcases published r hr with rfl|rfl <;>
      rcases published s hs with rfl|rfl <;> simp_all
  have mem := Finset.mem_image_of_mem (fun j : ℕ => U+V*j) hi
  rcases two with rfl|rfl
  · exact (Finset.mem_sdiff.mp hy).2 (same_progression hV es yp ▸ mem)
  · exact (Finset.mem_sdiff.mp hz).2 (same_progression hV es zr ▸ mem)

end ProgressionShapes
