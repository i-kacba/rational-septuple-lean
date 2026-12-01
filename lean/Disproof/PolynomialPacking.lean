import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MirrorPacking

/-- Integer polynomials in the two coordinates of a plane model. -/
inductive Formula
  | num (c : ℤ)
  | x | y
  | add (a b : Formula) | sub (a b : Formula) | mul (a b : Formula)
  | neg (a : Formula) | pow (a : Formula) (k : ℕ)

namespace Formula

instance (n : ℕ) : OfNat Formula n := ⟨num n⟩
instance : Add Formula := ⟨add⟩
instance : Sub Formula := ⟨sub⟩
instance : Mul Formula := ⟨mul⟩
instance : Neg Formula := ⟨neg⟩
instance : HPow Formula ℕ Formula := ⟨pow⟩

def val {R : Type*} [CommRing R] (u v : R) : Formula → R
  | num c => c
  | x => u
  | y => v
  | add a b => a.val u v + b.val u v
  | sub a b => a.val u v - b.val u v
  | mul a b => a.val u v * b.val u v
  | neg a => -a.val u v
  | pow a k => a.val u v ^ k

end Formula


open Polynomial

private theorem digits (p : ℕ[X]) (b : ℕ) :
    p.eval b = p.divX.eval b * b + p.coeff 0 := by
  have h := congrArg (eval b) (divX_mul_X_add p)
  simpa using h.symm

private theorem digit_le (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  induction i generalizing p with
  | zero => have h := digits p 1; omega
  | succ i ih =>
    have h := ih (divX p)
    rw [coeff_divX] at h
    have := digits p 1
    omega

private theorem decode (p q : ℕ[X]) (b : ℕ) (hp : p.eval 1 < b) (hq : q.eval 1 < b)
    (he : p.eval b = q.eval b) : p = q := by
  ext i
  induction i generalizing p q with
  | zero =>
    have h₁ := digits p b
    have h₂ := digits q b
    have := congrArg (· % b) he
    simpa [h₁,h₂,Nat.add_mod,Nat.mod_eq_of_lt ((digit_le p 0).trans_lt hp),
      Nat.mod_eq_of_lt ((digit_le q 0).trans_lt hq)] using this
  | succ i ih =>
    rw [← coeff_divX, ← coeff_divX]
    apply ih
    · have h := digits p 1; omega
    · have h := digits q 1; omega
    · have h₁ := digits p b
      have h₂ := digits q b
      have hpos : 0 < b := by omega
      have h := congrArg (· / b) he
      have div (x y : ℕ) (hy : y<b) : (x*b+y)/b=x := by
        rw [Nat.mul_comm x b,Nat.mul_add_div hpos,Nat.div_eq_of_lt hy,Nat.add_zero]
      simpa only [h₁,h₂,div _ _ ((digit_le p 0).trans_lt hp),
        div _ _ ((digit_le q 0).trans_lt hq)] using h

private def times {R : Type*} [CommSemiring R] (p q : R × R) :=
  (p.1*q.1 + p.2*q.2,p.1*q.2 + p.2*q.1)

private def powers {R : Type*} [CommSemiring R] (p : R × R) : ℕ → R × R
  | 0 => (1,0)
  | n+1 => times (powers p n) p

private def parts {R : Type*} [CommSemiring R] (x y : R) : Formula → R × R
  | .num c => (c.toNat,(-c).toNat)
  | .x => (x,0)
  | .y => (y,0)
  | .add a b => let m := parts x y a; let n := parts x y b; (m.1+n.1,m.2+n.2)
  | .sub a b => let m := parts x y a; let n := parts x y b; (m.1+n.2,m.2+n.1)
  | .mul a b => times (parts x y a) (parts x y b)
  | .neg a => let m := parts x y a; (m.2,m.1)
  | .pow a k => powers (parts x y a) k

private theorem map_powers {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (m : R × R) (k : ℕ) :
    Prod.map f f (powers m k) = powers (Prod.map f f m) k := by
  induction k with
  | zero => simp [powers]
  | succ k ih => simp [powers,times,← ih]

private theorem map_parts {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x y : R) (a : Formula) :
    Prod.map f f (parts x y a) = parts (f x) (f y) a := by
  induction a with
  | pow a k ha => simpa [parts,← ha] using map_powers f (parts x y a) k
  | add a b ha hb | sub a b ha hb | mul a b ha hb => simp [parts,times,← ha,← hb]
  | neg a ha => simp [parts,← ha]
  | _ => simp [parts]

private theorem diff_powers (p : ℚ × ℚ) (k : ℕ) : (powers p k).1 - (powers p k).2 = (p.1-p.2)^k := by
  induction k with
  | zero => simp [powers]
  | succ k hi => rw [pow_succ,← hi]; simp [powers,times]; ring

private theorem diff_parts (x y : ℚ) (a : Formula) :
    (parts x y a).1 - (parts x y a).2 = a.val x y := by
  induction a with
  | num c => change (c.toNat : ℚ) - ((-c).toNat : ℚ) = c; exact_mod_cast Int.toNat_sub_toNat_neg c
  | pow a k ha => rw [parts,diff_powers,ha,Formula.val]
  | add a b ha hb | sub a b ha hb | mul a b ha hb => simp [parts,Formula.val,times,← ha,← hb]; ring
  | neg a ha => simp [parts,Formula.val,← ha]
  | _ => simp [parts,Formula.val]

/-- Two nested base expansions certify an integer polynomial identity by a single evaluation. -/
def certificate (a : Formula) (b c : ℕ) : Bool :=
  let size := parts 1 1 a
  let next := parts b 1 a
  let value := parts b c a
  decide (max size.1 size.2 < b ∧ max next.1 next.2 < c ∧ value.1 = value.2)

theorem certify (a : Formula) (b c : ℕ) (h : certificate a b c = true)
    (u v : ℚ) : a.val u v = 0 := by
  unfold certificate at h
  simp only [decide_eq_true_eq,max_lt_iff] at h
  let F := parts (C (X : ℕ[X])) (X : Polynomial (ℕ[X])) a
  let atN (n : ℕ) := Polynomial.mapRingHom (evalRingHom n)
  have spec (n m : ℕ) : Prod.map (eval m) (eval m) (Prod.map (atN n) (atN n) F) = parts n m a := by
    let f := (evalRingHom m).comp (atN n)
    change Prod.map f f F = _
    simpa [F,f,atN] using map_parts f (C (X : ℕ[X])) (X : Polynomial (ℕ[X])) a
  have eqb : atN b F.1 = atN b F.2 := by
    apply decode _ _ c
    · exact (congrArg Prod.fst (spec b 1)).le.trans_lt h.2.1.1
    · exact (congrArg Prod.snd (spec b 1)).le.trans_lt h.2.1.2
    · exact (congrArg Prod.fst (spec b c)).trans (h.2.2.trans (congrArg Prod.snd (spec b c)).symm)
  have eqF : F.1 = F.2 := by
    apply Polynomial.ext; intro i
    apply decode _ _ b
    · simpa [atN] using (digit_le (atN 1 F.1) i).trans_lt ((congrArg Prod.fst (spec 1 1)).le.trans_lt h.1.1)
    · simpa [atN] using (digit_le (atN 1 F.2) i).trans_lt ((congrArg Prod.snd (spec 1 1)).le.trans_lt h.1.2)
    · simpa [atN] using congrArg (fun p : ℕ[X] => p.coeff i) eqb
  let f := (eval₂RingHom (Nat.castRingHom ℚ) u)
  let g := eval₂RingHom f v
  have hz := congrArg g eqF
  have s : Prod.map g g F = parts u v a := by
    simpa [F,g,f] using map_parts g (C (X : ℕ[X])) (X : Polynomial (ℕ[X])) a
  rw [← diff_parts, ← s]; exact sub_eq_zero.mpr hz

end MirrorPacking
