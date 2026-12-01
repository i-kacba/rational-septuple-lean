import Mathlib

/-! Finite end of the height descent. Both reduced coordinates are squares up to
the squarefree numerator 1 or 33. The search also works without coprimality. -/
namespace Elliptic66Small

private def checkPair (d m n : ℕ) : Bool :=
  let a := m^2*d
  let b := n^2
  let k := a*(a^2+297*b^2-26*a*b)
  n=0 || m=0 || a>16384 || a=9*b || a=33*b || k.sqrt^2 != k

private def checkRow (i : ℕ) : Bool :=
  (List.range 129).all (fun n => checkPair 1 i n && checkPair 33 i n)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem table : (List.range 129).all checkRow = true := by decide +kernel

/-- All positive bounded solutions have abscissa 9 or 33. -/
theorem small {d m n : ℕ} (hd : d=1 ∨ d=33) (hm : 0 < m) (hn : 0 < n)
    (ha : m^2*d ≤ 16384) (hb : n^2 ≤ 16384)
    (hz : IsSquare (((m^2*d:ℕ):ℤ)*(((m^2*d:ℕ):ℤ)^2-26*(m^2*d:ℕ)*(n^2:ℕ)+297*((n^2:ℕ):ℤ)^2))) :
    m^2*d=9*n^2 ∨ m^2*d=33*n^2 := by
  have hm' : m < 129 := by rcases hd with rfl|rfl <;> nlinarith
  have hn' : n < 129 := by nlinarith
  have R := List.all_eq_true.mp table m (List.mem_range.mpr hm')
  obtain ⟨one,thirty⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp R n (List.mem_range.mpr hn'))
  have C : checkPair d m n = true := hd.elim (fun h => h ▸ one) (fun h => h ▸ thirty)
  let a := m^2*d
  let b := n^2
  change a=9*b ∨ a=33*b
  change IsSquare ((a:ℤ)*((a:ℤ)^2-26*a*b+297*(b:ℤ)^2)) at hz
  have nonneg : 26*a*b ≤ a^2+297*b^2 := by
    have := sq_nonneg ((a:ℤ)-13*(b:ℤ))
    exact_mod_cast (show 26*(a:ℤ)*b≤(a:ℤ)^2+297*(b:ℤ)^2 by nlinarith only [this,sq_nonneg (b:ℤ)])
  have sq : IsSquare (a*(a^2+297*b^2-26*a*b)) := by
    apply Int.isSquare_natCast_iff.mp
    push_cast [Nat.cast_sub nonneg]
    convert hz using 1; ring
  obtain ⟨z,hz'⟩ := sq
  have root : (a*(a^2+297*b^2-26*a*b)).sqrt^2 = a*(a^2+297*b^2-26*a*b) := by
    rw [hz',Nat.sqrt_eq,pow_two]
  change m^2*d ≤ 16384 at ha
  change a ≤ 16384 at ha
  unfold checkPair at C
  change (decide (n=0) || decide (m=0) || decide (a>16384) || decide (a=9*b) ||
      decide (a=33*b) || ((a*(a^2+297*b^2-26*a*b)).sqrt^2 != a*(a^2+297*b^2-26*a*b)))=true at C
  simpa [hn.ne',hm.ne',not_lt.mpr ha,root] using C

end Elliptic66Small
