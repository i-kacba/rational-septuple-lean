import Disproof.FactorDegrees

namespace MirrorFactorDegrees
open FactorDegrees
set_option maxHeartbeats 0

/-- Intersections of possible ordinary dimensions for the indicated plane curves and sign Pryms. -/
def compatible (a : List ℕ) (rows : List (List ℕ)) : Finset ℕ :=
  rows.foldl (fun s b => s ∩ dimensions b) (dimensions a)

def samples : List (ℕ × List ℕ × List (List ℕ)) := [
  -- 581,602,614
  (8, [3, 5], [[2, 6]]),
  -- genus-three spoke Prym
  (10, [4, 6], [[2, 3, 5]]),
  -- genus-three mixed Prym
  (12, [2, 10], [[1, 3, 8]]),
  -- 560,586,615
  (13, [6, 7], [[4, 9]]),
  -- 560,586,612
  (14, [6, 8], [[1, 1, 12]]),
  -- 560,569,610
  (15, [3, 6, 6], [[2, 2, 5, 6], [3, 4, 4, 4]]),
  -- 560,588,605
  (16, [5, 11], [[2, 7, 7]]),
  -- 560,601,608
  (17, [5, 6, 6], [[3, 14]]),
  -- 560,610,613 Prym
  (18, [7, 11], [[4, 6, 8]]),
  -- 560,586,613
  (29, [4, 6, 19], [[3, 26]]),
  -- 560,569,605
  (29, [5, 24], [[4, 7, 18]]),
  -- 560,586,607
  (33, [7, 8, 18], [[2, 31]]),
  -- 560,588,610
  (35, [3, 7, 25], [[5, 30]]),
  -- 560,586,608
  (36, [4, 4, 7, 21], [[2, 3, 31]]),
  -- 565,582,615
  (44, [7, 37], [[9, 9, 26]]),
  -- 565,580,613
  (54, [3, 3, 5, 43], [[14, 14, 26]]),
  -- 560,589,610
  (59, [5, 10, 13, 31], [[16, 43]])]

theorem proper_dimensions : samples.all (fun (g,a,bs) =>
    decide (compatible a bs=({0,g} : Finset ℕ)))=true := by decide +kernel

/-- Two distinct sign-conjugate factors A(z) ± s B(z) give the rational
inverse on B(z) ≠ 0, with z=s². -/
theorem signed_inverse {a b z : ℚ} (hb : b≠0) (h : a^2=z*b^2) :
    (-a/b)^2=z ∧ a+(-a/b)*b=0 := by
  constructor
  · field_simp [hb]; linear_combination h
  · field_simp [hb] <;> ring

end MirrorFactorDegrees
