import Disproof.TrigonalSections

/-! The ternary characters used to saturate the subgroup of fourteen points. -/
namespace TrigonalSaturation

private def coord (i : Fin 16) (j : Fin 3) : ℤ := TrigonalSections.coordinates i j.castSucc
private def c5 : Fin 3 → ℤ := ![6,6,2]
private def c7 : Fin 3 → ℤ := ![0,1,1]
private def c3 : Fin 3 → ℤ := ![1,1,0]

theorem component_at_three (i : Fin 14) :
    (∑ j, coord (Fin.castLE (by decide) i) j * c3 j) % 3 =
      if (TrigonalSections.points i).1.2%3=0 then 0 else 1 := by revert i; decide +kernel

theorem independent_characters (a b c : ZMod 3)
    (h3 : a+b=0) (h5 : 2*c=0) (h7 : b+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  revert a b c; decide +kernel

theorem ternary_classes :
    (∑ j, (coord 5 j+coord 11 j-coord 1 j-coord 8 j)*c5 j)%9=6 ∧
    (∑ j, (2*coord 1 j+coord 3 j-coord 0 j-coord 4 j-coord 8 j)*c7 j)%3=2 := by decide +kernel

theorem residual_degrees : Nat.gcd (Nat.gcd 3249 6951) 290227=1 ∧
    3249=9*361 ∧ 6951=3*2317 ∧ 1365=3*13*35 := by decide +kernel

end TrigonalSaturation
