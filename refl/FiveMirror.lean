import ExceptionalMirrorA
import ExceptionalMirrorB

/-! Reflection identity and septuple implications for the six positive-dimensional five-mark rows. -/

namespace FiveMirror
open Septuple.C0 DiophantineTuple

/-- Reflect both singleton entries of a marked quintuple whose other three entries are
the reflection centre and a complete mate pair. All three denominators are chart guards. -/
theorem reflected_fifth (t a b c : ℚ) (ha : 1+t*a ≠ 0) (hb : 1+t*b ≠ 0) (hc : 1+t*c ≠ 0) :
    let m := fun z : ℚ => (t-z)/(1+t*z)
    R5 t (m a) (m b) c (m c) * ((1+t*a)*(1+t*b))^2 =
      R5 t a b c (m c) * (1+t^2)^2 := by
  dsimp [R5]
  field_simp [ha,hb,hc]
  ring

theorem c0_row_455_560_586_603_608 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₅ x₆ = 0)
    (_extra : R5 x₀ x₂ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 :=
  ExceptionalRows.c0_row_560_586_603 h hh h12 h34 h56 hQ1 hQ2 hF3 hq hnd h0

theorem c0_row_455_560_603_608_610 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hF2 : R5 x₀ x₁ x₃ x₅ x₆ = 0)
    (hF3 : R5 x₁ x₂ x₃ x₄ x₅ = 0)
    (_extra : R5 x₀ x₂ x₄ x₅ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 :=
  ExceptionalRows.c0_row_560_603_610 h hh h12 h34 h56 hQ1 hF2 hF3 hq hnd h0

theorem c0_row_455_581_601_606_613 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₁ x₂ x₃ x₅ = 0)
    (hF2 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₁ x₂ x₄ x₅ x₆ = 0)
    (_extra : R5 x₀ x₂ x₃ x₄ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 :=
  ExceptionalRows.c0_row_581_601_613 h hh h12 h34 h56 hQ1 hF2 hF3 hq hnd h0

theorem c0_row_455_560_588_601_606 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hQ2 : R4 x₁ x₃ x₅ x₆ = 0)
    (hF3 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (_extra : R5 x₀ x₂ x₃ x₄ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 :=
  ExceptionalRows.c0_row_560_588_601 h hh h12 h34 h56 hQ1 hQ2 hF3 hq hnd h0

theorem c0_row_455_560_601_606_614 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₀ x₁ x₂ x₃ = 0)
    (hF2 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₁ x₃ x₄ x₅ x₆ = 0)
    (_extra : R5 x₀ x₂ x₃ x₄ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 :=
  ExceptionalRows.c0_row_560_601_614 h hh h12 h34 h56 hQ1 hF2 hF3 hq hnd h0

theorem c0_row_455_581_601_606_615 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ}
    (h : ℚ) (hh : h^2=1+x₀^2)
    (h12 : x₁+x₂=x₀*(1-x₁*x₂))
    (h34 : x₃+x₄=x₀*(1-x₃*x₄))
    (h56 : x₅+x₆=x₀*(1-x₅*x₆))
    (hQ1 : R4 x₁ x₂ x₃ x₅ = 0)
    (hF2 : R5 x₀ x₁ x₃ x₄ x₅ = 0)
    (hF3 : R5 x₂ x₃ x₄ x₅ x₆ = 0)
    (_extra : R5 x₀ x₂ x₃ x₄ x₆ = 0)
    (hq : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Pairwise fun x y => q x y ≠ 0)
    (hnd : [x₀, x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (h0 : ∀ x ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆], x ≠ 0) :
    IsRationalDiophantineTuple [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset ∧ [x₀, x₁, x₂, x₃, x₄, x₅, x₆].toFinset.card = 7 :=
  ExceptionalRows.c0_row_581_601_615 h hh h12 h34 h56 hQ1 hF2 hF3 hq hnd h0

end FiveMirror
