import TruthMines.UnitEquilateralTriangleDensity.DiscreteSpectralChecker

/-!
# Contractive 2×2 ODE Taylor Half-Step March Certificates (`c ∈ [1, 1523]`)

Certifies in the Lean 4 kernel (`decide +kernel`) that all `1,523` integer centers in
`besselCenterTree` validly enclose `(J₀(c), J₀'(c))` via three chained contractive ODE Taylor
half-step ranges (`m = 2..1017`, `1018..2031`, `2032..3045`).
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

theorem marchLowRange_eq_true :
    checkMarchChunk 2 1016 initY0 initZ0 initE0
      72058060278088591 72058005527966175 13295 = true := by
  decide +kernel

theorem marchMidRange_eq_true :
    checkMarchChunk 1018 1014
      72058060278088591 72058005527966175 13295
      72057203446745367 72057797601843251 26543 = true := by
  decide +kernel

theorem marchHighRange_eq_true :
    checkMarchChunk 2032 1014
      72057203446745367 72057797601843251 26543
      72057553524334052 72057236665495160 39794 = true := by
  decide +kernel

end TruthMines.UnitEquilateralTriangleDensity
