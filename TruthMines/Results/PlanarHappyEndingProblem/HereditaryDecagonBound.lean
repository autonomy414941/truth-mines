module

public import TruthMines.Results.PlanarHappyEndingProblem.HereditaryBalanced10Cert
public import TruthMines.Results.PlanarHappyEndingProblem.HereditaryResidual10Cert

/-!
# Hereditary Cyclic Dual LP Bound for Convex 10-Gons (`ES(10) ≤ 5144`)

Combines `balanced_10_le_3200` (`C_10 ≤ 3200`) and `residual_10_le_1942` (`D_10 ≤ 1942`) via
`erdos_szekeres_le_balanced_add_residual_add_two` to establish **`ES(10) ≤ 5144`**
(`erdos_szekeres_10_le_5144`), improving Nassajian Mojarrad & Vlachos (2016, Theorem 1.1: `5645`) by
`501` points and sharpening `erdos_szekeres_10_le_5325` (`5325`) by `181` points.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

/-- **Hereditary-Cycle Sharpened Convex 10-Gon Upper Bound (`ES(10) ≤ 5144`)**:
Every general-position set of `5144` points in `ℝ²` contains `10` points in convex position,
improving Nassajian Mojarrad & Vlachos (*Discrete Comput. Geom.* 56 (2016), 165–180, Theorem 1.1:
`5645`) by `501` points and sharpening `erdos_szekeres_10_le_5325` (`5325`) by `181` points. -/
theorem erdos_szekeres_10_le_5144 : ErdosSzekeresForcing 10 5144 := by
  have hC : ∀ cfg : OrderedPlanarConfig (3200 + 1), ¬ AvoidsCapCupGon 10 (10 - 1) (10 - 1) cfg := by
    intro cfg hAv
    have := balanced_10_le_3200 hAv
    omega
  have hD : ∀ cfg : OrderedPlanarConfig (1942 + 1), ¬ AvoidsResidualJunction 10 cfg := by
    intro cfg hAv
    have := residual_10_le_1942 hAv
    omega
  have hMain := erdos_szekeres_le_balanced_add_residual_add_two (n := 10) (by decide) hC hD
  simpa using hMain

end TruthMines.Results.PlanarHappyEndingProblem
