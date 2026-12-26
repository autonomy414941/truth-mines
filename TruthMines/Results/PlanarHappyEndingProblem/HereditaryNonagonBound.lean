module

public import TruthMines.Results.PlanarHappyEndingProblem.HereditaryBalanced9Cert
public import TruthMines.Results.PlanarHappyEndingProblem.HereditaryResidual9Cert

/-!
# Hereditary Cyclic Dual LP Bound for Convex 9-Gons (`ES(9) ≤ 1278`)

Combines `balanced_9_le_787` (`C_9 ≤ 787`) and `residual_9_le_489` (`D_9 ≤ 489`) via
`erdos_szekeres_le_balanced_add_residual_add_two` to establish **`ES(9) ≤ 1278`**
(`erdos_szekeres_9_le_1278`), improving Nassajian Mojarrad & Vlachos (2016, Theorem 1.1: `1508`) by
`230` points and sharpening `erdos_szekeres_9_le_1384` (`1384`) by `106` points.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

/-- **Hereditary-Cycle Sharpened Convex 9-Gon Upper Bound (`ES(9) ≤ 1278`)**:
Every general-position set of `1278` points in `ℝ²` contains `9` points in convex position,
improving Nassajian Mojarrad & Vlachos (*Discrete Comput. Geom.* 56 (2016), 165–180, Theorem 1.1:
`1508`) by `230` points and sharpening `erdos_szekeres_9_le_1384` (`1384`) by `106` points. -/
theorem erdos_szekeres_9_le_1278 : ErdosSzekeresForcing 9 1278 := by
  have hC : ∀ cfg : OrderedPlanarConfig (787 + 1), ¬ AvoidsCapCupGon 9 (9 - 1) (9 - 1) cfg := by
    intro cfg hAv
    have := balanced_9_le_787 hAv
    omega
  have hD : ∀ cfg : OrderedPlanarConfig (489 + 1), ¬ AvoidsResidualJunction 9 cfg := by
    intro cfg hAv
    have := residual_9_le_489 hAv
    omega
  have hMain := erdos_szekeres_le_balanced_add_residual_add_two (n := 9) (by decide) hC hD
  simpa using hMain

end TruthMines.Results.PlanarHappyEndingProblem
