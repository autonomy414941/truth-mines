/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ConvexMixedHodgeRiemann.Statement
import TruthMines.Results.ConvexMixedHodgeRiemann.ConvexMixed

/-!
# Proof of `Claim.mixedPackage_of_convex_hodgeRiemann`

Combines the elementary hyperplane-section Kähler descent and convex induction theorem
(`hodgeRiemann_iff_mixedHodgeRiemann_of_convex` and `satisfiesMixedPackage_of_convex_hodgeRiemann`)
with the 6-dimensional non-convex sharpness counterexample `ℝ[x, y]/(x y, x³ - y³)`
(`exists_nonconvex_hodgeRiemann_counterexample`, *IMRN* 2025(13), `rnaf183`, Example 2.10).
-/

set_option autoImplicit false

namespace TruthMines.Results.ConvexMixedHodgeRiemann

public theorem mixedPackage_of_convex_hodgeRiemann :
    Claim.mixedPackage_of_convex_hodgeRiemann :=
  ⟨fun _ _ _ hU =>
    ⟨hodgeRiemann_iff_mixedHodgeRiemann_of_convex hU,
     fun hHR => (satisfiesMixedPackage_of_convex_hodgeRiemann hU hHR).1⟩,
   exists_nonconvex_hodgeRiemann_counterexample⟩

end TruthMines.Results.ConvexMixedHodgeRiemann
