/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ConvexMixedHodgeRiemann.Statement
import TruthMines.Core.AlgebraicGeometry.Hodge.GradedPoincareDuality.MixedHodgeRiemann
import TruthMines.Results.ConvexMixedHodgeRiemann.ConvexMixed

/-!
# Proof of `Claim.mixedPackage_of_convex_hodgeRiemann`

Derives `Claim.mixedPackage_of_convex_hodgeRiemann` from the elementary hyperplane-section Kähler
descent and convex induction theorems `hodgeRiemann_iff_mixedHodgeRiemann_of_convex` and
`satisfiesMixedPackage_of_convex_hodgeRiemann`.
-/

set_option autoImplicit false

namespace TruthMines.Results.ConvexMixedHodgeRiemann

open TruthMines.Core.AlgebraicGeometry.Hodge.GradedPoincareDuality

public theorem mixedPackage_of_convex_hodgeRiemann :
    Claim.mixedPackage_of_convex_hodgeRiemann :=
  fun _ _ _ hU =>
    ⟨hodgeRiemann_iff_mixedHodgeRiemann_of_convex hU,
     fun hHR => (satisfiesMixedPackage_of_convex_hodgeRiemann hU hHR).1⟩

end TruthMines.Results.ConvexMixedHodgeRiemann
