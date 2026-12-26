module

public import TruthMines.Results.MultiSectorBlackHoleInextendibility.Statement
import TruthMines.Results.MultiSectorBlackHoleInextendibility.SubBallisticContractingObstruction
import TruthMines.Results.MultiSectorBlackHoleInextendibility.PositiveAreaCornerObstruction
import TruthMines.Results.MultiSectorBlackHoleInextendibility.ExteriorBoundaryTrap
import TruthMines.Results.MultiSectorBlackHoleInextendibility.MultiSectorUnification
import TruthMines.Results.MultiSectorBlackHoleInextendibility.WitnessPowerLawFLRW
import TruthMines.Results.MultiSectorBlackHoleInextendibility.WitnessPositiveAreaCorner
import TruthMines.Results.MultiSectorBlackHoleInextendibility.WitnessExteriorMultiSector
import TruthMines.Results.MultiSectorBlackHoleInextendibility.WitnessMilneCone

/-!
# Entry-Point Proof of `Claim.multisector_black_hole_w1s_inextendibility`

Assembles `Claim.multisector_black_hole_w1s_inextendibility`, whose **primary standalone result** is
**Part 1** (paired with Witnesses 4a and 4c)—lowering symmetry-free four-dimensional
particle-horizon / sub-ballistic contracting singularity inextendibility from `C^{0,1}_loc` down to
`C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`, without monotonicity of `a_min`), together with its sharp critical
`p = 1` four-dimensional pure Einstein vacuum (`Ric(g) = 0`) Milne-cone `C^∞` extendibility
threshold—accompanied by **supporting globalization components and a conditional multi-sector
synthesis** in Parts 2 and 3 (paired with Witnesses 4b-i and 4b-ii, building on Y. Li
`hexagon:2612.01346v1`, `hexagon:2612.01235v1`, `hexagon:2612.02652v1` and
Galloway–Ling–Sbierski `arXiv:1704.00353`, while excluding zero-area transition corners
`γ_screen → 0`):

1. `volume_subBallisticContractingExitSet4_eq_zero`,
   `futureBoundary4_eq_empty_of_globalSubBallisticContracting`, and
   `pastBoundary4_eq_empty_of_globalSubBallisticContracting`
   (`SubBallisticContractingObstruction.lean`),
2. `volume_positiveAreaCornerExitSet4_eq_zero` (`PositiveAreaCornerObstruction.lean`),
3. `exists_trappedUnderGraphBoundaryChart4_of_exteriorTimelikeComplete`
   (`ExteriorBoundaryTrap.lean`) and
   `futureBoundary4_eq_empty_of_multiSectorBlackHoleInterior` (`MultiSectorUnification.lean`),
4. `exists_powerLaw_flrw_contracting_witness` (`WitnessPowerLawFLRW.lean`),
   `exists_positiveArea_corner_witness` (`WitnessPositiveAreaCorner.lean`),
   `exists_exterior_multiSector_witness` (`WitnessExteriorMultiSector.lean`), and
   `exists_milne_cone_vacuum_witness` (`WitnessMilneCone.lean`).
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.MultiSectorBlackHoleInextendibility

/-- Full proof of `Claim.multisector_black_hole_w1s_inextendibility`. -/
public theorem multisector_black_hole_w1s_inextendibility :
    Claim.multisector_black_hole_w1s_inextendibility := by
  refine ⟨?_, ?_, ?_,
    exists_powerLaw_flrw_contracting_witness,
    ⟨exists_positiveArea_corner_witness, exists_exterior_multiSector_witness⟩,
    exists_milne_cone_vacuum_witness⟩
  · intro M _ _ _ _ g T C s hs M_ext _ _ _ _ _ g_ext ι hExt
    refine ⟨fun B => volume_subBallisticContractingExitSet4_eq_zero hs hExt B C, ?_⟩
    intro hGH hGlob
    exact ⟨futureBoundary4_eq_empty_of_globalSubBallisticContracting hGH hGlob hs hExt,
      fun T_past hT_past =>
        pastBoundary4_eq_empty_of_globalSubBallisticContracting hGH hGlob hs hExt T_past hT_past⟩
  · intro M _ _ _ _ g T S2 _ _ _ _ _ _ _ _ _ P s hs M_ext _ _ _ _ _ g_ext ι hExt B
    exact volume_positiveAreaCornerExitSet4_eq_zero hs hExt B P
  · intro M _ _ _ _ g T hGH B_int hB_future h_ext_comp
    refine ⟨?_, ?_⟩
    · intro M_ext _ _ _ _ _ g_ext ι hc0 hne
      exact exists_trappedUnderGraphBoundaryChart4_of_exteriorTimelikeComplete
        hGH hB_future h_ext_comp hc0 hne
    · intro S2 _ _ _ _ _ _ _ _ _ h_S2 ⟨M_bh⟩ s hs M_ext _ _ _ _ _ g_ext ι hExt
      exact futureBoundary4_eq_empty_of_multiSectorBlackHoleInterior
        hGH hB_future h_ext_comp M_bh hs hExt

end TruthMines.Results.MultiSectorBlackHoleInextendibility
