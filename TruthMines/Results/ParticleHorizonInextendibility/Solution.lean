module

public import TruthMines.Results.ParticleHorizonInextendibility.Statement
import TruthMines.Results.ParticleHorizonInextendibility.SubBallisticContractingObstruction
import TruthMines.Results.ParticleHorizonInextendibility.WitnessPowerLawFLRW
import TruthMines.Results.ParticleHorizonInextendibility.WitnessMilneCone

/-!
# Entry-Point Proof of `Claim.particle_horizon_w1s_inextendibility`

Assembles `Claim.particle_horizon_w1s_inextendibility`:
1. `volume_subBallisticContractingExitSet4_eq_zero`,
   `futureBoundary4_eq_empty_of_globalSubBallisticContracting`, and
   `pastBoundary4_eq_empty_of_globalSubBallisticContracting`
   (`SubBallisticContractingObstruction.lean`),
2. `exists_powerLaw_flrw_contracting_witness` (`WitnessPowerLawFLRW.lean`), and
3. `exists_milne_cone_vacuum_witness` (`WitnessMilneCone.lean`).
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.ParticleHorizonInextendibility

/-- Full proof of `Claim.particle_horizon_w1s_inextendibility`. -/
public theorem particle_horizon_w1s_inextendibility :
    Claim.particle_horizon_w1s_inextendibility := by
  refine ⟨?_,
    exists_powerLaw_flrw_contracting_witness,
    exists_milne_cone_vacuum_witness⟩
  intro M _ _ _ _ g T C s hs M_ext _ _ _ _ _ g_ext ι hExt
  refine ⟨fun B => volume_subBallisticContractingExitSet4_eq_zero hs hExt B C, ?_⟩
  intro hGH hGlob
  exact ⟨futureBoundary4_eq_empty_of_globalSubBallisticContracting hGH hGlob hs hExt,
    fun T_past hT_past =>
      pastBoundary4_eq_empty_of_globalSubBallisticContracting hGH hGlob hs hExt T_past hT_past⟩

end TruthMines.Results.ParticleHorizonInextendibility
