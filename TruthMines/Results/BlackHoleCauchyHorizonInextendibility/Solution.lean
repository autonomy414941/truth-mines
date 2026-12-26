module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.Statement
import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.TidalShearPropagation
import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.HorizonExitNull
import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalSpin2Witness

/-!
# Entry-Point Proof of `Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility`

Assembles the three parts of `Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility` from:
1. `ae_pointwise_weyl_and_chi_Lp_blowup` (`TidalShearPropagation.lean`),
2. `volume_sphericalHorizonExitSet4_eq_zero` and `sphericalComponentFutureBoundary4_eq_empty`
   (`HorizonExitNull.lean`), and
3. `exists_sphericalSpin2_w11_witness` (`SphericalSpin2Witness.lean`).
-/

@[expose] public section

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

/-- Full proof of `Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility`. -/
public theorem spherical_spin2_cauchy_horizon_w1s_inextendibility :
    Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility := by
  refine ⟨?_, exists_sphericalSpin2_w11_witness⟩
  intro M _ _ _ _ g T S2 _ _ _ _ _ _ _ _ _ h_S2 H
  refine ⟨ae_pointwise_weyl_and_chi_Lp_blowup (g := g) (T := T) (h_S2 := h_S2) H, ?_⟩
  intro s hs M_ext _ _ _ _ _ g_ext ι hExt
  refine ⟨fun B => ?_, fun hGH => ?_⟩
  · apply volume_sphericalHorizonExitSet4_eq_zero (s := s) (g := g) (T := T) (h_S2 := h_S2)
      (g_ext := g_ext) (ι := ι)
    all_goals assumption
  · apply sphericalComponentFutureBoundary4_eq_empty (s := s) (g := g) (T := T) (h_S2 := h_S2)
      (g_ext := g_ext) (ι := ι)
    all_goals assumption

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
