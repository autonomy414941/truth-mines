module

public import TruthMines.Results.AlmostHadamardAmplification.Statement
import TruthMines.Results.AlmostHadamardAmplification.Main

/-!
# Solutions for Almost-Hadamard Amplification
-/

set_option autoImplicit false

namespace TruthMines.Results.AlmostHadamardAmplification

public theorem universalOrderFourAmplification : Claim.universalOrderFourAmplification :=
  ⟨fun _ _ hp0 hp2 _ hU => isFlat_iff_forall_hadamard4_isLocalMax hp0 hp2 hU,
   fun _ _ hU => isFlat_iff_forall_hadamard4_isLocalMax_one hU,
   fun _ _ hp2 _ hU => isFlat_iff_forall_hadamard4_isLocalMin hp2 hU,
   fun _ _ hp0 hp2 _ hW hzero => not_isLocalMaxOnUnitary_of_exists_zero hp0 hp2 hW hzero,
   fun _ _ hW hzero => exists_oneSided_firstOrder_increase_of_zero hW hzero,
   ⟨controlWitnessU_mem_unitaryGroup, controlWitnessU_not_isFlat, controlWitnessC_isHermitian,
    controlWitness_curvature_pi_div_two, controlWitness_curvature_zero,
    controlWitness_not_isLocalMax_neg_one⟩⟩

public theorem orderFourPhaseSelectionMinimality : Claim.orderFourPhaseSelectionMinimality :=
  ⟨order_four_minimal_for_arbitrary_phase_selection.1,
   order_four_minimal_for_arbitrary_phase_selection.2,
   hadamard4_realizedDoubleAngles_eq_unitCircle⟩

public theorem cyclicFourierAmplificationAndCutoff : Claim.cyclicFourierAmplificationAndCutoff :=
  ⟨fun _ _ hp0 hp2 _ hU => isFlat_iff_eventually_fourier_isLocalMax hp0 hp2 hU,
   fun _ _ hp2 _ hU => isFlat_iff_eventually_fourier_isLocalMin hp2 hU,
   fun _ _ hn hm _ hU hcut => fourier_not_isLocalMax_one_of_cutoff hn hm hU hcut,
   fun _ hm _ hU hE => order16_fourier_cutoff_368 hm hU hE⟩

public theorem realFlatOrthogonalHessianSplitting : Claim.realFlatOrthogonalHessianSplitting :=
  ⟨fun _ _ _ _ hUnz hH hHflat B => flat_entryEnergyFirstDeriv_one_eq hUnz hH hHflat B,
   fun _ _ hm _ _ hUnz hH hHflat hHreal B =>
     realFlat_entryEnergyCurvature_one_eq hm hUnz hH hHflat hHreal B,
   fun _ _ hm _ _ hUnz hH hHflat hHreal K₀ N₀ hcompl hQ0np hQ0k hQ0n hQpi =>
     realFlat_hessian_inertia hm hUnz hH hHflat hHreal K₀ N₀ hcompl hQ0np hQ0k hQ0n hQpi,
   fun _ hm _ _ hUnz hH hHflat hHreal K₀ N₀ hcompl hdimK hQ0np hQ0k hQ0n hQpi =>
     realFlat_hessian_inertia_order16 hm hUnz hH hHflat hHreal K₀ N₀ hcompl hdimK hQ0np hQ0k hQ0n hQpi⟩

end TruthMines.Results.AlmostHadamardAmplification
