module

public import TruthMines.Results.GlobalAlignmentKernel.Statement
import TruthMines.Results.GlobalAlignmentKernel.Converse
import TruthMines.Results.GlobalAlignmentKernel.GaussianCounterexample

set_option autoImplicit false

namespace TruthMines.Results.GlobalAlignmentKernel

universe u

public theorem globalAlignmentKernelPSDCharacterization_proved :
    Claim.globalAlignmentKernelPSDCharacterization_proved := by
  refine ⟨fun _ _ hk ↦ globalAlignmentKernel_psd_equiv_aux hk, fun γ hγ ↦ ?_⟩
  have ⟨hlb, hub⟩ := gaussianWitness_quadraticForm_bounds hγ
  exact ⟨hlb, hub, not_isKernelPSD_globalAlignmentKernel_gaussian hγ,
    fun _ _ hij ↦ gaussianWitness_two_word_det_pos hγ hij⟩

public theorem globalAlignmentKernel_psd_equiv :
    Claim.globalAlignmentKernel_psd_equiv.{u} :=
  fun hk ↦ globalAlignmentKernel_psd_equiv_aux hk

public theorem isKernelPSD_globalAlignmentKernel_iff_geomTransform :
    Claim.isKernelPSD_globalAlignmentKernel_iff_geomTransform.{u} :=
  fun hk ↦ isKernelPSD_globalAlignmentKernel_iff_geomTransform_aux hk

end TruthMines.Results.GlobalAlignmentKernel
