import OSWForwardTubeWickUniquenessProbe
import OSWActualWightmanGapProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeFullEndpoint OSWForwardTubeWickUniqueness OSWActualWightmanGap

namespace OSWForwardTubeNativeEnergy

/-- The output has no tested non-vacuum time-translation spectral
weight at energies below the *same* m. Frequency is 2πp with the
ambient Fourier-transform normalization. -/
def NativeNonvacuumEnergyLowerBound (W : ScalarFamily) (m : ℝ) : Prop :=
  ∃ (hPos : PositiveWightman W) (hInv : WInvariant W),
    ∀ (u v : vacuumOrthogonal (Omega hPos : BorchersSchwartzProbe.H hPos))
      (g : 𝓢(ℝ,ℂ)), (∀ p : ℝ,m≤2*Real.pi*p → g p=0) →
      (∫ t : ℝ,(𝓕 g) t*inner ℂ (u:BorchersSchwartzProbe.H hPos)
        (poincareU hPos hInv (realTranslation (timeVector t)) v))=0

/-- Preserve a supplied native physical OS gap through the classical
reconstruction, on the unique full Wightman family. The actual Gram
and its vacuum/time intertwiners are constructed, not assumed. -/
theorem corrected_OSII_full_Wightman_inherits_OS_energy_bound {F : ScalarFamily}
    (h : ScalarOsterwalderSchrader F) {m : ℝ} (hm : 0≤m)
    (hGap : TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.WilsonIntrinsicOSResult h m) :
    ∃ W : ScalarFamily,CorrectedScalarFullWightman h.correctedAxioms W ∧ FullWickPair F W ∧
      (∀ V,FullWickPair F V→V=W) ∧ NativeNonvacuumEnergyLowerBound W m := by
  let h₀ := h.correctedAxioms
  obtain ⟨W,hR,hPW,hUnique⟩ := corrected_OSII_full_Wightman_arbitrary_pair_unique h₀
  obtain ⟨K,hHol,hTrace⟩ := corrected_OSII_tempered_time_tube_with_real_trace h₀
  obtain ⟨V,U,_,_⟩ := actual_native_whole_time_states_with_mask_trace h₀ K hHol hTrace
  obtain ⟨W',hW',G,hTime,hVac,_⟩ := actual_Wick_borchers_gram_with_transport h₀ V hTrace
  let hPos' : PositiveWightman W' :=
    positiveWightman_of_grade_gram W' G.q G.hermitian G.vacuum_values G.gram
  obtain ⟨K',hPos,hInv,hTrace',hW,_,_⟩ := hR.rprime
  have eW : W'=W := actual_Wick_boundary_unique hW' hW hPos' hPos
    (actual_Wick_real_trace_tube_unique h₀ K K' K.time_hol K'.time_hol hTrace hTrace')
  subst W'
  exact ⟨W,hR,hPW,hUnique,⟨hPos,hInv,fun u v g hg=>
    wick_GNS_nonvacuum_energy hm hGap hPos hInv G hTime hVac u v g hg⟩⟩

#print axioms corrected_OSII_full_Wightman_inherits_OS_energy_bound
end OSWForwardTubeNativeEnergy
