import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWConstructedWickPairProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWCoreGapProofProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe OSWActualWightmanLinearOrder
open OSWForwardTubeFullEndpoint OSWForwardTubeWickUniqueness OSWActualWightmanGap OSWConstructedWickPair

namespace OSWForwardTubeCoreSpec

/-- Public neutral-scalar distributional result; it does not mention
the proof of any Euclidean axiom, a regulator, or a chosen analytic kernel. -/
structure ScalarWightmanAxioms (W : ScalarFamily) : Prop where
  positive : PositiveWightman W
  covariance : WInvariant W
  linearOrder : WightmanLinearOrder W
  locality : WLocal W
  cluster : ActualSpacelikeWightmanCluster W
  spectrum : ∀ x y : H positive,
    Distribution.dsupport (fun q : WightmanLightConeProbe.ST =>
      (𝓕 (WightmanLightConeProbe.embeddedCoeff (translationCoeff positive covariance x y)
        (translationCoeff_memLp positive covariance x y))) q) ⊆ forwardCone

theorem scalarWightmanAxioms_of_rprime {F W : ScalarFamily} {h : CorrectedScalarOSAxioms F}
    (hR : CorrectedScalarRprime h W) : ScalarWightmanAxioms W := by
  obtain ⟨_,hPos,hInv,_,_,hOrder,hLoc,hC,hSp⟩ := hR
  exact ⟨hPos,hInv,hOrder,hLoc,hC,hSp⟩

/-- Corrected scalar OS II in the public distribution-only formulation.
The Wick kernel is required holomorphic on the joint forward tube;
values on other Euclidean orderings are recovered by the primitive
Euclidean symmetries, not claimed holomorphic off that tube. -/
theorem corrected_OSII_scalar_Wightman_public_spec {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) :
    ∃ W : ScalarFamily,ScalarWightmanAxioms W ∧ ConstructedWickPair F W ∧
      ∀ V : ScalarTestAssignment,RawFullWickPair F V→V=scalarTestValues W := by
  obtain ⟨W,hW,_,hU⟩ := corrected_OSII_full_Wightman_arbitrary_assignment_unique h
  exact ⟨W,scalarWightmanAxioms_of_rprime hW.rprime,constructedWickPair_of_corrected_full hW,hU⟩

def NativeNonvacuumEnergyLowerBound (W : ScalarFamily) (m : ℝ) : Prop :=
  ∃ (hPos : PositiveWightman W) (hInv : WInvariant W),
    ∀ (u v : vacuumOrthogonal (Omega hPos : H hPos))
      (g : 𝓢(ℝ,ℂ)), (∀ p : ℝ,m≤2*Real.pi*p→g p=0)→
      (∫ t : ℝ,(𝓕 g) t*inner ℂ (u:H hPos)
        (poincareU hPos hInv (realTranslation (timeVector t)) v))=0

/-- Core version of the same-energy transfer. All original Euclidean
assumptions are collision-flat; the only additional premise is the
time-one bound on the native vacuum orthogonal complement. -/
theorem corrected_OSII_scalar_Wightman_of_timeOne_bound {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) {m : ℝ} (hm : 0≤m)
    (hNorm : ‖vacuumRestriction (intrinsicT h.reflectedTimeData 1)
      (intrinsicVacuum h.reflectedTimeData)‖≤Real.exp (-m)) :
    ∃ W : ScalarFamily, ScalarWightmanAxioms W ∧ ConstructedWickPair F W ∧
      (∀ V : ScalarTestAssignment,RawFullWickPair F V→V=scalarTestValues W) ∧
      NativeNonvacuumEnergyLowerBound W m := by
  obtain ⟨W,hR,_,hUnique⟩ := corrected_OSII_full_Wightman_arbitrary_assignment_unique h
  obtain ⟨K,hHol,hTrace⟩ := corrected_OSII_tempered_time_tube_with_real_trace h.analyticInput
  obtain ⟨V,U,_,_⟩ := actual_native_whole_time_states_with_mask_trace h.analyticInput K hHol hTrace
  obtain ⟨W',hW',G,hTime,hVac,_⟩ := actual_Wick_borchers_gram_with_transport h V hTrace
  let hPos' : PositiveWightman W' :=
    positiveWightman_of_grade_gram W' G.q G.hermitian G.vacuum_values G.gram
  have hWaxioms := scalarWightmanAxioms_of_rprime hR.rprime
  have hPW := constructedWickPair_of_corrected_full hR
  obtain ⟨K',hPos,hInv,hTrace',hW,_,_⟩ := hR.rprime
  have eW : W'=W := actual_Wick_boundary_unique hW' hW hPos' hPos
    (actual_Wick_real_trace_tube_unique h K K' K.time_hol K'.time_hol hTrace hTrace')
  subst W'
  exact ⟨W,hWaxioms,hPW,hUnique,⟨hPos,hInv,fun u v g hg=>
    wick_GNS_nonvacuum_energy_of_timeOne_bound h.reflectedTimeData hm hNorm hPos hInv G hTime hVac u v g hg⟩⟩

#print axioms corrected_OSII_scalar_Wightman_public_spec
#print axioms corrected_OSII_scalar_Wightman_of_timeOne_bound
end OSWForwardTubeCoreSpec
