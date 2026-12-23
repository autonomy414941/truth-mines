import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualWightmanLinearOrderProbe

noncomputable section
open Filter Set MeasureTheory
open scoped Topology SchwartzMap FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWActualTemporalBoundary OSWActualRealRotation OSWAbsoluteNormalization OSWPointJetsComplex
open OSWActualWightmanLinearOrder

namespace BorchersSchwartzProbe

/-- A genuine E-prime to R-prime scalar outcome, including the original
Euclidean trace, the actual independently regulated Minkowski boundary,
the linear boundary order, and all distributional Wightman axioms. -/
def CorrectedScalarRprime {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (W : ScalarFamily) : Prop :=
  ∃ (K : TemperedSchwingerTimeTube F) (hPos : PositiveWightman W) (hInv : WInvariant W),
    (∀ k x t,(∀ i,0 < t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x) ∧
    IsAbsoluteWickBoundary K W ∧ WightmanLinearOrder W ∧ WLocal W ∧
    ActualSpacelikeWightmanCluster W ∧
    ∀ x y : H hPos,
      Distribution.dsupport (fun q : WightmanLightConeProbe.ST =>
        (𝓕 (WightmanLightConeProbe.embeddedCoeff (translationCoeff hPos hInv x y)
          (translationCoeff_memLp hPos hInv x y))) q) ⊆ forwardCone

/-- Corrected scalar OS II E-prime to R-prime, including uniqueness of the
full normalized distribution family giving the same original Euclidean
germs. No analytic continuation, locality, or spectrum is an input. -/
theorem corrected_OSII_existsUnique_scalar_Wightman {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃! W : ScalarFamily, CorrectedScalarRprime h W := by
  obtain ⟨K,W,hPos,hInv,hTrace,hW,hLoc,hClu,hSp⟩ := corrected_OSII_actual_Wightman h
  have hR0 := Wightman_R0prime_of_absolute_boundary K hW hPos
  refine ⟨W,⟨K,hPos,hInv,hTrace,hW,hR0,hLoc,hClu,hSp⟩,?_⟩
  rintro V ⟨L,hV,_,hLtrace,hL,_,_⟩
  exact actual_Wick_boundary_unique hL hW hV hPos
    (actual_Wick_real_trace_tube_unique h L K L.time_hol K.time_hol hLtrace hTrace)

#print axioms corrected_OSII_existsUnique_scalar_Wightman
end BorchersSchwartzProbe
