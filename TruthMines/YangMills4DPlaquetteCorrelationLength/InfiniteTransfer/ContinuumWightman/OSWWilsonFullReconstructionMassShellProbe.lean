import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeNativeMassShellProbe
import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.ContinuumWightman.OSWWilsonFullReconstructionFromLatticeProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.MeasureTheory.GaugeTheory
open OSWForwardTubeFullEndpoint OSWForwardTubeWickUniqueness OSWForwardTubeCoreSpec OSWForwardTubeMassRegion
open BorchersSchwartzProbe WightmanLightConeProbe OSWConstructedWickPair

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

/-- The actual conditional Wilson reconstruction retains the same
invariant non-vacuum mass lower bound. The current scale estimates apply
also to the contact terms of full Schwartz tests. Existence of the required scale
limits and positive physical decay, and nontriviality of the resulting
non-vacuum sector, are not asserted. -/
theorem wilson_lattice_scaling_to_scalar_Wightman_and_same_massRegion
    {I : Type*} {l : Filter I} [l.NeBot]
    {S : I→ScalarFamily} {F : ScalarFamily} (hlim : PointwiseScaleConvergence S l F)
    (hSchwinger : ScalarSchwingerScaleEstimates l S)
    {N : ℕ} (β : I→ℝ) (μ : I→ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i,IsEvenTimePeriodicLimit N (β i) (μ i))
    (a : I→ℝ) (ha : ∀ i,0<a i) (ha0 : Tendsto a l (𝓝 0))
    (s : I→PositiveWord PUnit→futureObservables (SUN N))
    (hVac : ∀ i,s i (vacuumWord PUnit)=vacuumObservable (SUN N))
    (hSample : WilsonReflectedApproximation l S μ s)
    (hMoment : WilsonAdvancingMomentLimits l F μ a s)
    (m : ℝ) (hm : 0<m)
    (hDecay : ∀ f : TestPolynomial PUnit,∃ C : ℝ,∀ᶠ i in l,∀ n,
      ‖connectedCorrelation (μ i) n (realizePolynomial (s i) f) (realizePolynomial (s i) f)‖≤
        C*Real.exp (-m*(a i*n))) :
    ∃ h : ScalarOsterwalderSchrader F,WilsonIntrinsicComparison l h β μ law a s ∧
      ∃ (W : ScalarFamily) (hW : ScalarWightmanAxioms W), ConstructedWickPair F W ∧
        (∀ V : ScalarTestAssignment, RawFullWickPair F V → V=scalarTestValues W) ∧
        NativeNonvacuumMassRegionBound hW m := by
  obtain ⟨h,hCompare,W,hR,hPair,hU,hGap⟩ :=
    wilson_lattice_scaling_to_scalar_Wightman_and_same_physical_energy
      hlim hSchwinger β μ law a ha ha0 s hVac hSample hMoment m hm hDecay
  exact ⟨h,hCompare,W,hR,hPair,hU,nativeMassRegionBound_of_energy hR hm hGap⟩

#print axioms wilson_lattice_scaling_to_scalar_Wightman_and_same_massRegion
end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
