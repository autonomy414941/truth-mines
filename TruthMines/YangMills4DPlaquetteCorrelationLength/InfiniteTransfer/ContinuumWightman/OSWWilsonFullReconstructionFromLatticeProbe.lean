import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeCoreSpecProbe
import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.ContinuumSchwingerBridge

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.MeasureTheory.GaugeTheory
open OSWForwardTubeFullEndpoint OSWForwardTubeWickUniqueness OSWForwardTubeCoreSpec OSWConstructedWickPair

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

/-- A single conditional path from the original Wilson lattice laws through
the existing geometric scale theorem to the unique scalar Wightman data
and the same nonvacuum spectral lower bound. The current scale estimates
apply to all Schwartz tests, including contact terms. Scale convergence, all-order
Euclidean estimates, two moving moment limits and the uniform physical
decay estimate are explicit inputs. Nontriviality is not inferred. -/
theorem wilson_lattice_scaling_to_scalar_Wightman_and_same_physical_energy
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
      ∃ W : ScalarFamily,ScalarWightmanAxioms W ∧ ConstructedWickPair F W ∧
        (∀ V : ScalarTestAssignment,RawFullWickPair F V→V=scalarTestValues W) ∧
        NativeNonvacuumEnergyLowerBound W m := by
  obtain ⟨h,hGap,hComparison⟩ := wilson_lattice_scaling_to_OS_and_same_physical_gap
    hlim hSchwinger β μ law a ha ha0 s hVac hSample hMoment m hm hDecay
  let d := h.reflectedTimeData
  let Ω := intrinsicVacuum d
  let T := intrinsicT d 1
  have hNorm : ‖vacuumRestriction T Ω‖≤Real.exp (-m) := by
    apply (real_spectrum_subset_iff_norm_le (vacuumRestriction T Ω)
      ((intrinsicT_isPositive d 1).orthogonalProjectionOnto_comp (vacuumOrthogonal Ω)) (Real.exp_nonneg _)).mp
    simpa [T,Ω,d] using hGap.physical_gap 1
  exact ⟨h,hComparison,corrected_OSII_scalar_Wightman_of_timeOne_bound h.correctedAxioms hm.le hNorm⟩

#print axioms wilson_lattice_scaling_to_scalar_Wightman_and_same_physical_energy
end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
