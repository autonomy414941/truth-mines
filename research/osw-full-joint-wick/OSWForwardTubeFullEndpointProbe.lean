import OSWForwardTubeEuclideanGlobalProbe
import OSWForwardTubeEuclideanRawClockProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeActualKernel OSWForwardTubePolarMargin OSWForwardTubeRayGeometry
open OSWForwardTubeBoundarySupport OSWForwardTubeActualTemporalTransport OSWForwardTubeTemporalMatching
open OSWForwardTubeCorrectedEndpoint OSWForwardTubeAnalyticPairing OSWForwardTubeEuclideanClock
open OSWForwardTubeEuclideanRawClock OSWForwardTubeEuclideanChart OSWForwardTubeEuclideanDensity
open OSWForwardTubeEuclideanGlobal OSWForwardTubeFullRay

namespace OSWForwardTubeFullEndpoint

/-- Left inverse on the Wick image, using the actual absolute
spacetime slots, with no deletion of the common time. -/
def wickEuclideanCoordinates (n : ℕ) (z : ComplexFlat n) : Tuples n :=
  fun i=>WithLp.toLp 2 (fun j=>if j=0 then (z (i,0)).im else (z (i,j)).re)

@[simp] theorem wickEuclideanCoordinates_rawWick (n : ℕ) (X : Tuples n) :
    wickEuclideanCoordinates n (rawWickPoint n X)=X := by
  funext i
  ext j
  by_cases hj : j=0 <;> simp [wickEuclideanCoordinates,rawWickPoint,hj,Complex.mul_im]

/-- One function on complex absolute slots: the canonical holomorphic
Fourier–Laplace kernel in the forward tube and its rotation-compatible
values on the original Euclidean Wick slice. No holomorphy is asserted
off the forward tube. -/
def singleWickKernel (W : ScalarFamily) (k : ℕ) (z : ComplexFlat (k+1)) : ℂ := by
  classical
  exact if z∈forwardTube k then canonicalFullKernel W k z
    else wickEuclideanDensity W (wickEuclideanCoordinates (k+1) z)

theorem singleWickKernel_inTube (W : ScalarFamily) {k : ℕ} {z : ComplexFlat (k+1)}
    (hz : z∈forwardTube k) : singleWickKernel W k z=canonicalFullKernel W k z := by
  simp [singleWickKernel,hz]

theorem singleWickKernel_wickSlice {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    {k : ℕ} (X : Tuples (k+1)) :
    singleWickKernel W k (rawWickPoint (k+1) X)=wickEuclideanDensity W X := by
  by_cases hz : rawWickPoint (k+1) X∈forwardTube k
  · have hX := (rawWickPoint_forward_iff X).mp hz
    let c : OrderedEuclideanChart (k+1) :=
      ⟨LinearIsometryEquiv.refl ℝ Euclidean4,by simp,Equiv.refl _⟩
    have hc : c.map X=X := by funext i; simp [OrderedEuclideanChart.map_apply,c]
    have hd : X∈c.domain := by
      change StrictMono (fun i=>c.map X i 0)
      rwa [hc]
    rw [singleWickKernel_inTube _ hz,canonicalFullKernel_rawWick hW hInv X hX,
      wickEuclideanDensity_chart h hW hInv c hd,chartKernel,hc]
  · simp [singleWickKernel,hz]

theorem singleWickKernel_original_euclid {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    (k : ℕ) (f : Test (k+1)) (hf : CollisionFlat f) :
    Integrable (fun X : Tuples (k+1)=>singleWickKernel W k (rawWickPoint (k+1) X)*f X) ∧
      F (k+1) (fun _=>PUnit.unit) f=∫ X : Tuples (k+1),singleWickKernel W k (rawWickPoint (k+1) X)*f X := by
  have e : (fun X : Tuples (k+1)=>singleWickKernel W k (rawWickPoint (k+1) X)*f X)=
      (fun X : Tuples (k+1)=>wickEuclideanDensity W X*f X) := by
    funext X
    rw [singleWickKernel_wickSlice h hW hInv X]
  rw [e]
  exact wickEuclideanDensity_flat_testing h hW hInv f hf

/-- Original corrected OS II Wick relation at all nonzero arities.
Both limits and tested Euclidean integrals use genuine full Schwartz
functions, not just a tensor core or a single time parameter. -/
structure FullWickRelation (F W : ScalarFamily)
    (A : (k : ℕ) → ComplexFlat (k+1) → ℂ) : Prop where
  forward_hol : ∀ k,DifferentiableOn ℂ (A k) (forwardTube k)
  strict_ray : ∀ k (y : Flat (k+1)),ForwardImaginary k y →
    ∀ q : 𝓢(Flat (k+1),ℂ),
      Tendsto (fun t=>∫ x,A k (rayPoint (k+1) x y t)*q x) (𝓝[>] (0:ℝ)) (𝓝 (flatBoundary W k q))
  original_euclid : ∀ k (f : Test (k+1)),CollisionFlat f →
    F (k+1) (fun _=>PUnit.unit) f=∫ X : Tuples (k+1),A k (rawWickPoint (k+1) X)*f X

theorem singleWickKernel_fullWickRelation {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) :
    FullWickRelation F W (singleWickKernel W) := by
  constructor
  · intro k
    exact (actual_os_forwardTube_holomorphic hW hInv k).congr (fun _ hz=>singleWickKernel_inTube _ hz)
  · intro k y hy q
    apply (flatRay_kernel_boundary hW hInv hy q).congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : t∈Ioi (0:ℝ))
    congr 1
    funext x
    rw [singleWickKernel_inTube W (rayPoint_in_forwardTube x y hy ht)]
    rfl
  · exact fun k f hf=>(singleWickKernel_original_euclid h hW hInv k f hf).2

structure CorrectedScalarFullWightman {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (W : ScalarFamily) : Prop where
  rprime : CorrectedScalarRprime h W
  fullWick : FullWickRelation F W (singleWickKernel W)
  euclid_integrable : ∀ k (f : Test (k+1)),CollisionFlat f →
    Integrable (fun X : Tuples (k+1)=>singleWickKernel W k (rawWickPoint (k+1) X)*f X)

/-- Corrected OS II → normalized scalar Wightman in 3+1 dimensions,
retaining the native actual OS input and the entire joint forward-tube
Wick relation on every original collision-flat Euclidean test. -/
theorem corrected_OSII_existsUnique_full_scalar_Wightman {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) :
    ∃! W : ScalarFamily,CorrectedScalarFullWightman h W := by
  obtain ⟨W,hW,hUnique⟩ := corrected_OSII_existsUnique_scalar_Wightman h
  have hprev := hW
  obtain ⟨K,hPos,hInv,_,hB,_,_,_,_⟩ := hW
  exact ⟨W,⟨hprev,singleWickKernel_fullWickRelation h hB hInv,
    fun k f hf=>(singleWickKernel_original_euclid h hB hInv k f hf).1⟩,fun V hV=>hUnique V hV.rprime⟩

#print axioms singleWickKernel_fullWickRelation
#print axioms corrected_OSII_existsUnique_full_scalar_Wightman
end OSWForwardTubeFullEndpoint

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open TruthMines.Core.MeasureTheory.GaugeTheory
open OSWForwardTubeFullEndpoint

/-- Conditional genuine Wilson interface: feeds the positive-time
approximation of the actual Wilson laws into the native continuum OS
space and then the complete forward-tube scalar reconstruction.
Neither nontriviality nor existence of the assumed scale limit is claimed. -/
theorem wilson_corrected_full_scalar_Wightman_of_scale_estimates
    {I : Type*} {l : Filter I} [l.NeBot] {S : I→ScalarFamily} {F : ScalarFamily}
    (hlim : PointwiseScaleConvergence S l F) (hEst : ScalarSchwingerScaleEstimates l S)
    {N : ℕ} (β : I→ℝ) (μ : I→ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i,IsEvenTimePeriodicLimit N (β i) (μ i))
    (s : I→PositiveWord PUnit→futureObservables (SUN N))
    (hSampling : WilsonReflectedApproximation l S μ s) :
    ∃ h : ScalarOsterwalderSchrader F, ∃! W : ScalarFamily,CorrectedScalarFullWightman h.correctedAxioms W := by
  let h : ScalarOsterwalderSchrader F := scalar_OS_of_scale_estimates hlim hEst
    (wilson_reflection_positive_schwinger_limit hlim hEst.permutations β μ law s hSampling)
  exact ⟨h,corrected_OSII_existsUnique_full_scalar_Wightman h.correctedAxioms⟩

#print axioms wilson_corrected_full_scalar_Wightman_of_scale_estimates
end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
