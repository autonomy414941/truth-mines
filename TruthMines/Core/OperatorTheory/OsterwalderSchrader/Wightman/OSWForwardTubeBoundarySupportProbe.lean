import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWCorrectedScalarRprimeBundleProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWSmoothCutoffForCovarianceProbe

noncomputable section
open Filter Set MeasureTheory Complex
open scoped Topology SchwartzMap FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary OSWPhysicalFlatVolume

namespace OSWForwardTubeBoundarySupport

section CompactTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed support can be tested on compact Schwartz tests without
altering the original support, by convergence in the full topology. -/
theorem vanishing_from_compact_tests (T : 𝓢(E,ℂ)→L[ℂ]ℂ) {U : Set E}
    (h : ∀ q : 𝓢(E,ℂ), HasCompactSupport (q:E→ℂ) →
      tsupport (q:E→ℂ) ⊆ U → T q=0) :
    Distribution.IsVanishingOn (fun q : 𝓢(E,ℂ)=>T q) U := by
  obtain ⟨g,hg,_,hg₀⟩ := exists_schwartz_mask (K:=({0} : Set E)) isCompact_singleton isOpen_univ (subset_univ _)
  have hg0 : g 0=1 := hg₀ (by simp)
  intro q hq
  let f (t : ℝ) := OSWCompactCutoff.dilationSchwartzCutoff g hg g.smooth' q t
  have hF : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 q) :=
    (OSWCompactCutoff.dilationSchwartzCutoff_tendsto g hg g.smooth' hg0 q).mono_left nhdsWithin_le_nhds
  have hzero : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), T (f t)=0 := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    have ht' : t ≠ 0 := (show 0<t from ht).ne'
    apply h _ (OSWCompactCutoff.compactSupport_dilationSchwartzCutoff g hg g.smooth' q ht')
    apply (closure_minimal ?_ (isClosed_tsupport (q:E→ℂ))).trans hq
    intro x hx
    by_contra hx'
    have he : f t x=g (t • x)*q x := by simp [f,OSWCompactCutoff.dilationSchwartzCutoff,ht',Pi.mul_apply]
    have hw : f t x=0 := by rw [he,image_eq_zero_of_notMem_tsupport hx',mul_zero]
    exact hx hw
  have h0 : Tendsto (fun t=>T (f t)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ hT=>hT.symm)
  exact tendsto_nhds_unique ((T.continuous.tendsto q).comp hF) h0

theorem support_from_compact_vanishing (T : 𝓢(E,ℂ)→L[ℂ]ℂ) {S : Set E} (hS : IsClosed S)
    (h : ∀ q : 𝓢(E,ℂ), HasCompactSupport (q:E→ℂ) →
      tsupport (q:E→ℂ) ⊆ Sᶜ → T q=0) :
    Distribution.dsupport (fun q : 𝓢(E,ℂ)=>T q) ⊆ S :=
  Set.sInter_subset_of_mem ⟨vanishing_from_compact_tests T h,hS⟩

end CompactTests

/-- Transport the actual absolute distribution on Euclidean spacetime
slots to the product Euclidean momentum coordinates. -/
def flatBoundary (W : ScalarFamily) (k : ℕ) : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ :=
  (W (k+1) (fun _=>PUnit.unit)).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (k+1)))

def flatRegulator {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) (k : ℕ)
    (e : Fin k→ℝ) (z : Flat (k+1)) : ℂ :=
  let x := (flat (k+1)).symm z
  K.eval k (fun i=>(e i:ℂ)-I*timeGaps x i) (spaceGaps x)

theorem flat_boundary_tendsto {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (k : ℕ) (q : 𝓢(Flat (k+1),ℂ)) :
    Tendsto (fun e : Fin k→ℝ => ∫ x : Flat (k+1), flatRegulator K k e x*q x)
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (flatBoundary W k q)) := by
  let p := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (k+1)) q
  apply (hW k p).congr
  intro e
  let L (x : Flat (k+1)) := flatRegulator K k e x*q x
  change (∫ x : Tuples (k+1),L (flat (k+1) x))=∫ x : Flat (k+1),L x
  exact (flat_preserves_actual_volume (k+1)).integral_comp
    (flat (k+1)).toHomeomorph.toMeasurableEquiv.measurableEmbedding L

/-- Closed momentum support for the same full Wightman family may be
proved uniformly on its physical half-plane regulators. No information
about the distribution has been discarded by pointwise regularization. -/
theorem flat_Wick_fourier_support {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (k : ℕ) {S : Set (Flat (k+1))} (hS : IsClosed S)
    (hz : ∀ q : 𝓢(Flat (k+1),ℂ), HasCompactSupport (q:Flat (k+1)→ℂ) →
      tsupport (q:Flat (k+1)→ℂ) ⊆ Sᶜ → ∀ e∈positiveRealCutoffs k,
      (∫ x : Flat (k+1),flatRegulator K k e x*(𝓕 q) x)=0) :
    Distribution.dsupport (fun q : 𝓢(Flat (k+1),ℂ)=>flatBoundary W k (𝓕 q)) ⊆ S := by
  let T := (flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ)
  apply support_from_compact_vanishing T hS
  intro q hqC hq
  haveI : (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)).NeBot := ambient_positiveCutoffs_neBot k
  have hInside : ∀ᶠ e in 𝓝[positiveRealCutoffs k] (0:Fin k→ℝ), e∈positiveRealCutoffs k :=
    self_mem_nhdsWithin
  have hzero : Tendsto (fun e : Fin k→ℝ => ∫ x : Flat (k+1),flatRegulator K k e x*(𝓕 q) x)
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (0:ℂ)) :=
    tendsto_const_nhds.congr' (hInside.mono (fun e he => (hz q hqC hq e he).symm))
  exact tendsto_nhds_unique (flat_boundary_tendsto hW k (𝓕 q)) hzero

#print axioms support_from_compact_vanishing
#print axioms flat_boundary_tendsto
#print axioms flat_Wick_fourier_support
end OSWForwardTubeBoundarySupport
