import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeWickUniquenessProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeFullRayProbe

noncomputable section
open Set Filter MeasureTheory
open scoped SchwartzMap Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeFullEndpoint OSWForwardTubeWickUniqueness
open OSWForwardTubeEuclideanChart OSWForwardTubeEuclideanDensity OSWForwardTubeEuclideanRawClock
open OSWForwardTubeCorrectedEndpoint OSWForwardTubeActualKernel OSWForwardTubeRayGeometry OSWForwardTubeFullRay
open OSWForwardTubePolarMargin

namespace OSWConstructedWickPair

/-- The constructed kernel represents Euclidean distributions by
genuine integrals. Each strict ray has an absolutely integrable
Schwartz pairing before taking its boundary. A Euclidean chart orders
any collision-free point and evaluates it by the same forward tube
kernel, without asserting holomorphy at unordered off-tube points.
Competing assignments need only meet the weaker raw relation. -/
structure WickKernelRealization (F W : ScalarFamily)
    (A : (k : ℕ) → ComplexFlat (k+1) → ℂ) : Prop where
  vacuum : ∀ f : Test 0, W 0 (fun _ => PUnit.unit) f = F 0 (fun _ => PUnit.unit) f
  relation : FullWickRelation F (scalarTestValues W) A
  euclidean_integrable : ∀ k (f : Test (k+1)), CollisionFlat f →
    Integrable (fun X : Tuples (k+1) => A k (rawWickPoint (k+1) X)*f X)
  ray_integrable : ∀ k (y : Flat (k+1)), ForwardImaginary k y →
    ∀ (q : 𝓢(Flat (k+1),ℂ)) (t : ℝ), 0 < t →
      Integrable (fun x => A k (rayPoint (k+1) x y t)*q x)
  chart_coverage : ∀ k (X : Tuples (k+1)), Function.Injective X →
    ∃ c : OrderedEuclideanChart (k+1), X ∈ c.domain
  chart_value : ∀ k (c : OrderedEuclideanChart (k+1)) (X : Tuples (k+1)), X ∈ c.domain →
    A k (rawWickPoint (k+1) X) =
      A k (rawWickPoint (k+1) (c.map X))

/-- The public joint Wick relation asserts existence of a genuine
kernel and its integral/chart properties. It does not designate a
particular Euclidean extension or analytic implementation. -/
def ConstructedWickPair (F W : ScalarFamily) : Prop :=
  ∃ A, WickKernelRealization F W A

theorem ConstructedWickPair.raw {F W : ScalarFamily} (h : ConstructedWickPair F W) :
    FullWickPair F W := by
  obtain ⟨A,hA⟩ := h
  exact ⟨hA.vacuum,⟨A,hA.relation⟩⟩

theorem constructedWickPair_of_corrected_full {F W : ScalarFamily} {h : CorrectedScalarOSAxioms F}
    (hW : CorrectedScalarFullWightman h W) : ConstructedWickPair F W := by
  obtain ⟨K,hPos,hInv,_,hB,_,_,_,_⟩ := hW.rprime
  refine ⟨singleWickKernel W, ⟨fun f => (hPos.normalized f).trans (h.normalized _ f).symm,
    hW.fullWick, hW.euclid_integrable, ?_, ?_, ?_⟩⟩
  · intro k y hy q t ht
    have e : (fun x=>singleWickKernel W k (rayPoint (k+1) x y t)*q x) =
        (fun x=>canonicalFullKernel W k (rayPoint (k+1) x y t)*q x) := by
      funext x
      rw [singleWickKernel_inTube _ (rayPoint_in_forwardTube x y hy ht)]
    rw [e]
    exact flatRay_kernel_integrable hB hInv hy q ht
  · intro k X hX
    exact exists_chart_of_nonCollision hX
  · intro k c X hX
    rw [singleWickKernel_wickSlice h hB hInv X,wickEuclideanDensity_chart h hB hInv c hX]
    have hOrd : StrictMono (fun j => c.map X j 0) := hX
    rw [singleWickKernel_inTube _ ((rawWickPoint_forward_iff _).mpr hOrd),
      canonicalFullKernel_rawWick hB hInv _ hOrd]
    rfl

#print axioms constructedWickPair_of_corrected_full
end OSWConstructedWickPair
