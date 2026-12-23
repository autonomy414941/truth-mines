import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeTemporalMatchingProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeBoundarySupport OSWForwardTubeActualKernel OSWForwardTubePolarMargin OSWForwardTubeRayGeometry
open OSWForwardTubeActualTemporalTransport OSWForwardTubeTemporalMatching OSWForwardTubeFullRay
open OSWForwardTubeAnalyticPairing

namespace OSWForwardTubeCorrectedEndpoint

def canonicalFullKernel (W : ScalarFamily) (k : ℕ) : ComplexFlat (k+1)→ℂ :=
  forwardLaplace ((flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ))

private def spatialize (x : Euclidean4) : Euclidean4 :=
  WithLp.toLp 2 (Fin.cons 0 (fun j : Fin 3=>x j.succ))

/-- Wick rotation of a Euclidean tuple in its common translated
clock frame. The chosen clock origin divides out only common
translations; all adjacent imaginary time gaps are unchanged. -/
def centeredWickPoint {k : ℕ} (X : Tuples (k+1)) : ComplexFlat (k+1) :=
  rayPoint (k+1) (flat (k+1) (fun j=>spatialize (X j)))
    (positiveTimeDirection (fun i=>X i.succ 0-X i.castSucc 0)) 1

theorem canonicalFullKernel_centeredWick {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) {k : ℕ} (X : Tuples (k+1))
    (hX : StrictMono (fun i=> X i 0)) :
    canonicalFullKernel W k (centeredWickPoint X)=K.eval k (timeGaps X) (spaceGaps X) := by
  have h := forwardLaplace_temporal_match hW hInv (fun i=>X i.succ 0-X i.castSucc 0)
    (fun i=>sub_pos.mpr (hX (show i.castSucc < i.succ from Fin.castSucc_lt_succ)))
    (flat (k+1) (fun j=>spatialize (X j))) (t:=1) one_pos
  change _ = _ at h
  refine h.trans ?_
  have hspace : spaceGaps (fun j=>spatialize (X j))=spaceGaps X := by
    funext i
    ext j
    rfl
  have ht : timeGaps (fun j=>spatialize (X j))=0 := by funext i; simp [timeGaps,spatialize]
  simp only [flatRegulator,ContinuousLinearEquiv.symm_apply_apply,hspace,ht,Pi.zero_apply,mul_zero,sub_zero,one_mul]
  rfl

theorem canonicalFullKernel_chronological_testing {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) (k : ℕ) (f : Test (k+1))
    (hf : ChronologicalFlat f) :
    Integrable (fun X : Tuples (k+1)=>canonicalFullKernel W k (centeredWickPoint X)*f X) ∧
      F (k+1) (fun _=>PUnit.unit) f =
        ∫ X : Tuples (k+1),canonicalFullKernel W k (centeredWickPoint X)*f X := by
  have e : (fun X : Tuples (k+1)=>canonicalFullKernel W k (centeredWickPoint X)*f X)=
      (fun X : Tuples (k+1)=>K.eval k (timeGaps X) (spaceGaps X)*f X) := by
    funext X
    by_cases hX : StrictMono (fun i=>X i 0)
    · rw [canonicalFullKernel_centeredWick hW hInv X hX]
    · rw [(hf X hX).1,mul_zero,mul_zero]
  rw [e]
  exact K.original_distribution k f hf

/-- Genuine continuous scalar reconstruction with the canonical
full forward tube on the original Euclidean chronological tests.
The other Wightman assertions are those of the existing full
corrected E-prime to R-prime theorem. -/
structure CorrectedScalarForwardChronological {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) (W : ScalarFamily) : Prop where
  rprime : CorrectedScalarRprime h W
  full_tube : ∀ k, DifferentiableOn ℂ (canonicalFullKernel W k) (forwardTube k)
  full_ray_boundary : ∀ k (y : Flat (k+1)), ForwardImaginary k y →
    ∀ q : 𝓢(Flat (k+1),ℂ),
      Tendsto (fun t=>∫ x,canonicalFullKernel W k (rayPoint (k+1) x y t)*q x)
        (𝓝[>] (0:ℝ)) (𝓝 (flatBoundary W k q))
  chronological_euclid : ∀ k (f : Test (k+1)), ChronologicalFlat f →
    Integrable (fun X : Tuples (k+1)=>canonicalFullKernel W k (centeredWickPoint X)*f X) ∧
      F (k+1) (fun _=>PUnit.unit) f =
        ∫ X : Tuples (k+1),canonicalFullKernel W k (centeredWickPoint X)*f X

theorem corrected_OSII_existsUnique_forwardChronological {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) :
    ∃! W : ScalarFamily,CorrectedScalarForwardChronological h W := by
  obtain ⟨W,hW,hunique⟩ := corrected_OSII_existsUnique_scalar_Wightman h
  have hprev := hW
  obtain ⟨K,hPos,hInv,_,hB,_,_,_,_⟩ := hW
  refine ⟨W,⟨hprev,?_,?_,?_⟩,fun _ hV=>hunique _ hV.rprime⟩
  · exact actual_os_forwardTube_holomorphic hB hInv
  · exact fun _ _ hy q=>flatRay_kernel_boundary hB hInv hy q
  · exact fun k f hf=>canonicalFullKernel_chronological_testing hB hInv k f hf

#print axioms canonicalFullKernel_chronological_testing
#print axioms corrected_OSII_existsUnique_forwardChronological
end OSWForwardTubeCorrectedEndpoint
