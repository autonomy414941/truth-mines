import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeCorrectedEndpointProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeEuclideanDirectionsProbe

noncomputable section
open Set Filter MeasureTheory Complex Function
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeCorrectedEndpoint OSWForwardTubeEuclideanDirections

namespace OSWForwardTubeEuclideanChart

structure OrderedEuclideanChart (n : ℕ) where
  rotation : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4
  det_one : LinearMap.det rotation.toLinearEquiv.toLinearMap=1
  perm : Equiv.Perm (Fin n)

def slotPerm (n : ℕ) (p : Equiv.Perm (Fin n)) : Tuples n≃L[ℝ]Tuples n :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n=>Euclidean4) p

def slotRot (n : ℕ) (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) : Tuples n≃L[ℝ]Tuples n :=
  ContinuousLinearEquiv.piCongrRight (fun _ : Fin n=>R.toContinuousLinearEquiv)

def OrderedEuclideanChart.map {n : ℕ} (c : OrderedEuclideanChart n) : Tuples n≃L[ℝ]Tuples n :=
  (slotRot n c.rotation).trans (slotPerm n c.perm.symm)

@[simp] theorem OrderedEuclideanChart.map_apply {n : ℕ} (c : OrderedEuclideanChart n) (X : Tuples n) (i : Fin n) :
    c.map X i=c.rotation (X (c.perm i)) := by
  simp [OrderedEuclideanChart.map,slotPerm,slotRot,ContinuousLinearEquiv.piCongrLeft,Equiv.piCongrLeft]

@[simp] theorem OrderedEuclideanChart.map_symm_apply {n : ℕ} (c : OrderedEuclideanChart n) (X : Tuples n) (i : Fin n) :
    c.map.symm X i=c.rotation.symm (X (c.perm.symm i)) := by
  have h := congrFun (c.map.apply_symm_apply X) (c.perm.symm i)
  rw [c.map_apply,Equiv.apply_symm_apply] at h
  exact c.rotation.injective (h.trans (c.rotation.apply_symm_apply _).symm)

theorem OrderedEuclideanChart.measurePreserving {n : ℕ} (c : OrderedEuclideanChart n) :
    MeasurePreserving c.map := by
  exact (measurePreserving_piCongrLeft (fun _ : Fin n=>(volume:Measure Euclidean4)) c.perm.symm).comp
    (volume_preserving_pi fun _=>c.rotation.measurePreserving)

def OrderedEuclideanChart.domain {n : ℕ} (c : OrderedEuclideanChart n) : Set (Tuples n) :=
  {X | StrictMono (fun i=>c.map X i 0)}

theorem OrderedEuclideanChart.domain_open {n : ℕ} (c : OrderedEuclideanChart n) : IsOpen c.domain := by
  have hc (i : Fin n) : Continuous (fun X : Tuples n=>c.map X i 0) :=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 4=>ℝ) 0).continuous.comp
      ((continuous_apply i).comp c.map.continuous)
  rw [show c.domain=⋂ i : Fin n, ⋂ j : Fin n,
      {X | i<j → c.map X i 0<c.map X j 0} by ext X; simp [OrderedEuclideanChart.domain,StrictMono]]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : i<j
  · simpa only [h,true_implies] using isOpen_lt (hc i) (hc j)
  · simpa only [h,false_implies,Set.setOf_true] using (isOpen_univ : IsOpen (univ : Set (Tuples n)))

theorem OrderedEuclideanChart.injective_on_domain {n : ℕ} (c : OrderedEuclideanChart n) {X : Tuples n}
    (hX : X∈c.domain) : Function.Injective X := by
  intro i j hij
  have hmono : StrictMono (fun i=>c.map X i 0) := hX
  have h : c.map X (c.perm.symm i) 0=c.map X (c.perm.symm j) 0 := by
    simp only [c.map_apply,Equiv.apply_symm_apply,hij]
  exact c.perm.symm.injective (hmono.injective h)

private theorem collisionFlat_of_injective_support {n : ℕ} (f : Test n)
    (hf : ∀ X∈tsupport (f:Tuples n→ℂ),Function.Injective X) : CollisionFlat f := by
  intro X hX
  obtain ⟨i,j,hij,he⟩ := hX
  have hnot : X∉tsupport (f:Tuples n→ℂ) := fun hx=>hij (hf X hx he)
  exact ⟨image_eq_zero_of_notMem_tsupport hnot,
    fun r=>image_eq_zero_of_notMem_tsupport (fun hx=>hnot (tsupport_iteratedFDeriv_subset r hx))⟩

private theorem ChronologicalFlat_of_support {n : ℕ} (f : Test n)
    (hf : ∀ X∈tsupport (f:Tuples n→ℂ),StrictMono (fun i=>X i 0)) : ChronologicalFlat f := by
  intro X hX
  have hnot : X∉tsupport (f:Tuples n→ℂ) := fun hx=>hX (hf X hx)
  exact ⟨image_eq_zero_of_notMem_tsupport hnot,
    fun r=>image_eq_zero_of_notMem_tsupport (fun hx=>hnot (tsupport_iteratedFDeriv_subset r hx))⟩

private theorem determinant_inverse_one (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (hR : LinearMap.det R.toLinearEquiv.toLinearMap=1) :
    LinearMap.det R.symm.toLinearEquiv.toLinearMap=1 := by
  have hm : R.symm.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap=LinearMap.id := by
    ext v j
    change R.symm (R v) j=v j
    rw [LinearIsometryEquiv.symm_apply_apply]
  have e := congrArg LinearMap.det hm
  rw [LinearMap.det_comp,hR,mul_one,LinearMap.det_id] at e
  exact e

def chartKernel {k : ℕ} (W : ScalarFamily) (c : OrderedEuclideanChart (k+1)) (X : Tuples (k+1)) : ℂ :=
  canonicalFullKernel W k (centeredWickPoint (c.map X))

/-- An actual rotated and permuted Euclidean test is represented by
the same full Wick kernel on the ordered chart. All changes of
coordinates preserve the original Haar normalization. -/
theorem chartKernel_testing {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    {k : ℕ} (c : OrderedEuclideanChart (k+1)) (f : Test (k+1))
    (hf : tsupport (f:Tuples (k+1)→ℂ)⊆c.domain) :
    Integrable (fun X=>chartKernel W c X*f X) ∧
      F (k+1) (fun _=>PUnit.unit) f=∫ X,chartKernel W c X*f X := by
  let n := k+1
  let p := permutationTest n c.perm f
  let g := rotateTest n c.rotation.symm p
  have he : (p:Tuples n→ℂ)=(f:Tuples n→ℂ) ∘ (slotPerm n c.perm).toHomeomorph := rfl
  have hfg : (g:Tuples n→ℂ)=(f:Tuples n→ℂ) ∘ c.map.symm.toHomeomorph := by
    funext X
    change g X=f (c.map.symm X)
    simp only [g,p,rotateTest_apply,permutationTest_apply]
    congr 1
  have hfFlat : CollisionFlat f :=
    collisionFlat_of_injective_support f (fun _ hx=>c.injective_on_domain (hf hx))
  have hpFlat : CollisionFlat p := by
    apply collisionFlat_of_injective_support p
    rw [he,tsupport_comp_eq_preimage]
    intro X hX
    have hh := c.injective_on_domain (hf hX)
    intro i j hij
    have ht : (slotPerm n c.perm X) (c.perm i)=(slotPerm n c.perm X) (c.perm j) := by
      simpa [slotPerm,ContinuousLinearEquiv.piCongrLeft,Equiv.piCongrLeft] using hij
    exact c.perm.injective (hh ht)
  have hgChron : ChronologicalFlat g := by
    apply ChronologicalFlat_of_support g
    rw [hfg,tsupport_comp_eq_preimage]
    intro X hX
    have hChron : c.map.symm X∈c.domain := hf hX
    change StrictMono (fun i=>c.map (c.map.symm X) i 0) at hChron
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hChron
  let w : Fin n→PUnit := fun _=>PUnit.unit
  have e : w ∘ c.perm=w := rfl
  have hF : F n w f=F n w g := by
    have h₀ := h.permutations n w f hfFlat c.perm
    rw [e] at h₀
    exact h₀.trans (h.rotations n w p hpFlat c.rotation.symm (determinant_inverse_one c.rotation c.det_one))
  obtain ⟨hg,ht⟩ := canonicalFullKernel_chronological_testing hW hInv k g hgChron
  let L (X : Tuples n) := canonicalFullKernel W k (centeredWickPoint X)*g X
  have hL (X : Tuples n) : L (c.map X)=chartKernel W c X*f X := by
    have e : g (c.map X)=f X := by
      have h := congrFun hfg (c.map X)
      simpa only [Function.comp_apply,ContinuousLinearEquiv.coe_toHomeomorph,
        ContinuousLinearEquiv.symm_apply_apply] using h
    change chartKernel W c X*g (c.map X)=_
    rw [e]
  have hI : Integrable (L ∘ c.map) := c.measurePreserving.integrable_comp_of_integrable hg
  refine ⟨hI.congr (Eventually.of_forall hL),hF.trans (ht.trans ?_)⟩
  exact ((c.measurePreserving.integral_comp c.map.toHomeomorph.toMeasurableEquiv.measurableEmbedding L).symm).trans
    (integral_congr_ae (Eventually.of_forall hL))

#print axioms OrderedEuclideanChart.domain_open
#print axioms chartKernel_testing
end OSWForwardTubeEuclideanChart
