
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualNativeVacuum
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWForwardAtlas OSWAbsoluteNormalization

namespace OSWLocalEuclideanDensity
set_option maxHeartbeats 650000

private def slotRotate (n : ℕ) (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) : Tuples n≃L[ℝ]Tuples n :=
  ContinuousLinearEquiv.piCongrRight (fun _ : Fin n=>R.toContinuousLinearEquiv)

private def slotPermute (n : ℕ) (σ : Equiv.Perm (Fin n)) : Tuples n≃L[ℝ]Tuples n :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n=>Euclidean4) σ.symm

def orderedChart (n : ℕ) (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (σ : Equiv.Perm (Fin n)) :
    Tuples n≃L[ℝ]Tuples n :=
  (slotPermute n σ).trans (slotRotate n R)

@[simp] theorem orderedChart_apply {n : ℕ} (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (σ : Equiv.Perm (Fin n))
    (X : Tuples n) (i : Fin n) : orderedChart n R σ X i=R (X (σ i)) := by
  simp [orderedChart,slotPermute,slotRotate,ContinuousLinearEquiv.piCongrLeft,Equiv.piCongrLeft]

private theorem permutedChart_preserves {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (slotPermute n σ) :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin n=>Euclidean4) σ.symm

private theorem rotatedChart_preserves {n : ℕ} (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) :
    MeasurePreserving (slotRotate n R) :=
  volume_preserving_pi (fun _=>R.measurePreserving)

private theorem orderedChart_preserves {n : ℕ} (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (orderedChart n R σ) :=
  (rotatedChart_preserves R).comp (permutedChart_preserves σ)

private theorem proper_inverse {R : Euclidean4≃ₗᵢ[ℝ]Euclidean4}
    (hR : LinearMap.det R.toLinearMap=1) : LinearMap.det R.symm.toLinearMap=1 := by
  have h := congrArg LinearMap.det (show R.symm.toLinearMap.comp R.toLinearMap=LinearMap.id from
    LinearMap.ext (fun x=>R.symm_apply_apply x))
  rwa [LinearMap.det_comp,hR,mul_one,LinearMap.det_id] at h

def chartDomain {n : ℕ} (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (σ : Equiv.Perm (Fin n)) :
    Set (Tuples n) := {X|StrictMono (fun i=>orderedChart n R σ X i 0)}

private theorem chart_injective {n : ℕ} {R : Euclidean4≃ₗᵢ[ℝ]Euclidean4} {σ : Equiv.Perm (Fin n)}
    {X : Tuples n} (hX : X∈chartDomain R σ) : Function.Injective X := by
  intro i j h
  have he : orderedChart n R σ X (σ.symm i) 0=orderedChart n R σ X (σ.symm j) 0 := by
    simp only [orderedChart_apply,Equiv.apply_symm_apply,h]
  exact σ.symm.injective (hX.injective he)

private theorem collisionFlat_of_injective_support {n : ℕ} (f : Test n)
    (h : ∀ X∈tsupport (f : Tuples n→ℂ),Function.Injective X) : CollisionFlat f := by
  intro X hX
  obtain ⟨i,j,hij,he⟩ := hX
  have hOut : X∉tsupport (f : Tuples n→ℂ) := fun hh=>hij (h X hh he)
  exact ⟨image_eq_zero_of_notMem_tsupport hOut,fun r=>image_eq_zero_of_notMem_tsupport
    (fun hr=>hOut (tsupport_iteratedFDeriv_subset r hr))⟩

private theorem permutedTest_support {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Test n) :
    tsupport (permutationTest n σ f : Tuples n→ℂ)=
      slotPermute n σ.symm ⁻¹' tsupport (f : Tuples n→ℂ) := by
  change tsupport ((f : Tuples n→ℂ) ∘ slotPermute n σ.symm)=_
  exact tsupport_comp_eq_preimage (f : Tuples n→ℂ) (slotPermute n σ.symm).toHomeomorph

private theorem orderedChart_inverse_formula {n : ℕ}
    (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (σ : Equiv.Perm (Fin n)) (X : Tuples n) :
    (orderedChart n R σ).symm X=fun i=>R.symm (X (σ.symm i)) := by
  apply (orderedChart n R σ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext i
  simp [orderedChart_apply]

private theorem rotated_permuted_apply {n : ℕ} (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4)
    (σ : Equiv.Perm (Fin n)) (f : Test n) (X : Tuples n) :
    rotateTest n R.symm (permutationTest n σ f) X=f ((orderedChart n R σ).symm X) := by
  rw [rotateTest_apply,permutationTest_apply,orderedChart_inverse_formula]

def chartDensity {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0<n) (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (σ : Equiv.Perm (Fin n))
    (X : Tuples n) : ℂ :=
  correctedPhysicalDensity h.analyticInput hn (orderedChart n R σ X)

theorem chartDensity_analytic {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0<n) (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (σ : Equiv.Perm (Fin n)) :
    AnalyticOnNhd ℝ (chartDensity h hn R σ) (chartDomain R σ) := by
  intro X hX
  exact (correctedPhysicalDensity_analytic h.analyticInput hn (orderedChart n R σ X) hX).comp
    ((orderedChart n R σ).toContinuousLinearMap.analyticAt X)

private theorem ordered_support_flat {n : ℕ} (g : Test n)
    (hG : tsupport (g : Tuples n→ℂ)⊆{X|StrictMono (fun i=>X i 0)}) :
    ChronologicalFlat g := by
  intro X hX
  have he : X∉tsupport (g : Tuples n→ℂ) := fun h=>hX (hG h)
  exact ⟨image_eq_zero_of_notMem_tsupport he,fun k=>image_eq_zero_of_notMem_tsupport
    (fun hk=>he (tsupport_iteratedFDeriv_subset k hk))⟩

/-- On any proper rotated and permuted chronological chart, the local
density represents the very same original Euclidean distribution.
This is the chart compatibility needed before taking either adjacent
Minkowski boundary; covariance is not assumed of point evaluations. -/
theorem chartDensity_represents_original {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {k : ℕ} (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (σ : Equiv.Perm (Fin (k+1)))
    (hR : LinearMap.det R.toLinearMap=1) (f : Test (k+1))
    (hf : tsupport (f : Tuples (k+1)→ℂ)⊆chartDomain R σ) :
    F (k+1) (fun _=>PUnit.unit) f =
      ∫ X,chartDensity h (Nat.succ_pos k) R σ X*f X := by
  let P := orderedChart (k+1) R σ
  let a := permutationTest (k+1) σ f
  let g := rotateTest (k+1) R.symm a
  have hfa : CollisionFlat f := collisionFlat_of_injective_support _ (fun X hX=>chart_injective (hf hX))
  have ha : CollisionFlat a := by
    apply collisionFlat_of_injective_support
    intro X hX
    change X∈tsupport (permutationTest (k+1) σ f : Tuples (k+1)→ℂ) at hX
    rw [permutedTest_support] at hX
    have hI := chart_injective (hf (show slotPermute (k+1) σ.symm X∈tsupport (f : Tuples (k+1)→ℂ) from hX))
    intro i j e
    have H : slotPermute (k+1) σ.symm X (σ i)=slotPermute (k+1) σ.symm X (σ j) := by
      simpa [slotPermute,ContinuousLinearEquiv.piCongrLeft,Equiv.piCongrLeft] using e
    exact σ.injective (hI H)
  have hFa : F (k+1) (fun _=>PUnit.unit) f = F (k+1) (fun _=>PUnit.unit) a :=
    h.permutations (k+1) (fun _=>PUnit.unit) f hfa σ
  have hFg : F (k+1) (fun _=>PUnit.unit) a = F (k+1) (fun _=>PUnit.unit) g :=
    h.rotations (k+1) (fun _=>PUnit.unit) a ha R.symm (proper_inverse hR)
  have hEl : (g : Tuples (k+1)→ℂ)=(f : Tuples (k+1)→ℂ) ∘ P.symm :=
    funext fun X => rotated_permuted_apply R σ f X
  have hgs : tsupport (g : Tuples (k+1)→ℂ)⊆{X|StrictMono (fun i=>X i 0)} := by
    rw [hEl]
    change tsupport ((f : Tuples (k+1)→ℂ) ∘ P.symm.toHomeomorph)⊆_
    rw [tsupport_comp_eq_preimage (f : Tuples (k+1)→ℂ) P.symm.toHomeomorph]
    intro X hX
    have hq := hf (show P.symm X∈tsupport (f : Tuples (k+1)→ℂ) from hX)
    change StrictMono (fun i=>P (P.symm X) i 0) at hq
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hq
  have he := (corrected_OS_real_slice h.analyticInput).1 k g (ordered_support_flat g hgs)
  have hMP : MeasurePreserving P := orderedChart_preserves R σ
  let D := correctedPhysicalDensity h.analyticInput (Nat.succ_pos k)
  calc
    _ = F (k+1) (fun _=>PUnit.unit) g := hFa.trans hFg
    _ = ∫ X,D X*g X := by simpa only [D,physicalDensity_eq_real_schwinger] using he.2
    _ = ∫ X,D (P X)*g (P X) :=
      (hMP.integral_comp P.toHomeomorph.measurableEmbedding
        (fun X=>D X*g X)).symm
    _ = ∫ X,chartDensity h (Nat.succ_pos k) R σ X*f X := by
      simp only [hEl,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,chartDensity,D,P]

#print axioms chartDensity_analytic
#print axioms chartDensity_represents_original
end OSWLocalEuclideanDensity
