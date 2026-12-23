import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualNativeVacuum
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWRotatedCut OSWForwardAtlas OSWAbsoluteNormalization

namespace OSWActualRealRotation

private def slotRotation (n : ℕ) (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) :
    Tuples n≃L[ℝ]Tuples n :=
  ContinuousLinearEquiv.piCongrRight (fun _ : Fin n => R.toContinuousLinearEquiv)

private theorem slotRotation_volume (n : ℕ) (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) :
    MeasurePreserving (slotRotation n R) :=
  volume_preserving_pi (fun _ => R.measurePreserving)

private theorem canonicalChart_volume (n : ℕ) : MeasurePreserving (canonicalAbsoluteCoords n) := by
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv : (Fin n×Fin 4)≃Fin (n*4))
  exact E.measurePreserving.comp (OSWPhysicalFlatVolume.flat_preserves_actual_volume n)

private theorem positiveDet_inverse {R : Euclidean4≃ₗᵢ[ℝ]Euclidean4}
    (hR : LinearMap.det R.toLinearEquiv.toLinearMap=1) :
    LinearMap.det R.symm.toLinearEquiv.toLinearMap=1 := by
  have hm : R.symm.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap=LinearMap.id := by
    ext v j
    change R.symm (R v) j=v j
    rw [LinearIsometryEquiv.symm_apply_apply]
  have e := congrArg LinearMap.det hm
  rw [LinearMap.det_comp,hR,mul_one,LinearMap.det_id] at e
  exact e

private theorem supported_chronological_collisionFlat {n : ℕ} (f : Test n)
    (hf : tsupport (f : Tuples n→ℂ) ⊆ {X | StrictMono (fun i => X i 0)}) :
    CollisionFlat f := by
  intro X hX
  obtain ⟨i,j,hij,he⟩ := hX
  have hnot : X∉tsupport (f : Tuples n→ℂ) := fun ht =>
    hij ((hf ht).injective (congrArg (fun z : Euclidean4 => z 0) he))
  refine ⟨image_eq_zero_of_notMem_tsupport hnot,fun r => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  exact fun hy => hnot (tsupport_iteratedFDeriv_subset r hy)

/-- The original Euclidean distribution enforces pointwise rotation
covariance on the genuine density when both charts are ordered.
No rotational covariance of an arbitrary holomorphic interpolation
is an input to the theorem. -/
theorem actual_canonical_density_rotation {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0<n) (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4)
    (hR : LinearMap.det R.toLinearEquiv.toLinearMap=1) (X : Tuples n)
    (hX : StrictMono (fun i => X i 0)) (hRX : StrictMono (fun i => R (X i) 0)) :
    correctedPhysicalDensity h.analyticInput hn (fun i => R (X i))=correctedPhysicalDensity h.analyticInput hn X := by
  classical
  let Q := canonicalAbsoluteCoords n
  let B := slotRotation n R
  let L := (Q.symm.trans B).trans Q
  let y := Q X
  let z := Q (B X)
  have hy : y∈canonicalChronological n := by
    change strictChronological (Q.symm (Q X))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hX
  have hz : z∈canonicalChronological n := by
    change strictChronological (Q.symm (Q (B X)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hRX
  have hzL : L y=z := by
    dsimp only [L,y,z,ContinuousLinearEquiv.trans_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hQ : MeasurePreserving Q.toHomeomorph.toMeasurableEquiv := canonicalChart_volume n
  have hB : MeasurePreserving B := slotRotation_volume n R
  have hL : MeasurePreserving L := hQ.comp (hB.comp hQ.symm)
  let E₁ := canonical_OS_analytic_germ h.analyticInput hn y hy
  let E₂ := canonical_OS_analytic_germ h.analyticInput hn z hz
  obtain ⟨hU,hyU,hg,_,hgF⟩ := E₁.choose_spec.choose_spec
  obtain ⟨hV,hzV,hh,_,hhF⟩ := E₂.choose_spec.choose_spec
  let O := (E₁.choose ∩ canonicalChronological n) ∩ L ⁻¹' E₂.choose
  have hO : IsOpen O := (hU.inter (canonicalChronological_isOpen n)).inter (hV.preimage L.continuous)
  have hyO : y∈O := ⟨⟨hyU,hy⟩,by change L y∈E₂.choose; rwa [hzL]⟩
  have hEq : EqOn E₁.choose_spec.choose (E₂.choose_spec.choose ∘ L) O := by
    apply continuous_representatives_eqOn hO hg (hh.comp L.continuous)
    intro f hfSupport hf
    let f' := coordinatePull L.symm 0 f
    let fA := coordinatePull Q 0 f
    have hfLeft : tsupport (f : Eucl (n*4)→ℂ) ⊆ E₁.choose :=
      hf.trans (inter_subset_left.trans inter_subset_left)
    have hfRight : tsupport (f' : Eucl (n*4)→ℂ) ⊆ E₂.choose := by
      rw [show tsupport (f' : Eucl (n*4)→ℂ)=L.symm ⁻¹' tsupport (f : Eucl (n*4)→ℂ) by
        rw [coordinatePull_tsupport]
        simp only [add_zero]]
      intro a ha
      have e := (hf ha).2
      change L (L.symm a)∈E₂.choose at e
      rwa [ContinuousLinearEquiv.apply_symm_apply] at e
    have hfFlat : CollisionFlat fA := by
      apply supported_chronological_collisionFlat
      rw [show tsupport (fA : Tuples n→ℂ)=Q ⁻¹' tsupport (f : Eucl (n*4)→ℂ) by
        rw [coordinatePull_tsupport]
        simp only [add_zero]]
      intro a ha
      have hm := ((hf ha).1.2)
      change strictChronological (Q.symm (Q a)) at hm
      rwa [ContinuousLinearEquiv.symm_apply_apply] at hm
    have hF : canonicalAbsoluteDistribution F n f=canonicalAbsoluteDistribution F n f' := by
      change F n (fun _ => PUnit.unit) fA=F n (fun _ => PUnit.unit) (coordinatePull Q 0 f')
      rw [h.rotations n (fun _ => PUnit.unit) fA hfFlat R.symm (positiveDet_inverse hR)]
      apply congrArg (F n (fun _ => PUnit.unit))
      ext x
      dsimp only [fA,f']
      rw [rotateTest_apply,coordinatePull_apply,coordinatePull_apply,coordinatePull_apply]
      simp only [add_zero]
      apply congrArg (fun w : Eucl (n*4) => f w)
      change Q (B.symm x)=L.symm (Q x)
      change Q (B.symm x)=Q (B.symm (Q.symm (Q x)))
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [←hgF f hfLeft,hF,hhF f' hfRight]
    rw [←hL.integral_comp L.toHomeomorph.measurableEmbedding (fun a => E₂.choose_spec.choose a*f' a)]
    apply integral_congr_ae
    exact Eventually.of_forall fun a => by
      change E₂.choose_spec.choose (L a)*f' (L a)=E₂.choose_spec.choose (L a)*f a
      rw [show f' (L a)=f a by
        change coordinatePull L.symm 0 f (L a)=f a
        rw [coordinatePull_apply,add_zero,ContinuousLinearEquiv.symm_apply_apply]]
  change correctedPhysicalDensity h.analyticInput hn (B X)=correctedPhysicalDensity h.analyticInput hn X
  unfold correctedPhysicalDensity
  change (if hz' : z∈canonicalChronological n then canonicalPointValue h.analyticInput hn z hz' else 0)=
    (if hy' : y∈canonicalChronological n then canonicalPointValue h.analyticInput hn y hy' else 0)
  rw [dif_pos hz,dif_pos hy]
  change E₂.choose_spec.choose z=E₁.choose_spec.choose y
  have e := (hEq hyO).symm
  change E₂.choose_spec.choose (L y)=E₁.choose_spec.choose y at e
  rwa [hzL] at e

#print axioms actual_canonical_density_rotation
end OSWActualRealRotation
