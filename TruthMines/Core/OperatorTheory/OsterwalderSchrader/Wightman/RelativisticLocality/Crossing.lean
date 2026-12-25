module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality.ComplexBoost
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality.AdjacentSwap
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality.WickIdentity
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality.EuclideanSymmetry

/-! # Adjacent Euclidean crossing on a genuine overlapping forward tube

Opposite imaginary boosts give a common nonempty convex tube domain.
The equality on its real Wick slice is forced by the original E1 and
E3 data and therefore extends holomorphically to that whole overlap.
No uniqueness principle on a distributional contact extension is used.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Function Complex
open scoped Topology BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality

theorem wickEmbed_apply {k : ℕ} (r : Tuples k) (i : Fin k) :
    wickEmbed k r i=wickFour (r i) := by
  funext μ
  refine Fin.cases ?_ (fun j=>?_) μ <;> simp [wickEmbed,wickFactor,wickFour]

theorem wickEmbed_mem {k : ℕ} (r : Tuples k) :
    wickEmbed k r∈forwardTube k ↔ ∀ i,0<r i 0 := by
  have h (i : Fin k) : gapIm (wickEmbed k r) i=spacetimePoint (r i 0) 0 := by
    ext μ
    refine Fin.cases ?_ (fun j=>?_) μ <;> simp [gapIm,wickEmbed_apply,wickFour,spacetimePoint,Complex.mul_im]
  simp only [forwardTube,mem_setOf_eq,h,openForwardCone,spacetimePoint_time,spatialPart_point,norm_zero]

theorem boost_wick_gaps {k : ℕ} (r : Tuples k) (u : SpatialGap) (hu : inner ℝ u u=1) (θ : ℝ) :
    boostGaps u ((θ:ℂ)*I) (wickEmbed k r)=wickEmbed k (fun i=>euclideanPlaneRotation u (-θ) (r i)) := by
  funext i
  simp only [boostGaps,wickEmbed_apply]
  rw [boost_imag_wick,euclideanPlaneRotation_components u hu]
  simp only [Real.cos_neg,Real.sin_neg]
  congr 2 <;> ring

theorem swap_wick_gaps {k : ℕ} (r : Tuples k) (j : Fin k) :
    swapGapsC j (wickEmbed k r)=wickEmbed k (swapRelative j r) := by
  funext i μ
  rw [swapGapsC_apply]
  by_cases hi : i=j
  · simp [swapRelative,hi,wickEmbed,PiLp.neg_apply]
  · by_cases h : i.val+1=j.val ∨ i.val=j.val+1
    · simp [swapRelative,hi,h,wickEmbed,PiLp.add_apply,mul_add]
    · simp [swapRelative,hi,h,wickEmbed]

private theorem wick_native {k : ℕ} (r : Tuples k) :
    wickEmbed k r=nativeSliceGaps k (fun i=>r i 0)
      (relativeIncrement (fun _=>0) (fun i=>spatialPart (r i))) := by
  funext i μ
  refine Fin.cases ?_ (fun j=>?_) μ <;>
    simp [wickEmbed,wickFactor,nativeSliceGaps,relativeIncrement,realGaps,heightGaps,spatialPart]

theorem tube_wick_real {F : ScalarFamily} {h : ScalarOSAnalyticInput F}
    {T : TimeTubeFamily} {U : DistributionFamily}
    (ht : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    (hTube : ForwardTubeRealization T U)
    {k : ℕ} (r : Tuples k) (hr : ∀ i,0<r i 0) :
    relativisticTubeValue U k (wickEmbed k r)=
      actualRealSchwinger h (fun i=>r i 0) (fun i=>spatialPart (r i)) := by
  rw [wick_native,hTube.native k _ hr]
  rw [show (fun i : Fin k=>(r i 0:ℂ)-I*((0:ℝ):ℂ))=realVectorCutoff (fun i=>r i 0) from by
    funext i
    simp [realVectorCutoff]]
  exact ht k (fun i=>spatialPart (r i)) (fun i=>r i 0) hr

theorem tube_wick_absolute {F : ScalarFamily} {h : ScalarOSAnalyticInput F}
    {T : TimeTubeFamily} {U : DistributionFamily}
    (ht : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    (hTube : ForwardTubeRealization T U)
    {k : ℕ} (X : Tuples (k+1)) (hX : strictChronological X) :
    relativisticTubeValue U k (wickEmbed k (gapIncrement X))=
      actualRealSchwinger h (relativeTimes X) (spaceGaps X) := by
  rw [gapIncrement_time_space]
  have he : ∀ i,0<relativeIncrement (relativeTimes X) (spaceGaps X) i 0 :=
    (chronological_iff_positive_relativeTimes X).mp hX
  rw [tube_wick_real ht hTube _ he]
  rfl

private theorem gapIncrement_rotate {k : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (X : Tuples (k+1)) :
    gapIncrement (fun i=>R (X i))=fun i=>R (gapIncrement X i) := by
  funext i
  exact (map_sub R _ _).symm

private theorem chronological_of_gap_pos {k : ℕ} (X : Tuples (k+1))
    (h : ∀ i,0<gapIncrement X i 0) : strictChronological X := by
  rw [chronological_iff_positive_relativeTimes]
  intro i
  exact h i

private theorem rotation_between_det (R Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (hR : LinearMap.det R.toLinearEquiv.toLinearMap=1)
    (hQ : LinearMap.det Q.toLinearEquiv.toLinearMap=1) :
    LinearMap.det (R.symm.trans Q).toLinearEquiv.toLinearMap=1 := by
  have he : R.toLinearEquiv.toLinearMap.comp R.symm.toLinearEquiv.toLinearMap=LinearMap.id := by
    ext x μ
    change R (R.symm x) μ=x μ
    rw [LinearIsometryEquiv.apply_symm_apply]
  have h := congrArg LinearMap.det he
  rw [LinearMap.det_comp,hR,one_mul,LinearMap.det_id] at h
  change LinearMap.det (Q.toLinearEquiv.toLinearMap.comp R.symm.toLinearEquiv.toLinearMap)=1
  rw [LinearMap.det_comp,hQ,h,mul_one]

/-- The exact common domain of the two opposite imaginary boosts. -/
def crossingDomain {k : ℕ} (u : SpatialGap) (θ : ℝ) (j : Fin k) : Set (ComplexGaps k) :=
  {w | boostGaps u ((θ:ℂ)*I) w∈forwardTube k ∧
    boostGaps u (((-θ:ℝ):ℂ)*I) (swapGapsC j w)∈forwardTube k}

theorem crossingDomain_isOpen {k : ℕ} (u : SpatialGap) (θ : ℝ) (j : Fin k) :
    IsOpen (crossingDomain u θ j) :=
  ((forwardTube_isOpen k).preimage (boostGapsCLM k u ((θ:ℂ)*I)).continuous).inter
  ((forwardTube_isOpen k).preimage ((boostGapsCLM k u (((-θ:ℝ):ℂ)*I)).comp (swapGapsC j)).continuous)

theorem crossingDomain_convex {k : ℕ} (u : SpatialGap) (θ : ℝ) (j : Fin k) :
    Convex ℝ (crossingDomain u θ j) :=
  ((forwardTube_convex k).linear_preimage ((boostGapsCLM k u ((θ:ℂ)*I)).toLinearMap.restrictScalars ℝ)).inter
  ((forwardTube_convex k).linear_preimage
    (((boostGapsCLM k u (((-θ:ℝ):ℂ)*I)).comp (swapGapsC j)).toLinearMap.restrictScalars ℝ))

theorem crossing_wick_real {S : FlatScalarFamily} {F : ScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) (hE3 : FlatPermutationSymmetry S)
    {h : ScalarOSAnalyticInput F} (hR : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily} {U : DistributionFamily}
    (ht : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    (hTube : ForwardTubeRealization T U)
    {k : ℕ} (u : SpatialGap) (hu : inner ℝ u u=1) (θ : ℝ) (j : Fin k)
    (r : Tuples k) (hr : wickEmbed k r∈crossingDomain u θ j) :
    relativisticTubeValue U k (boostGaps u ((θ:ℂ)*I) (wickEmbed k r))=
      relativisticTubeValue U k (boostGaps u (((-θ:ℝ):ℂ)*I) (swapGapsC j (wickEmbed k r))) := by
  let R := euclideanPlaneRotation u (-θ)
  let Q := euclideanPlaneRotation u θ
  let Z := positiveAbsoluteLift k r
  let X := fun i=>R (Z i)
  let Y := fun i=>Q (swapSlots j Z i)
  have hx : gapIncrement X=fun i=>R (r i) := by
    rw [show X=(fun i=>R (Z i)) from rfl,gapIncrement_rotate]
    rw [show gapIncrement Z=r from gapIncrement_lift r]
  have hy : gapIncrement Y=fun i=>Q (swapRelative j r i) := by
    rw [show Y=(fun i=>Q (swapSlots j Z i)) from rfl,gapIncrement_rotate,←swapRelative_gapIncrement]
    rw [show gapIncrement Z=r from gapIncrement_lift r]
  have hX : strictChronological X := by
    apply chronological_of_gap_pos
    rw [hx,←wickEmbed_mem,←show boostGaps u ((θ:ℂ)*I) (wickEmbed k r)=
      wickEmbed k (fun i=>R (r i)) from boost_wick_gaps r u hu θ]
    exact hr.1
  have hY : strictChronological Y := by
    apply chronological_of_gap_pos
    rw [hy,←wickEmbed_mem,←show boostGaps u (((-θ:ℝ):ℂ)*I) (wickEmbed k (swapRelative j r))=
      wickEmbed k (fun i=>Q (swapRelative j r i)) from by
        rw [boost_wick_gaps _ u hu (-θ),neg_neg],←swap_wick_gaps]
    exact hr.2
  rw [boost_wick_gaps _ u hu θ,swap_wick_gaps,boost_wick_gaps _ u hu (-θ),neg_neg]
  change relativisticTubeValue U k (wickEmbed k (fun i=>R (r i)))=
    relativisticTubeValue U k (wickEmbed k (fun i=>Q (swapRelative j r i)))
  rw [←hx,←hy,tube_wick_absolute ht hTube X hX,tube_wick_absolute ht hTube Y hY]
  have he : Y=fun i=>(R.symm.trans Q) (X ((Equiv.swap j.castSucc j.succ).symm i)) := by
    funext i
    simp [X,Y,swapSlots]
  rw [he]
  exact primitive_ordered_rotation_permutation hS hE3 hR (R.symm.trans Q)
    (rotation_between_det R Q (euclideanPlaneRotation_det u hu _) (euclideanPlaneRotation_det u hu _))
    (Equiv.swap j.castSucc j.succ) X hX (he ▸ hY)

private theorem crossing_seed {k : ℕ} (u : SpatialGap) (hu : inner ℝ u u=1) (θ : ℝ)
    (hs : 0<Real.sin θ) (hc : Real.sin θ<2*Real.cos θ) (j : Fin k) :
    ∃ r : Tuples k,wickEmbed k r∈crossingDomain u θ j := by
  have hnorm : ‖u‖^2=1 := (real_inner_self_eq_norm_sq u).symm.trans hu
  let r : Tuples k := fun i=>if i=j then spacetimePoint 0 u else spacetimePoint 2 0
  refine ⟨r,?_⟩
  constructor
  · rw [boost_wick_gaps _ u hu θ,wickEmbed_mem]
    intro i
    rw [euclideanPlaneRotation_components u hu]
    by_cases hi : i=j
    · simp [r,hi,hnorm]
      exact hs
    · simp [r,hi]
      linarith
  · rw [swap_wick_gaps,boost_wick_gaps _ u hu (-θ),neg_neg,wickEmbed_mem]
    intro i
    rw [euclideanPlaneRotation_components u hu]
    by_cases hi : i=j
    · simp [swapRelative,r,hi,spatialPart_smul,show -(spacetimePoint 0 u)=spacetimePoint 0 (-u) by
        ext μ; refine Fin.cases ?_ (fun l=>?_) μ <;> simp [spacetimePoint],hnorm]
      exact hs
    · by_cases h : i.val+1=j.val ∨ i.val=j.val+1
      · simp [swapRelative,r,hi,h,PiLp.add_apply,spatialPart_add,hnorm]
        linarith
      · simp [swapRelative,r,hi,h]
        linarith

/-- Genuine adjacent crossing identity on the common complex tube,
derived from primitive Euclidean symmetry rather than postulated. -/
theorem crossing_identity {S : FlatScalarFamily} {F : ScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) (hE3 : FlatPermutationSymmetry S)
    {h : ScalarOSAnalyticInput F} (hR : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily} {U : DistributionFamily}
    (ht : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    (hTube : ForwardTubeRealization T U)
    {k : ℕ} (u : SpatialGap) (hu : inner ℝ u u=1) (θ : ℝ)
    (hs : 0<Real.sin θ) (hc : Real.sin θ<2*Real.cos θ) (j : Fin k) :
    EqOn (fun w=>relativisticTubeValue U k (boostGaps u ((θ:ℂ)*I) w))
      (fun w=>relativisticTubeValue U k (boostGaps u (((-θ:ℝ):ℂ)*I) (swapGapsC j w))) (crossingDomain u θ j) := by
  obtain ⟨r,hr⟩ := crossing_seed u hu θ hs hc j
  apply wick_real_identity k (crossingDomain_isOpen u θ j) (crossingDomain_convex u θ j) _ _
    (crossing_wick_real hS hE3 hR ht hTube u hu θ j) r hr
  · intro w hw
    exact (((hTube.holomorphic k _ hw.1).differentiableAt ((forwardTube_isOpen k).mem_nhds hw.1)).comp w
      (boostGapsCLM k u ((θ:ℂ)*I)).differentiable.differentiableAt).differentiableWithinAt
  · intro w hw
    exact (((hTube.holomorphic k _ hw.2).differentiableAt ((forwardTube_isOpen k).mem_nhds hw.2)).comp w
      ((boostGapsCLM k u (((-θ:ℝ):ℂ)*I)).comp (swapGapsC j)).differentiable.differentiableAt).differentiableWithinAt

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality
