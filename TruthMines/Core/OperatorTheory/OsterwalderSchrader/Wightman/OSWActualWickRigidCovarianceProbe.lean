import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualGradedEnergyProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualRealRotationProbe
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWActualTemporalBoundary OSWPointJetsComplex OSWAbsoluteNormalization OSWRealRelativePacket

namespace OSWActualRealRotation

private theorem rigid_constantCutoff_tendsto (m : ℕ) :
    Tendsto (fun a : ℝ => fun _ : Fin m => a) (𝓝[>] (0:ℝ))
      (𝓝[positiveRealCutoffs m] (0:Fin m→ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_pi_nhds.2 (fun _ => nhdsWithin_le_nhds),?_⟩
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with a ha
  exact fun _ => ha

private def rigidPhysicalKernel {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (e : ℝ) (X : Tuples (k+1)) : ℂ :=
  K.eval k (fun i => (e:ℂ)-I*timeGaps X i) (spaceGaps X)

/-- All actual absolute Wick distributions are invariant under
simultaneous spacetime translations, with the exact original
Schwartz pullback and no restriction to factorized tests. -/
theorem actual_absolute_Wick_translationInvariant {F : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    {W : ScalarFamily} (hW : IsAbsoluteWickBoundary K W) :
    ∀ n (f : Test n) (a : Euclidean4),
      W n (fun _ => PUnit.unit) (translationTest n a f)=W n (fun _ => PUnit.unit) f := by
  intro n f a
  cases n with
  | zero =>
    apply congrArg (W 0 (fun _ => PUnit.unit))
    ext X
    rw [translationTest_apply]
    apply congrArg (fun Y : Tuples 0 => f Y)
    funext i
    exact i.elim0
  | succ k =>
    letI : (volume : Measure Euclidean4).IsAddHaarMeasure := by
      rw [←(EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
      infer_instance
    letI : (volume : Measure (Tuples (k+1))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    have ht (X : Tuples (k+1)) : timeGaps (fun i => X i+a)=timeGaps X := by
      funext i
      simp only [timeGaps,PiLp.add_apply,add_sub_add_right_eq_sub]
    have hx (X : Tuples (k+1)) : spaceGaps (fun i => X i+a)=spaceGaps X := by
      funext i
      ext j
      simp only [spaceGaps,PiLp.add_apply,WithLp.ofLp_toLp,add_sub_add_right_eq_sub]
    have he (e : ℝ) :
        (∫ X,rigidPhysicalKernel K e X * translationTest (k+1) a f X)=
          ∫ X,rigidPhysicalKernel K e X*f X := by
      let g (X : Tuples (k+1)) := rigidPhysicalKernel K e X*f X
      have hc := integral_add_right_eq_self (μ:=(volume : Measure (Tuples (k+1)))) g (fun _ : Fin (k+1) => a)
      rw [←hc]
      apply integral_congr_ae
      exact Eventually.of_forall fun X => by
        change rigidPhysicalKernel K e X * translationTest (k+1) a f X=
          rigidPhysicalKernel K e (fun i=>X i+a)*f (fun i=>X i+a)
        rw [translationTest_apply]
        unfold rigidPhysicalKernel
        rw [ht,hx]
    exact tendsto_nhds_unique
      (((hW k (translationTest (k+1) a f)).comp (rigid_constantCutoff_tendsto k)).congr'
        (Eventually.of_forall he))
      ((hW k f).comp (rigid_constantCutoff_tendsto k))

private def rigidSpacePart (x : Euclidean4) : SpatialGap := WithLp.toLp 2 (fun j : Fin 3 => x j.succ)

private def rigidSpaceAction (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (x : SpatialGap) : SpatialGap :=
  rigidSpacePart (R (spacetimeIncrement 0 x))

private theorem rigid_timeAxis_fix (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (hR : ∀ x : Euclidean4,R x 0=x 0) :
    ∀ t, R (timeVector t)=timeVector t := by
  have hInner (x : Euclidean4) : inner ℝ (timeVector 1) x=x 0 := by
    simp [timeVector,EuclideanSpace.inner_single_left]
  have hE : R.symm (timeVector 1)=timeVector 1 := by
    apply ext_inner_right ℝ
    intro x
    rw [←R.inner_map_map (R.symm (timeVector 1)) x,LinearIsometryEquiv.apply_symm_apply,hInner,hInner,hR]
  have hE' : R (timeVector 1)=timeVector 1 := by exact (congrArg R hE).symm.trans (by simp)
  intro t
  have e : timeVector t=t • timeVector 1 := by
    ext i
    simp [timeVector,EuclideanSpace.single]
  rw [e,map_smul,hE']

private theorem rigidSpace_increment (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (hR : ∀ x : Euclidean4,R x 0=x 0)
    (t : ℝ) (x : SpatialGap) :
    R (spacetimeIncrement t x)=spacetimeIncrement t (rigidSpaceAction R x) := by
  have e : spacetimeIncrement t x=timeVector t+spacetimeIncrement 0 x := by
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [spacetimeIncrement,timeVector,EuclideanSpace.single]
    · simp [spacetimeIncrement,timeVector,EuclideanSpace.single]
  rw [e,map_add,rigid_timeAxis_fix R hR]
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [spacetimeIncrement,timeVector,EuclideanSpace.single,hR]
  · simp [spacetimeIncrement,timeVector,EuclideanSpace.single,rigidSpaceAction,rigidSpacePart]

private theorem rigidSpace_accumulate (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (hR : ∀ x : Euclidean4,R x 0=x 0)
    {k : ℕ} (t : Fin k→ℝ) (y : Fin k→SpatialGap) :
    (fun i=>R (OSWRealRelativePacket.accumulate 0 t y i)) = OSWRealRelativePacket.accumulate 0 t (fun i=>rigidSpaceAction R (y i)) := by
  funext i
  unfold OSWRealRelativePacket.accumulate prefixSum
  simp only [zero_add,map_sum,rigidSpace_increment R hR]

private theorem rigidSpace_real_value {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (hdet : LinearMap.det R.toLinearEquiv.toLinearMap=1)
    (hR : ∀ x : Euclidean4,R x 0=x 0) {k : ℕ} (t : Fin k→ℝ)
    (y : Fin k→SpatialGap) (ht : ∀ i,0<t i) :
    actualRealSchwinger h.analyticInput t (fun i=>rigidSpaceAction R (y i))=actualRealSchwinger h.analyticInput t y := by
  let X := OSWRealRelativePacket.accumulate 0 t y
  let Y := OSWRealRelativePacket.accumulate 0 t (fun i=>rigidSpaceAction R (y i))
  have eX := accumulate_original_gaps 0 t y
  have eY := accumulate_original_gaps 0 t (fun i=>rigidSpaceAction R (y i))
  have eT (a : Fin k→SpatialGap) : relativeTimes (OSWRealRelativePacket.accumulate 0 t a)=t := by
    funext i
    have e := congrArg (fun z : Fin k→ℂ => (z i).re) (accumulate_original_gaps 0 t a).1
    simpa only [relativeTimes,timeGaps,Complex.ofReal_re] using e
  have hX : StrictMono (fun i=>X i 0) :=
    (chronological_iff_positive_relativeTimes X).2 (by simpa only [X,eT] using ht)
  have hY : StrictMono (fun i=>R (X i) 0) := by simpa only [hR] using hX
  have hE := actual_canonical_density_rotation h (Nat.succ_pos k) R hdet X hX hY
  rw [show (fun i=>R (X i))=Y from rigidSpace_accumulate R hR t y,
    physicalDensity_eq_real_schwinger,physicalDensity_eq_real_schwinger] at hE
  simpa only [X,Y,eX.2,eY.2,eT] using hE

theorem actual_time_tube_spatialRotation {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (hdet : LinearMap.det R.toLinearEquiv.toLinearMap=1)
    (hR : ∀ x : Euclidean4,R x 0=x 0) {k : ℕ} (y : Fin k→SpatialGap)
    {z : Fin k→ℂ} (hz : z∈positiveProductTube k) :
    K.eval k z (fun i=>rigidSpaceAction R (y i))=K.eval k z y := by
  let A : Set (Fin k→ℝ) := univ
  have he : rightArgumentDomain A=positiveProductTube k := by ext z; simp [rightArgumentDomain,A,positiveProductTube]
  have h₁ : DifferentiableOn ℂ (fun z=>K.eval k z (fun i=>rigidSpaceAction R (y i))) (rightArgumentDomain A) := by
    rw [he]
    exact K.time_hol _ _
  have h₂ : DifferentiableOn ℂ (fun z=>K.eval k z y) (rightArgumentDomain A) := by
    rw [he]
    exact K.time_hol _ _
  have hEq := actual_mixed_cut_overlap (A:=A) (B:=A) isOpen_univ isOpen_univ (fun _ _ _ _ => mem_univ _)
    (fun _ _ _ _ => mem_univ _) h₁ h₂ (by
      intro t ht
      have ht' : ∀ i,0<t i := by
        have e := ht.1
        rw [he] at e
        exact fun i => by simpa only [OSWPhysicalChartGlue.realPoint,Complex.ofReal_re] using e i
      rw [hTrace _ _ _ ht',hTrace _ _ _ ht']
      exact rigidSpace_real_value h R hdet hR t y ht')
  rw [he] at hEq
  exact hEq ⟨hz,hz⟩

#print axioms actual_absolute_Wick_translationInvariant
#print axioms actual_time_tube_spatialRotation


private theorem rigidSpaceApply_gaps (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4)
    (hR : ∀ x : Euclidean4,R x 0=x 0) {k : ℕ} (X : Tuples (k+1)) :
    timeGaps (fun i => R (X i))=timeGaps X ∧
    spaceGaps (fun i => R (X i)) = fun j=>rigidSpaceAction R (spaceGaps X j) := by
  constructor
  · funext j
    simp only [timeGaps,hR]
  · funext j
    have Δ : X j.succ-X j.castSucc=spacetimeIncrement (relativeTimes X j) (spaceGaps X j) := by
      ext i
      refine Fin.cases ?_ (fun l=>?_) i <;> rfl
    have H := congrArg rigidSpacePart (rigidSpace_increment R hR (relativeTimes X j) (spaceGaps X j))
    rw [←Δ,map_sub] at H
    exact H

/-- Proper spatial rotation covariance of the same actual joint
Minkowski boundary. The proof transports the true real trace through
the multi-gap tube and then pushes the measure on the full tests. -/
theorem actual_absolute_Wick_spatialRotation {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {W : ScalarFamily} (hW : IsAbsoluteWickBoundary K W)
    (R : Euclidean4≃ₗᵢ[ℝ]Euclidean4) (hdet : LinearMap.det R.toLinearEquiv.toLinearMap=1)
    (hR : ∀ x : Euclidean4,R x 0=x 0) :
    ∀ n (f : Test n),
      W n (fun _=>PUnit.unit) (rotateTest n R f)=W n (fun _=>PUnit.unit) f := by
  intro n f
  cases n with
  | zero =>
    apply congrArg (W 0 (fun _=>PUnit.unit))
    ext X
    rw [rotateTest_apply]
    apply congrArg (fun Y : Tuples 0 => f Y)
    funext i
    exact i.elim0
  | succ k =>
    let Q : Tuples (k+1) ≃ᵐ Tuples (k+1) :=
      (ContinuousLinearEquiv.piCongrRight (fun _ : Fin (k+1) => R.toContinuousLinearEquiv)).toHomeomorph.toMeasurableEquiv
    have hQ (X : Tuples (k+1)) : ∀ i, Q X i = R (X i) := fun _=>rfl
    have hVol : MeasurePreserving Q := volume_preserving_pi (fun _=>R.measurePreserving)
    have hNear : ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e := self_mem_nhdsWithin
    have he : (fun e : ℝ => ∫ X,rigidPhysicalKernel K e X * rotateTest (k+1) R f X)=ᶠ[𝓝[>] (0:ℝ)]
        (fun e=>∫ X,rigidPhysicalKernel K e X*f X) := by
      filter_upwards [hNear] with e he
      let g (X : Tuples (k+1)) := rigidPhysicalKernel K e X*f X
      rw [←hVol.integral_comp' g]
      apply integral_congr_ae
      exact Eventually.of_forall fun X => by
        have eT : timeGaps (Q X)=timeGaps X := (rigidSpaceApply_gaps R hR X).1
        have eS : spaceGaps (Q X)=fun j=>rigidSpaceAction R (spaceGaps X j) :=
          (rigidSpaceApply_gaps R hR X).2
        have hZ : (fun i=> (e:ℂ)-I*timeGaps X i)∈positiveProductTube k := by
          intro i
          simp [timeGaps,Complex.mul_re,he]
        have eK := actual_time_tube_spatialRotation h K hTrace R hdet hR (spaceGaps X) hZ
        change rigidPhysicalKernel K e X * rotateTest (k+1) R f X=
          rigidPhysicalKernel K e (Q X)*f (Q X)
        rw [rotateTest_apply]
        unfold rigidPhysicalKernel
        rw [eT,eS,eK]
        exact congrArg (fun y => K.eval k (fun i => (e:ℂ)-I*timeGaps X i) (spaceGaps X)*f y) (funext (hQ X)).symm
    exact tendsto_nhds_unique
      (((hW k (rotateTest (k+1) R f)).comp (rigid_constantCutoff_tendsto k)).congr' he)
      ((hW k f).comp (rigid_constantCutoff_tendsto k))

#print axioms actual_absolute_Wick_spatialRotation

end OSWActualRealRotation
