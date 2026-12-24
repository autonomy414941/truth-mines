module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.PlaneFlows
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.BoundaryTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Euclidean Ward identities on the real chronological chart

Only the rotation axiom off the collision diagonals is required here.
In particular the statement is insensitive to the choice of extension
of the Euclidean distributions to the diagonals.
-/

public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap InnerProductSpace Interval

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open Schwinger

local notation "S3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => Euclidean4

/-- Compatibility of the joint time tube with the Euclidean distribution
family: genuine off-diagonal rotation invariance and the integral
representation on the strict real chronological region. -/
structure EuclideanTrace (F : TimeTubeFamily) (S : Family PUnit) : Prop where
  rotations : ∀ n (R : E4≃ₗᵢ[ℝ]E4), R.toLinearEquiv.toLinearMap.det=1 →
    ∀ f : Test n, IsCompact (tsupport (f:AbsoluteTuple n→ℂ)) →
      (∀ x ∈ tsupport (f:AbsoluteTuple n→ℂ), Function.Injective x) →
      S n (fun _=>PUnit.unit) (rotateTest n R f)=S n (fun _=>PUnit.unit) f
  chronological : ∀ k (f : Test (k+1)), IsCompact (tsupport (f:AbsoluteTuple (k+1)→ℂ)) →
    (∀ x ∈ tsupport (f:AbsoluteTuple (k+1)→ℂ), timeGaps x∈positiveProductTube k) →
    S (k+1) (fun _=>PUnit.unit) f=
      ∫ x, F.eval k (timeGaps x) (spaceGaps x)*f x

-- The actual constant Schwinger density gives a nonzero, compatible
-- Euclidean trace of the constant analytic tube.
example : ∃ (F : TimeTubeFamily) (S : Family PUnit), EuclideanTrace F S := by
  let F : TimeTubeFamily :=
    { eval := fun _ _ _=>1
      time_hol := fun _ _=>differentiableOn_const _
      joint_cont := fun _=>continuousOn_const
      order := 0
      amplitude := 1
      rate := 0
      amplitude_pos := zero_lt_one
      rate_nonneg := le_rfl
      bound := by intro k z hz x; simp }
  letI (n : ℕ) : (volume : Measure (AbsoluteTuple n)).IsAddHaarMeasure :=
    absolute_volume_haar n
  let S : Family PUnit := fun n _=>(volume : Measure (AbsoluteTuple n)).toTemperedDistribution
  refine ⟨F,S,⟨?_,?_⟩⟩
  · intro n R _ f _ _
    change (volume : Measure (AbsoluteTuple n)).toTemperedDistribution (rotateTest n R f)=
      (volume : Measure (AbsoluteTuple n)).toTemperedDistribution f
    rw [Measure.toTemperedDistribution_apply (μ:=(volume:Measure (AbsoluteTuple n))) (rotateTest n R f),
      Measure.toTemperedDistribution_apply (μ:=(volume:Measure (AbsoluteTuple n))) f]
    let A := ContinuousLinearEquiv.piCongrRight fun _ : Fin n=>R.toContinuousLinearEquiv
    have hA : MeasurePreserving A :=
      volume_preserving_pi (fun _ : Fin n=>R.measurePreserving)
    exact hA.integral_comp A.toHomeomorph.toMeasurableEquiv.measurableEmbedding (f:AbsoluteTuple n→ℂ)
  · intro k f _ _
    change (volume : Measure (AbsoluteTuple (k+1))).toTemperedDistribution f=_
    rw [Measure.toTemperedDistribution_apply (μ:=(volume:Measure (AbsoluteTuple (k+1)))) f]
    simp [F]

/-- Exact Ward equation for every compact collision-free test. -/
theorem euclidean_ward {F : TimeTubeFamily} {S : Family PUnit} (h : EuclideanTrace F S)
    (n : ℕ) (u : S3) (hu : inner ℝ u u=1) (f : Test n)
    (hf : IsCompact (tsupport (f:AbsoluteTuple n→ℂ)))
    (hc : ∀ x ∈ tsupport (f:AbsoluteTuple n→ℂ), Function.Injective x) :
    S n (fun _=>PUnit.unit) (linearFieldTest (slotLinear n (rotationGenerator u)) f)=0 := by
  let T := S n (fun _=>PUnit.unit)
  let g := linearFieldTest (slotLinear n (rotationGenerator u)) f
  have hg : IsCompact (tsupport (g:AbsoluteTuple n→ℂ)) :=
    hf.of_isClosed_subset (isClosed_tsupport _) (linearFieldTest_support _ f)
  have hc' : ∀ x ∈ tsupport (g:AbsoluteTuple n→ℂ), Function.Injective x :=
    fun x hx=>hc x (linearFieldTest_support _ f hx)
  have e (t : ℝ) (b : Test n) :
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rotationOrbit n u t) b=
        rotateTest n (euclideanPlaneRotation u t) b := by
    ext x
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply,rotateTest_apply]
    change b (rotationOrbit n u t x)=b _
    apply congrArg b
    funext i
    exact rotationOrbit_apply n u t x i
  have hw := linear_orbit_pairing T (rotationOrbit n u) (slotLinear n (rotationGenerator u))
    (rotationOrbit_continuous n u hu) (rotationOrbit_zero n u hu)
    (rotationOrbit_deriv n u hu) f 1 zero_le_one
  have hleft : T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rotationOrbit n u 1) f-f)=0 := by
    rw [e,map_sub,h.rotations n _ (euclideanPlaneRotation_det u hu 1) f hf hc,sub_self]
  have hright (t : ℝ) :
      T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rotationOrbit n u t) g)=T g := by
    rw [e,h.rotations n _ (euclideanPlaneRotation_det u hu t) g hg hc']
  have hzero : 0=∫ t in (0:ℝ)..1,T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rotationOrbit n u t) g) :=
    hleft.symm.trans hw
  simpa only [hright,intervalIntegral.integral_const,sub_zero,one_smul] using hzero.symm

private def timeScaleMap (r : ℝ) : E4→L[ℝ]E4 :=
  ContinuousLinearMap.id ℝ E4+(r-1)•(EuclideanSpace.proj 0).smulRight (timeVector 1)

private theorem timeScaleMap_time (r : ℝ) (x : E4) :
    timeScaleMap r x 0=r*x 0 := by
  change x 0+(r-1)*(x 0*(timeVector 1 0))=_
  simp
  ring

private theorem timeScaleMap_space (r : ℝ) (x : E4) (j : Fin 3) :
    timeScaleMap r x j.succ=x j.succ := by
  change x j.succ+(r-1)*(x 0*(timeVector 1 j.succ))=_
  simp [timeVector,EuclideanSpace.single]

private theorem timeScaleMap_inverse (r : ℝ) (hr : r≠0) (x : E4) :
    timeScaleMap r⁻¹ (timeScaleMap r x)=x := by
  ext j
  refine Fin.cases ?_ (fun i=>?_) j
  · rw [timeScaleMap_time,timeScaleMap_time,←mul_assoc,inv_mul_cancel₀ hr,one_mul]
  · rw [timeScaleMap_space,timeScaleMap_space]

private def timeScaleSlot (r : ℝ) (hr : r≠0) : E4≃L[ℝ]E4 :=
  { timeScaleMap r with
    invFun := timeScaleMap r⁻¹
    left_inv := timeScaleMap_inverse r hr
    right_inv := fun x=>by simpa using timeScaleMap_inverse r⁻¹ (inv_ne_zero hr) x
    continuous_toFun := (timeScaleMap r).continuous
    continuous_invFun := (timeScaleMap r⁻¹).continuous }

/-- Real time dilation with spatial variables fixed, diagonally on all
actual slots. Its inverse is genuine time dilation by the reciprocal. -/
def timeScale (n : ℕ) (r : ℝ) (hr : r≠0) : AbsoluteTuple n≃L[ℝ]AbsoluteTuple n :=
  ContinuousLinearEquiv.piCongrRight (fun _=>timeScaleSlot r hr)

theorem timeScale_time (n : ℕ) (r : ℝ) (hr : r≠0) (x : AbsoluteTuple n) (i : Fin n) :
    timeScale n r hr x i 0=r*x i 0 := timeScaleMap_time r (x i)

theorem timeScale_space (n : ℕ) (r : ℝ) (hr : r≠0) (x : AbsoluteTuple n)
    (i : Fin n) (j : Fin 3) :
    timeScale n r hr x i j.succ=x i j.succ := timeScaleMap_space r (x i) j

private theorem timeScale_symm_slot (n : ℕ) (r : ℝ) (hr : r≠0) (x : AbsoluteTuple n)
    (i : Fin n) :
    (timeScale n r hr).symm x i=timeScaleMap r⁻¹ (x i) := rfl

/-- The fixed chronological offset of all time coordinates. -/
def wickOffset (n : ℕ) (d : ℝ) : AbsoluteTuple n :=
  fun i=>((i.val:ℝ)*d)•timeVector 1

/-- The real affine chronological chart. -/
def wickChart (n : ℕ) (d r : ℝ) (hr : r≠0) : AbsoluteTuple n≃ₜAbsoluteTuple n :=
  (timeScale n r hr).toHomeomorph.trans (Homeomorph.addRight (wickOffset n d))

theorem wickChart_time (n : ℕ) (d r : ℝ) (hr : r≠0) (x : AbsoluteTuple n) (i : Fin n) :
    wickChart n d r hr x i 0=(i.val:ℝ)*d+r*x i 0 := by
  change timeScale n r hr x i 0+((i.val:ℝ)*d)*timeVector 1 0=_
  rw [timeScale_time]
  simp [add_comm]

theorem wickChart_space (n : ℕ) (d r : ℝ) (hr : r≠0) (x : AbsoluteTuple n)
    (i : Fin n) (j : Fin 3) :
    wickChart n d r hr x i j.succ=x i j.succ := by
  change timeScale n r hr x i j.succ+((i.val:ℝ)*d)*timeVector 1 j.succ=_
  rw [timeScale_space]
  simp [timeVector,EuclideanSpace.single]

theorem wickChart_timeGaps (k : ℕ) (d r : ℝ) (hr : r≠0) (x : AbsoluteTuple (k+1)) (i : Fin k) :
    timeGaps (wickChart (k+1) d r hr x) i=(d:ℂ)+(r:ℂ)*timeGaps x i := by
  simp only [timeGaps,wickChart_time,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  push_cast
  ring

theorem wickChart_spaceGaps (k : ℕ) (d r : ℝ) (hr : r≠0) (x : AbsoluteTuple (k+1)) :
    spaceGaps (wickChart (k+1) d r hr x)=spaceGaps x := by
  funext i
  ext j
  simp [spaceGaps,wickChart_space]

/-- A time-fixing Euclidean isometry commutes with the full real
affine Wick chart. -/
theorem wickChart_commute_rotation (n : ℕ) (d r : ℝ) (hr : r≠0)
    (R : E4≃ₗᵢ[ℝ]E4) (hR : ∀ x,R x 0=x 0) (x : AbsoluteTuple n) :
    wickChart n d r hr (fun i=>R (x i))=fun i=>R (wickChart n d r hr x i) := by
  have he : R (timeVector 1)=timeVector 1 := by
    apply ext_inner_right ℝ
    intro y
    obtain ⟨z,rfl⟩ := R.surjective y
    rw [R.inner_map_map]
    simp [timeVector,EuclideanSpace.inner_single_left,hR]
  funext i
  change timeScaleMap r (R (x i))+((i.val:ℝ)*d)•timeVector 1=
    R (timeScaleMap r (x i)+((i.val:ℝ)*d)•timeVector 1)
  have hP (y : E4) : timeScaleMap r y=y+(r-1)•((y 0)•timeVector 1) := rfl
  rw [hP,hP,map_add,map_add,map_smul,map_smul,map_smul,hR,he]

/-- Pull a Schwartz function back by the inverse real chart, retaining
its genuine Schwartz topology rather than a pointwise proxy. -/
def wickChartTest (n : ℕ) (d r : ℝ) (hr : r≠0) (f : Test n) : Test n :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (timeScale n r hr).symm f).compSubConstCLM ℂ (wickOffset n d)

theorem wickChartTest_apply (n : ℕ) (d r : ℝ) (hr : r≠0) (f : Test n) (x : AbsoluteTuple n) :
    wickChartTest n d r hr f x=f ((wickChart n d r hr).symm x) := by
  unfold wickChartTest wickChart
  rfl

theorem wickChartTest_support (n : ℕ) (d r : ℝ) (hr : r≠0) (f : Test n) :
    tsupport (wickChartTest n d r hr f:AbsoluteTuple n→ℂ)=
      (wickChart n d r hr).symm ⁻¹' tsupport (f:AbsoluteTuple n→ℂ) := by
  change tsupport ((f:AbsoluteTuple n→ℂ) ∘ (wickChart n d r hr).symm)=_
  rw [tsupport_comp_eq_preimage]

/-- The spatial offset produced by the rotation of the fixed time
offset, with no dependence on the physical coordinates. -/
def wardOffset (n : ℕ) (u : S3) : AbsoluteTuple n :=
  fun i=>(i.val:ℝ)•spacetimePoint 0 u

set_option backward.isDefEq.respectTransparency false in
theorem wickChart_kinetic (n : ℕ) (u : S3) (d r : ℝ) (hr : r≠0) (f : Test n) (x : AbsoluteTuple n) :
    (-r:ℝ) • linearFieldTest (slotLinear n (rotationGenerator u)) (wickChartTest n d r hr f)
      (wickChart n d r hr x)=
    linearFieldTest (slotLinear n (timeFromSpace u)) f x-
      r^2 • linearFieldTest (slotLinear n (spaceFromTime u)) f x-
      (r*d) • LineDeriv.lineDerivOpCLM ℂ (Test n) (wardOffset n u) f x := by
  rw [linearFieldTest_apply]
  have hL := (timeScale n r hr).symm.toContinuousLinearMap.hasFDerivAt.comp
    (wickChart n d r hr x) ((hasFDerivAt_id (wickChart n d r hr x)).sub_const (wickOffset n d))
  have he : (timeScale n r hr).symm (wickChart n d r hr x-wickOffset n d)=x := by
    change (timeScale n r hr).symm (timeScale n r hr x+wickOffset n d-wickOffset n d)=x
    rw [add_sub_cancel_right,ContinuousLinearEquiv.symm_apply_apply]
  rw [ContinuousLinearMap.comp_id] at hL
  have hf := f.differentiableAt.hasFDerivAt (x:=((timeScale n r hr).symm
    (wickChart n d r hr x-wickOffset n d)))
  have hd := (hf.comp (wickChart n d r hr x) hL).fderiv
  change fderiv ℝ (wickChartTest n d r hr f:AbsoluteTuple n→ℂ) (wickChart n d r hr x)=
    (fderiv ℝ (f:AbsoluteTuple n→ℂ) ((timeScale n r hr).symm
      (wickChart n d r hr x-wickOffset n d))).comp (timeScale n r hr).symm.toContinuousLinearMap at hd
  rw [he] at hd
  rw [hd,ContinuousLinearMap.comp_apply]
  simp only [linearFieldTest_apply,LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let D := fderiv ℝ (f:AbsoluteTuple n→ℂ) x
  change (-r:ℝ) • D _ = D _-r^2•D _-(r*d)•D _
  rw [←D.map_smul,←D.map_smul,←D.map_smul,←D.map_sub,←D.map_sub]
  congr 1
  funext i
  ext j
  have hJ (y : E4) : rotationGenerator u y=(y 0)•spacetimePoint 0 u-
      (inner ℝ u (spatialPart y))•timeVector 1 := by
    change spaceFromTime u y-timeFromSpace u y=_
    rw [spaceFromTime_apply,timeFromSpace_apply]
  have hSp : spatialPart (wickChart n d r hr x i)=spatialPart (x i) := by
    ext b
    exact wickChart_space n d r hr x i b
  change (-r) * ((timeScale n r hr).symm
      (slotLinear n (rotationGenerator u) (wickChart n d r hr x)) i) j=
    _
  rw [timeScale_symm_slot,slotLinear_apply,hJ,wickChart_time,hSp]
  simp only [Pi.sub_apply,Pi.smul_apply,slotLinear_apply,timeFromSpace_apply,spaceFromTime_apply,
    wardOffset,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  refine Fin.cases ?_ (fun b=>?_) j
  · rw [timeScaleMap_time]
    simp [spacetimePoint]
    field_simp
  · rw [timeScaleMap_space]
    simp [timeVector,EuclideanSpace.single,spacetimePoint]
    ring

attribute [local instance] absolute_volume_haar

/-- A real invertible affine chart preserves the vanishing of an
ordinary Lebesgue integral. -/
theorem wickChart_integral_zero (n : ℕ) (d r : ℝ) (hr : r≠0) (g : AbsoluteTuple n→ℂ)
    (h : ∫ y,g y=0) :
    ∫ x,g (wickChart n d r hr x)=0 := by
  let L := timeScale n r hr
  let c := wickOffset n d
  change ∫ x,g (L x+c)=0
  have e := (integral_map_equiv (μ:=volume) L.toHomeomorph.toMeasurableEquiv (fun y=>g (y+c))).symm
  change (∫ x,g (L x+c))=∫ y,g (y+c) ∂(Measure.map (L:AbsoluteTuple n→AbsoluteTuple n) volume) at e
  rw [e]
  have hMap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (AbsoluteTuple n))
    (L.toLinearEquiv.isUnit_det'.ne_zero)
  change Measure.map (L:AbsoluteTuple n→AbsoluteTuple n) volume= _ at hMap
  change ∫ y,g (y+c) ∂(Measure.map (L:AbsoluteTuple n→AbsoluteTuple n) volume)=0
  rw [hMap,integral_smul_measure,integral_add_right_eq_self,h,smul_zero]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
