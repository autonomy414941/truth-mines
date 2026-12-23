import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualRealRotationProbe
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
open Set Filter Complex MeasureTheory Module Submodule
open scoped Topology SchwartzMap BigOperators RealInnerProductSpace InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWRotatedCut OSWForwardAtlas OSWAbsoluteNormalization

namespace OSWActualRealRotation

def timeAxis : Euclidean4 := EuclideanSpace.single 0 1
def spatialAxis (b : Fin 3) : Euclidean4 := EuclideanSpace.single b.succ 1

private theorem timeAxis_time : timeAxis 0=1 := by simp [timeAxis,EuclideanSpace.single]
private theorem timeAxis_space (b : Fin 3) : timeAxis b.succ=0 := by
  simp [timeAxis,EuclideanSpace.single]
private theorem spatialAxis_time (b : Fin 3) : spatialAxis b 0=0 := by
  simp [spatialAxis,EuclideanSpace.single,Fin.succ_ne_zero]
private theorem spatialAxis_space (b : Fin 3) : spatialAxis b b.succ=1 := by
  simp [spatialAxis,EuclideanSpace.single]

private theorem inner_timeAxis (x : Euclidean4) : inner ℝ timeAxis x=x 0 := by
  simp [timeAxis,EuclideanSpace.inner_single_left]

private theorem inner_spatialAxis (b : Fin 3) (x : Euclidean4) : inner ℝ (spatialAxis b) x=x b.succ := by
  simp [spatialAxis,EuclideanSpace.inner_single_left]

private theorem norm_timeAxis : ‖timeAxis‖=1 := by
  simp [timeAxis,EuclideanSpace.single,PiLp.norm_single]

private def tiltNormal (b : Fin 3) (s : ℝ) : Euclidean4 := timeAxis+(s/2)•spatialAxis b

private theorem tiltNormal_ne_zero (b : Fin 3) (s : ℝ) : tiltNormal b s≠0 := by
  intro ee
  have e := congrArg (fun x : Euclidean4 => x 0) ee
  simpa [tiltNormal,timeAxis_time,spatialAxis_time] using e

private theorem tiltNormal_norm_sq (b : Fin 3) (s : ℝ) : ‖tiltNormal b s‖^2=1+(s/2)^2 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [tiltNormal,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    inner_timeAxis,inner_spatialAxis,timeAxis_time,timeAxis_space,spatialAxis_time,spatialAxis_space]
  ring

private def hyperReflection (v : Euclidean4) : Euclidean4≃ₗᵢ[ℝ]Euclidean4 :=
  ((ℝ∙v)ᗮ).reflection

private theorem hyperReflection_apply (v x : Euclidean4) :
    hyperReflection v x=x-(2*(inner ℝ v x/‖v‖^2))•v := by
  unfold hyperReflection
  rw [reflection_orthogonal_apply,reflection_singleton_apply,neg_sub,mul_smul,two_smul ℕ,two_smul ℝ]
  rfl

/-- A differentiable proper rotation of the chosen genuine Euclidean
time-space plane. The rational Cayley parameter is normalized so the
tangent at zero is the usual rotation generator, with no extra factor. -/
def euclideanPlaneTilt (b : Fin 3) (s : ℝ) : Euclidean4≃ₗᵢ[ℝ]Euclidean4 :=
  (hyperReflection timeAxis).trans (hyperReflection (tiltNormal b s))

theorem euclideanPlaneTilt_det (b : Fin 3) (s : ℝ) :
    LinearMap.det (euclideanPlaneTilt b s).toLinearEquiv.toLinearMap=1 := by
  have he : timeAxis≠0 := by
    intro h
    have e := congrArg (fun v : Euclidean4 => v 0) h
    simpa [timeAxis_time] using e
  have h (v : Euclidean4) (hv : v≠0) : LinearMap.det (hyperReflection v).toLinearMap = -1 := by
    unfold hyperReflection
    rw [det_reflection,orthogonal_orthogonal,finrank_span_singleton hv,pow_one]
  change LinearMap.det ((hyperReflection (tiltNormal b s)).toLinearMap.comp
    (hyperReflection timeAxis).toLinearMap)=1
  rw [LinearMap.det_comp,h _ (tiltNormal_ne_zero b s),h _ he]
  norm_num

theorem euclideanPlaneTilt_zero (b : Fin 3) (x : Euclidean4) : euclideanPlaneTilt b 0 x=x := by
  have e : tiltNormal b 0=timeAxis := by simp [tiltNormal]
  rw [euclideanPlaneTilt,e,hyperReflection,reflection_trans_reflection]
  rfl

private theorem hyperTime_apply (x : Euclidean4) : hyperReflection timeAxis x=x-(2*x 0)•timeAxis := by
  rw [hyperReflection_apply,inner_timeAxis,norm_timeAxis,one_pow,div_one]

private theorem euclideanPlaneTilt_formula (b : Fin 3) (s : ℝ) (x : Euclidean4) :
    euclideanPlaneTilt b s x=hyperReflection timeAxis x-
      (2*((-(x 0)+(s/2)*x b.succ)/(1+(s/2)^2)))•tiltNormal b s := by
  let y := hyperReflection timeAxis x
  have hy0 : y 0=-(x 0) := by
    dsimp only [y]
    rw [hyperTime_apply]
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,timeAxis_time]
    ring
  have hyb : y b.succ=x b.succ := by
    dsimp only [y]
    rw [hyperTime_apply]
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,timeAxis_space,mul_zero,sub_zero]
  change hyperReflection (tiltNormal b s) y=_
  rw [hyperReflection_apply,tiltNormal_norm_sq]
  have hI : inner ℝ (tiltNormal b s) y=-(x 0)+(s/2)*x b.succ := by
    rw [tiltNormal,inner_add_left,real_inner_smul_left,inner_timeAxis,inner_spatialAxis,hy0,hyb]
  rw [hI]

/-- Genuine infinitesimal Euclidean rotation in the physical time
plane, at the identity. The formula is pointwise in the actual
four-dimensional slot, and will be applied diagonally to all slots. -/
theorem euclideanPlaneTilt_hasDerivAt (b : Fin 3) (x : Euclidean4) :
    HasDerivAt (fun s : ℝ => euclideanPlaneTilt b s x)
      (x 0 • spatialAxis b - x b.succ • timeAxis) 0 := by
  let c (s : ℝ) : ℝ := 2*((-(x 0)+(s/2)*x b.succ)/(1+(s/2)^2))
  have ha : HasDerivAt (fun s : ℝ => s/2) (1/2) 0 := (hasDerivAt_id 0).div_const 2
  have hNumer : HasDerivAt (fun s : ℝ => -(x 0)+(s/2)*x b.succ) ((1/2)*x b.succ) 0 := by
    exact (ha.mul_const (x b.succ)).const_add (-(x 0))
  have hDen : HasDerivAt (fun s : ℝ => 1+(s/2)^2) 0 0 := by
    convert (ha.pow 2).const_add (1:ℝ) using 1
    norm_num
  have hC : HasDerivAt c (x b.succ) 0 := by
    convert (hNumer.div hDen (by norm_num : (1:ℝ)+(0/2)^2≠0)).const_mul 2 using 1
    norm_num
    ring
  have hU : HasDerivAt (tiltNormal b) ((1/2:ℝ)•spatialAxis b) 0 := by
    exact (ha.smul_const (spatialAxis b)).const_add timeAxis
  have h0 : tiltNormal b 0=timeAxis := by simp [tiltNormal]
  have hC0 : c 0=-(2*x 0) := by simp [c]
  have hD := (hC.smul hU).const_sub (hyperReflection timeAxis x)
  apply (show HasDerivAt (fun s => hyperReflection timeAxis x-c s•tiltNormal b s)
      (x 0 • spatialAxis b - x b.succ • timeAxis) 0 from by
    convert hD using 1
    rw [hC0,h0,smul_smul]
    have e : -(2*x 0)*(1/2:ℝ)=-(x 0) := by ring
    rw [e,neg_smul]
    abel).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s => euclideanPlaneTilt_formula b s x

#print axioms euclideanPlaneTilt_det
#print axioms euclideanPlaneTilt_hasDerivAt
end OSWActualRealRotation
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWForwardAtlas OSWAbsoluteNormalization
namespace OSWActualRealRotation

def absoluteEuclideanWardDirection {n : ℕ} (b : Fin 3) (X : Tuples n) : Tuples n :=
  fun i=>X i 0 • spatialAxis b-X i b.succ • timeAxis

/-- Euclidean Ward identity for the pointwise canonical distribution
density in the actual open strict-order chart. The derivative is
computed from genuine proper rotations, with the full original slots,
rather than asserting the Wick-rotated identity as an axiom. -/
theorem actual_original_scalar_Euclidean_Ward {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0<n) (b : Fin 3) (X : Tuples n) (hX : StrictMono (fun i=>X i 0)) :
    fderiv ℝ (correctedPhysicalDensity h.analyticInput hn) X (absoluteEuclideanWardDirection b X)=0 := by
  let D := correctedPhysicalDensity h.analyticInput hn
  let c (s : ℝ) : Tuples n := fun i => euclideanPlaneTilt b s (X i)
  have hC0 : c 0=X := funext (fun i => euclideanPlaneTilt_zero b (X i))
  have hD : HasFDerivAt D (fderiv ℝ D X) (c 0) := by
    rw [hC0]
    exact ((correctedPhysicalDensity_analytic h.analyticInput hn) X hX).differentiableAt.hasFDerivAt
  have hPath : HasDerivAt c (absoluteEuclideanWardDirection b X) 0 :=
    hasDerivAt_pi.2 (fun i=>euclideanPlaneTilt_hasDerivAt b (X i))
  have ht : Tendsto c (𝓝 (0:ℝ)) (𝓝 X) := by
    simpa only [hC0] using hPath.continuousAt.tendsto
  let Q := canonicalAbsoluteCoords n
  have hXQ : Q X∈canonicalChronological n := by
    change strictChronological (Q.symm (Q X))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hX
  have hNear := ((Q.continuous.continuousAt (x:=X)).tendsto.comp ht).eventually_mem
    ((canonicalChronological_isOpen n).mem_nhds hXQ)
  have hEnv : (fun s : ℝ => D (c s))=ᶠ[𝓝 (0:ℝ)] (fun _ => D X) := by
    filter_upwards [hNear] with s hs
    have he : StrictMono (fun i=>c s i 0) := by
      change strictChronological (Q.symm (Q (c s))) at hs
      rwa [ContinuousLinearEquiv.symm_apply_apply] at hs
    exact actual_canonical_density_rotation h hn (euclideanPlaneTilt b s)
      (euclideanPlaneTilt_det b s) X hX he
  have hConst : HasDerivAt (fun s : ℝ=> D (c s)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (D X)).congr_of_eventuallyEq hEnv
  exact (hD.comp_hasDerivAt (0:ℝ) hPath).unique hConst

#print axioms actual_original_scalar_Euclidean_Ward
end OSWActualRealRotation
