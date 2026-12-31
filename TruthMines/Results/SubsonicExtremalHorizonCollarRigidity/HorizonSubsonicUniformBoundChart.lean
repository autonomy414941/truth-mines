/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonSubsonicUniformBound
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
# Coordinate transport of the uniform twist estimate

The covector is raised using the actual positive definite angular
metric in the derived normal chart. The inverse spatial differential
then sends it to the true tangent section. Thus the uniform constant
from the intrinsic section estimate works simultaneously in all charts,
including at an axis, and for every cotangent vector.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

/-- Physical section point at the radius-zero projection of a chart point. -/
def chartHorizonPoint (z : E) : E4 := c.coord.symm (proj4 (z-z 1 • e 1))

/-- Actual angular components of a section vector field transported by
 the forward spatial chart differential at its radius-zero point. -/
def chartHorizonAngularVector (V : E4→E4) (z : E) (a : Fin 3) : ℝ :=
  let q := c.chartHorizonPoint z
  fderiv ℝ (c.coord : E4→E4) q (V q) a.succ

lemma chartHorizonPoint_on {z : E} (h0 : z 1=0) :
    c.chartHorizonPoint z=c.coord.symm (proj4 z) := by
  simp [chartHorizonPoint,h0]

lemma chartHorizonPoint_mem {z : E} (hz : z∈c.spacetimeDomain) (h0 : z 1=0) :
    c.chartHorizonPoint z∈S.crossSection := by
  rw [c.chartHorizonPoint_on h0]
  refine ⟨c.inverse_mem_shell hz,?_⟩
  rw [c.inverse_radius hz]
  exact h0

/-- Actual inverse spatial chart differential on a purely angular vector. -/
def chartAngularTangent (z : E) (u : Fin 3→ℝ) : E4 :=
  fderiv ℝ (c.coord.symm : E4→E4) (proj4 z) (Fin.cases 0 u)

lemma chartAngularTangent_tangent {z : E} (hz : z∈c.spacetimeDomain) (h0 : z 1=0)
    (u : Fin 3→ℝ) : dot4 (S.gradR (c.chartHorizonPoint z)) (c.chartAngularTangent z u)=0 := by
  rw [c.chartHorizonPoint_on h0]
  exact c.inverse_fderiv_tangent hz (Fin.cases 0 u)

lemma chartAngularTangent_inverse {z : E} (hz : z∈c.spacetimeDomain) (u : Fin 3→ℝ) :
    fderiv ℝ c.spacetimeInverse z (angularLift u)=embed4 0 (c.chartAngularTangent z u) := by
  rw [c.spacetimeInverse_fderiv hz,angularLift_zero]
  rfl

lemma chart_inverse_forward_diff {y : E4} (hy : y∈c.coord.target) (w : E4) :
    fderiv ℝ (c.coord.symm : E4→E4) y (fderiv ℝ (c.coord : E4→E4) (c.coord.symm y) w)=w := by
  let q := c.coord.symm y
  have hq : q∈c.coord.source := c.coord.map_target hy
  have hF := (c.smooth.contDiffAt (c.coord.open_source.mem_nhds hq)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (c.coord.symm : E4→E4) (c.coord q) := by
    rw [c.coord.right_inv hy]
    exact (c.smooth_inv.contDiffAt (c.coord.open_target.mem_nhds hy)).differentiableAt (by simp)
  have he : (c.coord.symm : E4→E4) ∘ (c.coord : E4→E4)=ᶠ[𝓝 q] id := by
    filter_upwards [c.coord.open_source.mem_nhds hq] with x hx
    exact c.coord.left_inv hx
  have h := (fderiv_comp q hG hF).symm.trans (he.fderiv_eq.trans (fderiv_id (𝕜:=ℝ)))
  have hh := DFunLike.congr_fun h w
  rw [ContinuousLinearMap.comp_apply,c.coord.right_inv hy,ContinuousLinearMap.id_apply] at hh
  exact hh

lemma chartAngularTangent_forward {z : E} (hz : z∈c.spacetimeDomain) (h0 : z 1=0)
    (V : E4→E4) (hV : dot4 (S.gradR (c.chartHorizonPoint z)) (V (c.chartHorizonPoint z))=0) :
    c.chartAngularTangent z (c.chartHorizonAngularVector V z)=V (c.chartHorizonPoint z) := by
  rw [c.chartHorizonPoint_on h0] at hV ⊢
  let y := proj4 z
  let q := c.coord.symm y
  let w := fderiv ℝ (c.coord : E4→E4) q (V q)
  have he : fderiv ℝ (c.coord.symm : E4→E4) y w=V q := c.chart_inverse_forward_diff hz _
  have ht := c.inverse_fderiv_tangent hz w
  rw [he,hV] at ht
  have hvec : Fin.cases (0:ℝ) (c.chartHorizonAngularVector V z)=w := by
    funext i
    refine Fin.cases ?_ (fun a=>?_) i
    · exact ht
    · simp only [Fin.cases_succ,chartHorizonAngularVector,c.chartHorizonPoint_on h0,w,q,y]
  unfold chartAngularTangent
  rw [hvec,he]

lemma chartAngularTangent_form {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω≠0) {z : E}
    (hz : z∈c.spacetimeDomain) (h0 : z 1=0) (u v : Fin 3→ℝ) :
    sectionForm g (c.chartHorizonPoint z) (c.chartAngularTangent z u) (c.chartAngularTangent z v)=
      u ⬝ᵥ (c.angularMetric g z *ᵥ v) := by
  have h := c.metric_form_eq g hz (angularLift u) (angularLift v)
  rw [c.angularMetric_form,c.chartAngularTangent_inverse hz,c.chartAngularTangent_inverse hz] at h
  have hq : c.chartHorizonPoint z∈S.crossSection := c.chartHorizonPoint_mem hz h0
  have hi : c.spacetimeInverse z=embed4 (z 0) (c.chartHorizonPoint z) := by
    rw [c.chartHorizonPoint_on h0]
    rfl
  rw [hi,uniform_horizon_form_time hg hΩ hq (z 0) _ _
    (c.chartAngularTangent_tangent hz h0 u) (c.chartAngularTangent_tangent hz h0 v)] at h
  exact h.symm

lemma chartAngular_raise_cancel {Ω : ℝ} {g : MetricField} (hg : GaussianNullVacuumData4 S Ω g)
    {z : E} (hz : z∈c.spacetimeDomain) (ξ : Fin 3→ℝ) :
    c.angularMetric g z *ᵥ ((c.angularMetric g z)⁻¹ *ᵥ ξ)=ξ := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (c.angularMetric_posDef hg hz).isUnit
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]

/-- A single constant works for all derived charts and all horizon
 cotangent vectors, with the exact angular inverse metric. -/
theorem horizon_subsonic_angular_bound {Ω δ : ℝ} {g : MetricField} {Γ : E4→ℝ} {k : E4→E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ : Ω≠0) :
    ∃ C : ℝ,0≤C ∧ ∀ (c : NormalChart4 S) (z : E), z∈c.spacetimeDomain → z 1=0 →
    ∀ ξ : Fin 3→ℝ,
      (c.chartHorizonAngularVector k z ⬝ᵥ ξ)^2 ≤
        (1-δ/2)*Γ (c.chartHorizonPoint z)*(ξ ⬝ᵥ ((c.angularMetric g z)⁻¹ *ᵥ ξ)) +
          C*(c.chartHorizonAngularVector S.rotGen z ⬝ᵥ ξ)^2 := by
  obtain ⟨C,hC,h⟩ := horizon_subsonic_uniform_bound hg hΩ
  refine ⟨C,hC,?_⟩
  intro c z hz h0 ξ
  let Q := c.angularMetric g z
  let v := Q⁻¹ *ᵥ ξ
  let q := c.chartHorizonPoint z
  let w := c.chartAngularTangent z v
  have hq : q∈S.crossSection := c.chartHorizonPoint_mem hz h0
  have hw : dot4 (S.gradR q) w=0 := c.chartAngularTangent_tangent hz h0 v
  have hraised : Q *ᵥ v=ξ := c.chartAngular_raise_cancel hg.toGaussianNullVacuumData4 hz ξ
  have hv (V : E4→E4) (hV : dot4 (S.gradR q) (V q)=0) :
      sectionForm g q (V q) w=c.chartHorizonAngularVector V z ⬝ᵥ ξ := by
    have he := c.chartAngularTangent_form hg.toGaussianNullVacuumData4 hΩ hz h0 (c.chartHorizonAngularVector V z) v
    rw [c.chartAngularTangent_forward hz h0 V hV] at he
    change sectionForm g q (V q) w=c.chartHorizonAngularVector V z ⬝ᵥ (Q *ᵥ v) at he
    rwa [hraised] at he
  have hww : sectionForm g q w w=ξ ⬝ᵥ (Q⁻¹ *ᵥ ξ) := by
    have he := c.chartAngularTangent_form hg.toGaussianNullVacuumData4 hΩ hz h0 v v
    change sectionForm g q w w=v ⬝ᵥ (Q *ᵥ v) at he
    rw [hraised,dotProduct_comm] at he
    exact he
  have h := h q hq w hw
  rw [hv k (hg.tangent_k q hq.1),hv S.rotGen (uniform_rotGen_tangent S hq.1),hww] at h
  exact h

lemma chartHorizon_project_zero (z : E) : (z-z 1 • e 1) 1=0 := by
  simp [e]

lemma chartHorizonAngularVector_project (V : E4→E4) (z : E) :
    c.chartHorizonAngularVector V (z-z 1 • e 1)=c.chartHorizonAngularVector V z := by
  have he : (z-z 1 • e 1)-(z-z 1 • e 1) 1 • e 1=z-z 1 • e 1 := by
    rw [chartHorizon_project_zero,zero_smul,sub_zero]
  have hp : c.chartHorizonPoint (z-z 1 • e 1)=c.chartHorizonPoint z := by
    unfold chartHorizonPoint
    rw [he]
  funext a
  unfold chartHorizonAngularVector
  rw [hp]

lemma chartHorizonPoint_project (z : E) :
    c.chartHorizonPoint (z-z 1 • e 1)=c.chartHorizonPoint z := by
  unfold chartHorizonPoint
  rw [chartHorizon_project_zero,zero_smul,sub_zero]

/-- The same estimate for the angular coefficient fields extended
 by the literal radius-zero projection on the normal chart. -/
theorem horizon_subsonic_angular_bound_projected {Ω δ : ℝ} {g : MetricField} {Γ : E4→ℝ} {k : E4→E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ : Ω≠0) :
    ∃ C : ℝ,0≤C ∧ ∀ (c : NormalChart4 S) (z : E), z-z 1 • e 1∈c.spacetimeDomain →
    ∀ ξ : Fin 3→ℝ,
      (c.chartHorizonAngularVector k z ⬝ᵥ ξ)^2 ≤
        (1-δ/2)*Γ (c.chartHorizonPoint z)*(ξ ⬝ᵥ ((c.angularMetric g (z-z 1 • e 1))⁻¹ *ᵥ ξ)) +
          C*(c.chartHorizonAngularVector S.rotGen z ⬝ᵥ ξ)^2 := by
  obtain ⟨C,hC,h⟩ := horizon_subsonic_angular_bound hg hΩ
  refine ⟨C,hC,?_⟩
  intro c z hz ξ
  have he := h c (z-z 1 • e 1) hz (chartHorizon_project_zero z) ξ
  rwa [c.chartHorizonAngularVector_project,c.chartHorizonPoint_project,c.chartHorizonAngularVector_project] at he

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
