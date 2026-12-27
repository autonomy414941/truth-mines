module

public import TruthMines.Results.VacuumCurvatureContinuation.Jacobian
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform first derivatives of the spatial columns -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

namespace Setup

variable {g : Tensor} {E : Tetrad} {R Λ M r d T : ℝ} {q : V} (c : Setup g E R Λ M r)

theorem jac_regular (hd : dilation r d) (hq : q ∈ wedge (extent g E r) r) :
    ContDiffAt ℝ ∞ (jac g E (c.patch d)) q := by
  have hc := co_smooth c.ctrl.data (interior_subset (c.patch_at hd hq))
  have he := c.patch_smooth hd hq
  exact (contDiffAt_const.clm_comp (hc.comp q he)).clm_comp
    (he.fderiv_right (m := ∞) (by simp))

theorem spatial_rate (d : ℝ) (hq : q ∈ wedge (extent g E r) r)
    {i : V} (hi : i 0 = 0) {f : Family g E} (hf : f.good (c.seed d q)) :
    (fun v => jac g E (c.patch d) v i) =ᶠ[𝓝 q] fun v =>
      d • vec (f.X (label i) (1,c.seed d v)) := by
  have hcd := (c.seed_smooth d hq).continuousAt
  filter_upwards [(wedge_open _ _).mem_nhds hq,hcd.eventually (Family.good_open hf)] with v hv h
  rw [c.jac_apply d hv h,c.seed_spatial d hv hi,show label (d • i) = d • label i by
    simp [label,Prod.smul_mk]]
  simp only [Family.X,diff,map_smul]

theorem spatial_bound (d : ℝ) (hd : dilation r d) :
    ∃ B : ℝ, 0 < B ∧ ∀ q ∈ wedge (extent g E r) r, ∀ i : V, ‖i‖ ≤ 1 → i 0 = 0 →
      ‖fderiv ℝ (fun v => jac g E (c.patch d) v i) q‖ ≤ B := by
  obtain ⟨A,ha,hA⟩ := mixed c.ctrl
  have hm := c.ctrl.positive
  have hl := c.ctrl.data.positive
  refine ⟨1 + ‖d • vec‖ * (A * (Λ*(1+6*M)+2)),by positivity,?_⟩
  intro q hq i hi hi0
  obtain ⟨_,hu,f,hf⟩ := c.seeds hd hq
  let z := fun u => f.X (label i) ((1:ℝ),u)
  have hx := (Family.X_reg c.ctrl.data (hf.inCone 1 (right_mem_Icc.mpr zero_le_one))
    (label i)).differentiableAt (by simp)
  have hz : DifferentiableAt ℝ z (c.seed d q) :=
    hx.comp (f := fun v => ((1:ℝ),v)) _ (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have h1 := hz.hasFDerivAt.comp _ ((c.seed_smooth d hq).differentiableAt (by simp)).hasFDerivAt
  have hh := (d • vec).hasFDerivAt.comp _ h1
  rw [(c.spatial_rate d hq hi0 hf.ok).fderiv_eq (𝕜 := ℝ)]
  change ‖fderiv ℝ ((d • vec) ∘ (z ∘ c.seed d)) q‖ ≤ _
  rw [hh.fderiv]
  exact ((d • vec).opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left
    (((fderiv ℝ z (c.seed d q)).opNorm_comp_le _).trans (mul_le_mul
      (hA f _ hf hu i hi hi0) (c.seed_norm hd hq) (norm_nonneg _) ha.le))
      (norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
