module

public import TruthMines.Results.VacuumCurvatureContinuation.Cancellation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The new differential converges uniformly in the old parallel frame -/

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

def jac (g : Tensor) (E : Tetrad) (F : V → V) (q : V) :=
  (localize g E (F q)).comp (fderiv ℝ F q)

def slopeCost (Λ M : ℝ) := 2*costX M*(6*M*(2*Λ^2))*((2*Λ^2)*(1+6*M)+2)

namespace Setup

variable {g : Tensor} {E : Tetrad} {R Λ M r d : ℝ} {q : V} (c : Setup g E R Λ M r)

theorem local_patch (d : ℝ) (hq : q ∈ wedge (extent g E r) r)
    {f : Family g E} (hf : f.good (c.seed d q)) :
    c.patch d =ᶠ[𝓝 q] fun p => f.pos (1,c.seed d p) :=
  (Family.local_eq hf).comp_tendsto (c.seed_smooth d hq).continuousAt

theorem patch_smooth (hd : dilation r d) (hq : q ∈ wedge (extent g E r) r) :
    ContDiffAt ℝ ∞ (c.patch d) q := by
  obtain ⟨f,h⟩ := (c.seeds hd hq).2.2
  exact (f.pos_reg.contDiffAt.comp (f := fun v => ((1:ℝ),c.seed d v)) q
    (contDiffAt_const.prodMk (c.seed_smooth d hq))).congr_of_eventuallyEq
      (c.local_patch d hq h.ok)

theorem jac_apply (d : ℝ) (hq : q ∈ wedge (extent g E r) r)
    {f : Family g E} (hf : f.good (c.seed d q)) (i : V) :
    jac g E (c.patch d) q i =
      vec (f.X (label (fderiv ℝ (c.seed d) q i)) (1,c.seed d q)) := by
  have he := c.local_patch d hq hf
  have hh := (f.pos_diff (1,c.seed d q)).hasFDerivAt.comp (f := fun v => (1,c.seed d v)) q
    ((hasFDerivAt_const (1:ℝ) q).prodMk ((c.seed_smooth d hq).differentiableAt
      (by simp)).hasFDerivAt)
  have eq : fderiv ℝ (c.patch d) q i =
      diff (label (fderiv ℝ (c.seed d) q i)) f.pos (1,c.seed d q) :=
    DFunLike.congr_fun ((he.fderiv_eq (𝕜 := ℝ)).trans hh.fderiv) i
  rw [jac,ContinuousLinearMap.comp_apply,eq,he.eq_of_nhds]
  rfl

include c in
theorem slope_positive : 0 < slopeCost Λ M := by
  have hm := c.ctrl.positive
  have hl := c.ctrl.data.positive
  have hh := c.ctrl.bend_pos
  unfold slopeCost costX
  positivity

theorem deviation (hd : dilation r d) (hq : q ∈ wedge (extent g E r) r) :
    ‖jac g E (c.patch d) q - diag d‖ ≤ slopeCost Λ M * (-q 0) := by
  have hm := c.ctrl.positive
  have hl := c.ctrl.data.positive
  have hb := c.ctrl.bend_pos
  have hc : 0 < costX M := by unfold costX; positivity
  obtain ⟨hs,hu,f,hf⟩ := c.seeds hd hq
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
    (mul_nonneg c.slope_positive.le (neg_pos.mpr hq.2.1).le)
  intro i hi
  let j := fderiv ℝ (c.seed d) q i
  have hj : ‖j‖ ≤ (2*Λ^2)*(1+6*M)+2 := (op_le (c.seed_norm hd hq) hi.le).trans_eq (mul_one _)
  have he := (hf.first c.ctrl hu (right_mem_Icc.mpr zero_le_one) j).2
  rw [one_smul,sub_sub,add_comm (shot j),← linear_apply,c.diagonal d hq i] at he
  rw [sub_apply,c.jac_apply d hq hf.ok]
  have h0 := hs.trans (mul_le_mul_of_nonneg_left (c.elapsed (stamp hq))
    (show 0 ≤ 6*M by positivity))
  have hx := he.trans (mul_le_mul (mul_le_mul_of_nonneg_left h0 hc.le) hj
    (norm_nonneg _) (mul_nonneg hc.le ((norm_nonneg _).trans h0)))
  have hww := (vec_le _).trans (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))
  rw [map_sub,vec_flat] at hww
  exact hww.trans_eq (by unfold slopeCost; ring)

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
