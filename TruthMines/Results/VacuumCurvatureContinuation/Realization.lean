module

public import TruthMines.Results.VacuumCurvatureContinuation.Compatibility
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Covariant derivatives of vectors given by the corrected frame coefficients -/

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
namespace Frame

def realize (E : Tetrad) (w : V → Col) (p : V) := legs E p (w p)

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V} {w : V → Col}

theorem Data.realize_smooth (h : Data g E R Λ) (hp : p ∈ cone R) (hw : ContDiffAt ℝ 1 w p) :
    ContDiffAt ℝ 1 (realize E w) p :=
  ((h.legs_smooth hp).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).clm_apply hw

theorem as_vec (g : Tensor) (hw : DifferentiableAt ℝ w p) (μ : Idx) :
    covDerivVec4 g w p μ = fderiv ℝ w p (d μ) + symbol g p (d μ) (w p) := by
  ext i
  rw [Pi.add_apply,symbol_apply,← index_deriv hw]
  rfl

theorem Data.realize_rate (h : Data g E R Λ) (hp : p ∈ cone R) (hw : ContDiffAt ℝ 1 w p)
    (μ : Idx) :
    covDerivVec4 g (realize E w) p μ = legs E p (rate (gauge g E) w p (d μ)) := by
  rw [as_vec _ ((h.realize_smooth hp hw).differentiableAt one_ne_zero)]
  have ht := DFunLike.congr_fun (h.transform hp μ) (w p)
  rw [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.comp_apply] at ht
  unfold realize
  rw [apply_deriv ((h.legs_smooth hp).differentiableAt (by simp))
    (hw.differentiableAt one_ne_zero)]
  simp only [Average.rate,Average.action,add_apply,ContinuousLinearMap.flip_apply,
    map_add,ht,add_assoc]

theorem vec_scale {c : V → ℝ} (g : Tensor) (hc : DifferentiableAt ℝ c p)
    (hw : DifferentiableAt ℝ w p) (μ : Idx) :
    covDerivVec4 g (c • w) p μ =
      c p • covDerivVec4 g w p μ + (fderiv ℝ c p (d μ)) • w p := by
  rw [as_vec _ (hc.smul hw),as_vec _ hw,(hc.hasFDerivAt.smul hw.hasFDerivAt).fderiv]
  rw [show (c • w) p = c p • w p by rfl,map_smul,smul_add]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,smul_apply]
  abel

theorem Data.coeff_rate (h : Data g E R Λ) (hp : p ∈ cone R) (hw : ContDiffAt ℝ 1 w p)
    (μ : Idx) :
    pderivE4 μ (fun q => inner g q (realize E w q) (realize E w q)) p =
      2 * eta (w p) (rate (gauge g E) w p (d μ)) := by
  rw [h.inner_deriv hp (h.realize_smooth hp hw),h.realize_rate hp hw,realize,h.isometry hp]

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
