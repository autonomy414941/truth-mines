module

public import TruthMines.Results.VacuumCurvatureContinuation.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bound for the derivative of the normalizing factor -/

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

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V} {w : V → Col}

theorem Data.rad_bound (h : Data g E R Λ) (hp : p ∈ cone R) (hd : ContDiffAt ℝ 1 w p)
    (hw : close (w p)) (μ : Idx) :
    |fderiv ℝ (rad g E w) p (d μ)| ≤ 16 * ‖Average.rate (gauge g E) w p‖ := by
  have hi := h.inner_smooth hp (h.realize_smooth hp hd)
  let L := Average.rate (gauge g E) w p
  have hr : ‖L (d μ)‖ ≤ ‖L‖ := by simpa using L.le_opNorm (d μ)
  unfold rad
  rw [((hi.differentiableAt one_ne_zero).hasFDerivAt.fun_neg).fderiv,neg_apply,abs_neg]
  change |pderivE4 μ (fun q => inner g q (realize E w q) (realize E w q)) p| ≤ _
  rw [h.coeff_rate hp hd,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (eta_bound (w p) (L (d μ))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have he := mul_le_mul hw.norm hr (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  change _ ≤ 16 * ‖L‖
  linarith

theorem inv_sqrt_deriv {x : ℝ} (hx : 1/2 ≤ x) :
    ∃ k : ℝ, |k| ≤ 4 ∧ HasDerivAt (fun z : ℝ => (Real.sqrt z)⁻¹) k x := by
  have hs : 1/2 ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hs' : 0 < Real.sqrt x := by linarith
  have hi := ((Real.hasDerivAt_sqrt (by linarith : x ≠ 0)).inv hs'.ne')
  refine ⟨_,?_,hi⟩
  rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 1/(2*Real.sqrt x)),
    abs_of_pos (sq_pos_of_pos hs'),div_le_iff₀ (sq_pos_of_pos hs'),Real.sq_sqrt (by linarith)]
  exact ((div_le_one (by positivity : 0 < 2 * Real.sqrt x)).mpr (by linarith)).trans (by linarith)

theorem Data.factor_rate (h : Data g E R Λ) (hp : p ∈ cone R) (hd : ContDiffAt ℝ 1 w p)
    (hw : close (w p)) (μ : Idx) :
    |fderiv ℝ (factor g E w) p (d μ)| ≤ 64 * ‖Average.rate (gauge g E) w p‖ := by
  obtain ⟨k,hk,hk'⟩ := inv_sqrt_deriv (h.safe hp hw)
  have hi := hk'.comp_hasFDerivAt p
    ((h.rad_smooth hp hd).differentiableAt one_ne_zero).hasFDerivAt
  change |fderiv ℝ ((fun z => (Real.sqrt z)⁻¹) ∘ rad g E w) p (d μ)| ≤ _
  rw [hi.fderiv,smul_apply,smul_eq_mul]
  exact (bound_mul hk (h.rad_bound hp hd hw μ)).trans_eq (by ring)

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
