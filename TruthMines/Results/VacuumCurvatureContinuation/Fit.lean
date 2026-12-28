module

public import TruthMines.Results.VacuumCurvatureContinuation.NormalizerRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The normalized observer and the parallel observer in the same norm -/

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

structure Fit (g : Tensor) (E : Tetrad) (p : V) (u : V → Col) (z : ℝ) : Prop where
  smooth : ContDiffAt ℝ 1 u p
  unit : inner g p (u p) (u p) = -1
  tilt : -inner g p (u p) (E p 0) ∈ Ioc 0 4
  value : ‖project g E p (u p)‖ ≤ 4
  deriv : ∀ μ, ‖project g E p (covDerivVec4 g u p μ)‖ ≤ z

def ref (E : Tetrad) (p : V) := E p 0

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V} {w u : V → Col} {z : ℝ}

theorem Fit.nonneg (f : Fit g E p u z) : 0 ≤ z := (norm_nonneg _).trans (f.deriv 0)

theorem Data.fit (h : Data g E R Λ) (hp : p ∈ cone R) (hd : ContDiffAt ℝ 1 w p)
    (hw : close (w p)) :
    Fit g E p (observer g E w) (130 * ‖Average.rate (gauge g E) w p‖) := by
  have he := h.factor_bound hp hw
  refine ⟨h.obs_smooth hp hd hw,h.normalized hp hw,h.tilt hp hw,?_,?_⟩
  · rw [obs_eq,map_smul,realize,h.inverse hp,norm_smul,Real.norm_eq_abs,abs_of_pos he.1]
    exact (mul_le_mul he.2 hw.norm (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  intro μ
  have hc := (h.factor_smooth hp hd hw).differentiableAt one_ne_zero
  have hr := (h.realize_smooth hp hd).differentiableAt one_ne_zero
  rw [observer,vec_scale g hc hr,h.realize_rate hp hd,realize,map_add,map_smul,map_smul,
    h.inverse hp,h.inverse hp]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he.1]
  let L := Average.rate (gauge g E) w p
  have hv : ‖L (d μ)‖ ≤ ‖L‖ := by simpa using L.le_opNorm (d μ)
  have ha := mul_le_mul he.2 hv (norm_nonneg _) (by norm_num)
  have hb := mul_le_mul_of_nonneg_left hw.norm
    (abs_nonneg (fderiv ℝ (factor g E w) p (d μ)))
  have hk := h.factor_rate hp hd hw μ
  unfold L at *
  linarith

theorem Data.reference (h : Data g E R Λ) (hp : p ∈ cone R) :
    Fit g E p (ref E) (magnitude (gauge g E) p) := by
  have hi : ref E = realize E (fun _ => e 0) := funext fun q => (legs_e E q 0).symm
  have hu : inner g p (ref E p) (E p 0) = -1 := h.unit hp
  refine ⟨?_,h.unit hp,?_,?_,?_⟩
  · rw [hi]
    exact h.realize_smooth hp contDiffAt_const
  · rw [hu]
    norm_num
  · rw [hi,realize,h.inverse hp,e_len]
    norm_num
  intro μ
  rw [hi,h.realize_rate hp contDiffAt_const,h.inverse hp,Average.rate,
    (hasFDerivAt_const _ _).fderiv,zero_add,Average.action,ContinuousLinearMap.flip_apply]
  have he := ((gauge g E p (d μ)).le_opNorm (e 0)).trans
    (mul_le_mul_of_nonneg_right ((gauge g E p).le_opNorm _) (norm_nonneg _))
  simpa [Average.magnitude] using he

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
