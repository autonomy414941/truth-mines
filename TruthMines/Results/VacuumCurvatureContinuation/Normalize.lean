module

public import TruthMines.Results.VacuumCurvatureContinuation.Timelike
public import TruthMines.Results.VacuumCurvatureContinuation.Realization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Normalizing the compensated vector -/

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

def rad (g : Tensor) (E : Tetrad) (w : V → Col) (p : V) :=
  -inner g p (realize E w p) (realize E w p)

def factor (g : Tensor) (E : Tetrad) (w : V → Col) (p : V) :=
  (Real.sqrt (rad g E w p))⁻¹

def observer (g : Tensor) (E : Tetrad) (w : V → Col) :=
  factor g E w • realize E w

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V} {w : V → Col}

theorem obs_eq (g : Tensor) (E : Tetrad) (w : V → Col) (p : V) :
    observer g E w p = factor g E w p • realize E w p := rfl

theorem Data.safe (h : Data g E R Λ) (hp : p ∈ cone R) (hw : close (w p)) :
    1/2 ≤ rad g E w p := by
  rw [rad,realize,h.isometry hp]
  exact hw.safe

theorem Data.root (h : Data g E R Λ) (hp : p ∈ cone R) (hw : close (w p)) :
    1/2 ≤ Real.sqrt (rad g E w p) :=
  (Real.le_sqrt (by norm_num) (by linarith [h.safe hp hw])).mpr (by linarith [h.safe hp hw])

theorem Data.factor_bound (h : Data g E R Λ) (hp : p ∈ cone R) (hw : close (w p)) :
    factor g E w p ∈ Ioc 0 2 := by
  have he := h.root hp hw
  have hs : 0 < Real.sqrt (rad g E w p) := by linarith
  exact ⟨inv_pos.mpr hs,(inv_le_iff_one_le_mul₀ hs).mpr (by linarith)⟩

theorem Data.normalized (h : Data g E R Λ) (hp : p ∈ cone R) (hw : close (w p)) :
    inner g p (observer g E w p) (observer g E w p) = -1 := by
  rw [obs_eq,inner_scale,inner_right,
    show inner g p (realize E w p) (realize E w p) = -rad g E w p from (neg_neg _).symm,
    factor,← mul_assoc,← sq,inv_pow,Real.sq_sqrt (by linarith [h.safe hp hw]),mul_neg,
    inv_mul_cancel₀ (by linarith [h.safe hp hw])]

theorem Data.tilt (h : Data g E R Λ) (hp : p ∈ cone R) (hw : close (w p)) :
    -inner g p (observer g E w p) (E p 0) ∈ Ioc 0 4 := by
  have hb := h.factor_bound hp hw
  rw [obs_eq,inner_scale,← mul_neg,inner_time,realize,h.inverse hp]
  exact ⟨mul_pos hb.1 (by linarith [hw.time.1]),
    (mul_le_mul hb.2 hw.time.2 (by linarith [hw.time.1]) (by norm_num)).trans (by norm_num)⟩

theorem Data.rad_smooth (h : Data g E R Λ) (hp : p ∈ cone R) (hd : ContDiffAt ℝ 1 w p) :
    ContDiffAt ℝ 1 (rad g E w) p :=
  (h.inner_smooth hp (h.realize_smooth hp hd)).neg

theorem Data.factor_smooth (h : Data g E R Λ) (hp : p ∈ cone R) (hd : ContDiffAt ℝ 1 w p)
    (hw : close (w p)) : ContDiffAt ℝ 1 (factor g E w) p :=
  ((h.rad_smooth hp hd).sqrt (by linarith [h.safe hp hw])).inv
    (by dsimp; linarith [h.root hp hw])

theorem Data.obs_smooth (h : Data g E R Λ) (hp : p ∈ cone R) (hd : ContDiffAt ℝ 1 w p)
    (hw : close (w p)) : ContDiffAt ℝ 1 (observer g E w) p :=
  (h.factor_smooth hp hd hw).smul (h.realize_smooth hp hd)

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
