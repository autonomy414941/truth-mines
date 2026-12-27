module

public import TruthMines.Results.VacuumCurvatureContinuation.Facing
public import TruthMines.Results.VacuumCurvatureContinuation.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strict inward propagation from the side margin -/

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
namespace Radial

def buffer (Λ : ℝ) := ((2*Λ)⁻¹ * (2*Λ^2)⁻¹) * Λ⁻¹
def gap (Λ : ℝ) := buffer Λ * Λ⁻¹

variable {g : Tensor} {E : Tetrad} {R Λ M : ℝ} {p x y : V}

theorem gap_pos (h : 0 < Λ) : 0 < gap Λ := by
  unfold gap buffer
  positivity

theorem Facing.light (b : Facing g E R Λ) (h : Data g E R Λ) (hp : p ∈ cone R)
    (hx : forward x) (ht : (2*Λ^2)⁻¹ ≤ x 0) :
    buffer Λ ≤ realize E p x 0 := by
  have hl := h.positive
  have he := hx.pair (b.unit _ hp) (b.time _ hp)
  have hr := b.reading p hp (realize E p x)
  rw [local_realize h hp] at hr
  have h1 := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2*Λ)⁻¹)).trans
    (he.trans_eq hr)
  have h2 : 0 < lapse (g p) := (inv_pos.mpr hl).trans_le (b.bounds p hp).1
  have h3 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h1) h2.le
  rw [buffer,mul_inv_le_iff₀ hl,mul_comm (realize E p x 0) Λ]
  exact h1.trans (mul_le_mul_of_nonneg_right (b.bounds p hp).2 h3.le)

theorem Facing.wall (b : Facing g E R Λ) (h : Data g E R Λ) (hp : p ∈ cone R)
    (hx : forward x) (ht : (2*Λ^2)⁻¹ ≤ x 0) (hw : ‖space p‖ = -p 0) :
    gap Λ ≤ realize E p x 0 + inner ℝ (probe (space p)) (space (realize E p x)) := by
  have hl := h.positive
  have hc : Frame.inner g p (flat (realize E p x)) (flat (realize E p x)) ≤ 0 := by
    rw [← local_mink h hp,local_realize h hp]
    exact hx.nonpos
  have hy := b.light h hp hx ht
  have hf := b.clear.2 _ hp hw _ (lt_of_lt_of_le (by unfold buffer; positivity) hy) hc
  exact (mul_le_mul_of_nonneg_right hy (inv_pos.mpr hl).le).trans
    ((mul_comm _ _).le.trans hf)

def inward (p y : V) :=
  0 < y 0 ∧ (‖space p‖ = -p 0 → 0 < y 0 + inner ℝ (probe (space p)) (space y))

theorem Facing.inward (b : Facing g E R Λ) (h : Data g E R Λ) (hp : p ∈ cone R)
    (hx : forward x) (ht : (2*Λ^2)⁻¹ ≤ x 0) (he : ‖y - realize E p x‖ ≤ gap Λ / 4) :
    Radial.inward p y := by
  have hl := h.positive
  have hd := (time_le _).trans he
  change |y 0 - realize E p x 0| ≤ gap Λ / 4 at hd
  have hu := gap_pos hl
  constructor
  · have h1 : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.larg])
    have h2 : gap Λ ≤ buffer Λ :=
      mul_le_of_le_one_right (by unfold buffer; positivity) h1
    linarith [(abs_le.mp hd).1,b.light h hp hx ht]
  intro hw
  have hs := (space_le _).trans he
  rw [← spatialMap_apply,map_sub,spatialMap_apply,spatialMap_apply] at hs
  have hk := (probe_test (space p) (space (realize E p x) - space y)).trans
    ((norm_sub_rev _ _).le.trans hs)
  rw [inner_sub_right] at hk
  linarith [(abs_le.mp hd).1,b.wall h hp hx ht hw]

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
