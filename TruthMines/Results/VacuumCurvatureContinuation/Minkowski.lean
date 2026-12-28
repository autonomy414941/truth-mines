module

public import TruthMines.Results.VacuumCurvatureContinuation.FirstControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative future cone estimates in Minkowski space -/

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

def mink (x y : V) := eta (flat x) (flat y)

def forward (x : V) := ‖space x‖ ≤ x 0

variable {x y : V} {Λ : ℝ}

theorem mink_inner (x y : V) :
    mink x y = -(x 0 * y 0) + inner ℝ (space x) (space y) := by
  unfold mink
  rw [eta_formula,PiLp.inner_apply,Fin.sum_univ_three]
  simp only [Real.inner_apply,space_apply']
  change -(x 0 * y 0) + x 1*y 1 + x 2*y 2 + x 3*y 3 =
    -(x 0*y 0) + (x 1*y 1 + x 2*y 2 + x 3*y 3)
  ring

theorem mink_sq (x : V) :
    mink x x = ‖space x‖^2 - x 0^2 := by
  rw [mink_inner,real_inner_self_eq_norm_sq]
  ring

theorem forward.time (h : forward x) : 0 ≤ x 0 := (norm_nonneg _).trans h

theorem forward.nonpos (h : forward x) : mink x x ≤ 0 := by
  rw [mink_sq]
  exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)

theorem unit_gap (hy : mink y y = -1) (ht : y 0 ∈ Icc 1 Λ) :
    (2*Λ)⁻¹ ≤ y 0 - ‖space y‖ := by
  have hp := zero_lt_one.trans_le ht.1
  have hΛ := hp.trans_le ht.2
  rw [mink_sq] at hy
  have hs : ‖space y‖ ≤ y 0 := le_of_sq_le_sq (by linarith) hp.le
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have he : y 0 + ‖space y‖ ≤ 2*Λ := by linarith [ht.2]
  linarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hs)]

theorem forward.pair (hx : forward x) (hy : mink y y = -1) (ht : y 0 ∈ Icc 1 Λ) :
    (2*Λ)⁻¹ * x 0 ≤ -mink x y := by
  have he := real_inner_le_norm (space x) (space y)
  rw [mink_inner]
  linarith [mul_le_mul_of_nonneg_right (unit_gap hy ht) hx.time,
    mul_le_mul_of_nonneg_right (show ‖space x‖ ≤ x 0 from hx) (norm_nonneg (space y))]

theorem nonzero_forward (hx : mink x x ≤ 0) (hy : mink y y = -1)
    (ht : y 0 ∈ Icc 1 Λ) (hxy : 0 < -mink x y) :
    0 < x 0 ∧ forward x := by
  rw [mink_sq] at hx
  have hx₀ : 0 < x 0 := by
    by_contra! hn
    have h : forward (-x) := by
      change ‖spatialMap (-x)‖ ≤ _
      rw [map_neg,norm_neg,spatialMap_apply]
      exact le_of_sq_le_sq (by simp; linarith) (by simp; linarith)
    have ha := h.pair hy ht
    rw [mink_inner] at ha hxy
    rw [← spatialMap_apply,map_neg,spatialMap_apply,inner_neg_left] at ha
    have hl := zero_lt_one.trans_le (ht.1.trans ht.2)
    have he := (mul_nonneg (inv_pos.mpr (by positivity : 0 < 2*Λ)).le h.time).trans ha
    rw [show (-x) 0 = -x 0 from rfl] at he
    linarith
  exact ⟨hx₀,le_of_sq_le_sq (by linarith) hx₀.le⟩

theorem forward.paired_above (hx : forward x) (hy : mink y y = -1) (ht : y 0 ∈ Icc 1 Λ) :
    -mink x y ≤ 2*Λ*x 0 := by
  have hy₀ := zero_lt_one.trans_le ht.1
  have hs : ‖space y‖ ≤ y 0 := by
    rw [mink_sq] at hy
    exact le_of_sq_le_sq (by linarith) hy₀.le
  have hm := real_inner_le_norm (space x) (-space y)
  rw [inner_neg_right,norm_neg] at hm
  rw [mink_inner]
  linarith [mul_le_mul (show ‖space x‖ ≤ x 0 from hx) hs (norm_nonneg _) hx.time,
    mul_le_mul_of_nonneg_left ht.2 hx.time]

theorem clock_lower (hl : 0 < Λ) (hx : mink x x ≤ 0) (hy : mink y y = -1)
    (ht : y 0 ∈ Icc 1 Λ) (he : Λ⁻¹ ≤ -mink x y) :
    forward x ∧ (2*Λ^2)⁻¹ ≤ x 0 := by
  have hf := (nonzero_forward hx hy ht ((inv_pos.mpr hl).trans_le he)).2
  have hm := he.trans (hf.paired_above hy ht)
  refine ⟨hf,?_⟩
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  rw [inv_le_iff_one_le_mul₀ hl] at hm
  linarith

theorem clock_positive {a : ℝ} (ha : 0 < a) : 0 < 2*a^2 := by positivity

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
