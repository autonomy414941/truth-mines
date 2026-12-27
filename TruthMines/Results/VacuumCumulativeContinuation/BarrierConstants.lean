module

public import TruthMines.Results.VacuumCumulativeContinuation.SideDichotomy
public import TruthMines.Results.VacuumCumulativeContinuation.FourthControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Coefficients for a supersolution driven by the zeroth order balance law -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

variable {Λ K : ℝ}

def unitCost (Λ : ℝ) := 128 * Λ^2
def reserve (Λ : ℝ) := (unitCost Λ * quietCost Λ)^2
def tolerance (Λ : ℝ) := 1 + unitCost Λ * (216*Λ^2)
def driveRate (Λ : ℝ) :=
  140*Λ + rateFactor Λ 6 + 6912*Λ^5 + unitCost Λ * directCost Λ

theorem unitCost_nn (Λ : ℝ) : 0 ≤ unitCost Λ := by unfold unitCost;positivity
theorem reserve_nn (Λ : ℝ) : 0 ≤ reserve Λ := sq_nonneg _
theorem tolerance_one (Λ : ℝ) : 1 ≤ tolerance Λ :=
  le_add_of_nonneg_right (mul_nonneg (unitCost_nn _) (by positivity))

theorem drive_bounds (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K) :
    140*Λ ≤ K ∧ rateFactor Λ 6 ≤ K ∧
    6912*Λ^5 + unitCost Λ * directCost Λ ≤ K := by
  have hl : 0 < Λ := by linarith
  have hc := mul_nonneg (unitCost_nn Λ) (directCost_nn hΛ)
  have hr := rateFactor_nn Λ 6
  unfold driveRate at hk
  have h₅ : 0 ≤ Λ^5 := by positivity
  constructor
  · linarith
  constructor <;> linarith

theorem drive_rate (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K) {j : ℕ} (hj : j ≤ 6) :
    rateFactor Λ j ≤ K := by
  refine le_trans ?_ (drive_bounds hΛ hk).2.1
  unfold rateFactor
  gcongr

theorem drive_pos (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K) : 0 < K := by
  linarith only [hΛ,(drive_bounds hΛ hk).1]

private theorem rooted_charge (Λ : ℝ) {D z : ℝ} (hd : 0 ≤ D) (hz : 0 < z) :
    unitCost Λ * quietCost Λ * Real.sqrt D ≤ z⁻¹ + reserve Λ * z * D := by
  apply le_of_mul_le_mul_left _ hz
  let a := unitCost Λ * quietCost Λ
  have h : 0 ≤ (a*z*Real.sqrt D-1)^2 := sq_nonneg _
  have h' : 0 ≤ z*(a*Real.sqrt D) :=
    mul_nonneg hz.le (mul_nonneg (mul_nonneg (unitCost_nn _) (quietCost_nn _)) (Real.sqrt_nonneg _))
  rw [mul_add,mul_inv_cancel₀ hz.ne']
  unfold reserve
  change z*(a*Real.sqrt D) ≤ 1+z*(a^2*z*D)
  linarith only [h,h',congrArg (a^2*z^2*·) (Real.sq_sqrt hd)]

theorem charge_bound (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K) {D z H w w' : ℝ}
    (hd : 0 ≤ D) (hz : 0 < z) (hh : 0 ≤ H) (hw : 0 ≤ w)
    (hs : reserve Λ*z*w ≤ 1/2) (he : w' ≤ 6912*Λ^5*H*w-D) :
    unitCost Λ * (directCost Λ * H + quietCost Λ * Real.sqrt D) ≤
      2*(z⁻¹ + K*H)*(1-reserve Λ*z*w) + (reserve Λ*w - reserve Λ*z*w') := by
  have hk' := drive_pos hΛ hk
  have h₁ := mul_le_mul_of_nonneg_left
    (show 1/2 ≤ 1-reserve Λ*z*w by linarith only [hs])
    (show 0 ≤ 2*(z⁻¹ + K*H) by positivity)
  have hr := reserve_nn Λ
  have hl : 0 < Λ := by linarith
  have h₂ := mul_le_mul_of_nonneg_left he (mul_nonneg hr hz.le)
  have h₃ := mul_le_mul_of_nonneg_left (hs.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    (show 0 ≤ 6912*Λ^5*H by positivity)
  linarith only [h₁,h₂,h₃,mul_nonneg hr hw,rooted_charge Λ hd hz,
    mul_le_mul_of_nonneg_right (drive_bounds hΛ hk).2.2 hh]

end TruthMines.Results.VacuumCumulativeContinuation
