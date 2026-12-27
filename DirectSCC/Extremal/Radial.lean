module

public import DirectSCC.Blueshift.Development
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Regular inward branch and the quadratic receive factor -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Extremal

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow

/-- Carter radial potential at unit stationary energy, zero axial angular
    momentum and a polar turning point at launch. -/
def potential (r B : ℝ) := (r^2+1)^2 - (r-1)^2*B

def speed (r B : ℝ) := Real.sqrt (potential r B)

/-- Ingoing covariant radial component, regular through r = 1. -/
def inward (r B : ℝ) := B / (r^2 + 1 + speed r B)

variable {r B : ℝ}

theorem speed_lower (hr : 0 < r) (hB : B ≤ 1) : r^2 ≤ speed r B := by
  apply Real.le_sqrt_of_sq_le
  unfold potential
  nlinarith [mul_le_mul_of_nonneg_left hB (sq_nonneg (r-1))]

theorem speed_pos (hr : 0 < r) (hB : B ≤ 1) : 0 < speed r B :=
  (sq_pos_of_pos hr).trans_le (speed_lower hr hB)

theorem speed_upper (r : ℝ) (hb : 0 ≤ B) : speed r B ≤ r^2+1 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, sub_le_self _ (by positivity)⟩

theorem bound_inward (hr : 0 < r) (hb : 0 ≤ B) (hB : B ≤ 1) :
    0 ≤ inward r B ∧ (r^2+1)*inward r B ≤ 1 := by
  have h := speed_pos hr hB
  unfold inward
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hB (show 0 ≤ r^2+1 by positivity)]

theorem radial_rate (hr : 0 < r) (hB : B ≤ 1) :
    (r-1)^2 * inward r B - (r^2+1) = -speed r B := by
  have hs := speed_pos hr hB
  have s : speed r B ^ 2 = potential r B :=
    Real.sq_sqrt (le_trans (by positivity : 0 ≤ (r^2)^2)
      (show (r^2)^2 ≤ potential r B by
        unfold potential
        nlinarith [mul_le_mul_of_nonneg_left hB (sq_nonneg (r-1))]))
  unfold potential at s
  unfold inward
  field_simp
  nlinarith

theorem null_energy (hr : 0 < r) (hB : B ≤ 1) :
    (r-1)^2 * (inward r B)^2 - 2*(r^2+1)*inward r B + B = 0 := by
  have h := speed_pos hr hB
  have t : inward r B * (r^2+1+speed r B) = B :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith [congrArg (· * inward r B) (radial_rate hr hB)]

/-- Uniform bounds on positive received radial weight in the outgoing chart. -/
theorem outgoing_pairing (hr : 0 < r) (hr' : r < 1) (hb : 0 ≤ B) (hB : B ≤ 1) :
    1 ≤ 2*(r^2+1)-(1-r)^2*inward r B ∧
      2*(r^2+1)-(1-r)^2*inward r B ≤ 4 := by
  have h := radial_rate hr hB
  constructor
  · nlinarith [speed_lower hr hB, show (1-r)^2*inward r B = (r-1)^2*inward r B by ring]
  · nlinarith [mul_nonneg (sq_nonneg (1-r)) (bound_inward hr hb hB).1]

end TruthMines.Results.StrongCosmicCensorship.Direct.Extremal
