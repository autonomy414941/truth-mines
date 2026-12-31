/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.ReferenceSmooth
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compact toroidal shells strictly below the axial value of the level
function, and the inverse reparameterization of those levels. -/

@[expose] public noncomputable section

open Set
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity

/-- The two-dimensional ring axis is the locus of the maximum level value. -/
def ringAxis : Set E := {x | x 3 = 0 ∧ x 4 = 0}

theorem mem_ringAxis_iff (x : E) : x ∈ ringAxis ↔ u2 x = 0 := by
  change (x 3 = 0 ∧ x 4 = 0) ↔ x 3 ^ 2+x 4 ^ 2=0
  constructor
  · rintro ⟨h3,h4⟩
    simp [h3,h4]
  · intro h
    have h3 : x 3 ^ 2 = 0 := by nlinarith [sq_nonneg (x 3),sq_nonneg (x 4)]
    have h4 : x 4 ^ 2 = 0 := by nlinarith [sq_nonneg (x 3),sq_nonneg (x 4)]
    exact ⟨sq_eq_zero_iff.mp h3,sq_eq_zero_iff.mp h4⟩

theorem ringAxis_closed : IsClosed ringAxis :=
  (isClosed_eq (continuous_apply 3) continuous_const).inter
    (isClosed_eq (continuous_apply 4) continuous_const)

theorem ringAxis_subset_exterior {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    ringAxis ⊆ exterior ν := by
  intro x hx
  change 1 < rho ν x
  rw [(rho_eq_inv_iff hν x).mpr ((mem_ringAxis_iff x).mp hx)]
  exact (one_lt_inv₀ hν).mpr hν1

theorem rho_below_axis_iff {ν : ℝ} (hν : 0 < ν) (x : E) :
    rho ν x < ν⁻¹ ↔ x ∉ ringAxis := by
  rw [rho_lt_inv_iff hν, mem_ringAxis_iff]
  exact ⟨fun h => h.ne',fun h => lt_of_le_of_ne (u2_nonneg x) (Ne.symm h)⟩

/-- The level identity in factored form. -/
theorem rho_factored {ν : ℝ} (hν : 0 < ν) (x : E) :
    ((ν * rho ν x)^2) * (u1 x+u2 x+1)^2 =
      (u1 x+u2 x+1)^2 - 4*u2 x := by
  convert rho_level_identity hν x using 1
  ring

/-- A strict gap below the axial level bounds the entire spatial radius;
this bound is independent of the time coordinate. -/
theorem spatial_sum_le_of_rho_le {ν b : ℝ} (hν : 0 < ν) (hb0 : 0 ≤ b)
    (hb : ν*b < 1) {x : E} (hx : rho ν x ≤ b) :
    u1 x+u2 x+1 ≤ 4/(1-(ν*b)^2) := by
  let R := u1 x+u2 x+1
  let d := 1-(ν*b)^2
  have hR : 0 < R := sum_u_add_one_pos x
  have hd : 0 < d := by
    dsimp [d]
    nlinarith [mul_pos (sub_pos.mpr hb) (by positivity : 0 < 1+ν*b)]
  have hs : (ν*rho ν x)^2 ≤ (ν*b)^2 :=
    (sq_le_sq₀ (mul_nonneg hν.le (rho_nonneg hν x)) (mul_nonneg hν.le hb0)).mpr
      (mul_le_mul_of_nonneg_left hx hν.le)
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg R)
  have hf : (ν*rho ν x)^2 * R^2 = R^2-4*u2 x := rho_factored hν x
  have hc : d*R^2 ≤ 4*u2 x := by
    dsimp [d]
    nlinarith only [hf,hm]
  have hU : u2 x ≤ R := by dsimp [R]; linarith [u1_nonneg x]
  have hbound : d*R^2 ≤ 4*R := hc.trans (mul_le_mul_of_nonneg_left hU (by norm_num))
  have hlast : d*R ≤ 4 := by
    apply (mul_le_mul_iff_of_pos_right hR).mp
    convert hbound using 1
    ring
  change R ≤ 4/d
  apply (le_div_iff₀ hd).mpr
  nlinarith only [hlast]

/-- The actual time-zero closed shell with level below the ring axis is
compact, unlike the full outer region of level at least the outer cutoff. -/
theorem timeZero_shell_compact {ν a b : ℝ} (hν : 0 < ν) (hb0 : 0 ≤ b)
    (hb : ν*b < 1) : IsCompact {x : E | x 0=0 ∧ a≤rho ν x ∧ rho ν x≤b} := by
  have hclosed : IsClosed {x : E | x 0=0 ∧ a≤rho ν x ∧ rho ν x≤b} :=
    (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_le continuous_const (continuous_rho hν)).inter
        (isClosed_le (continuous_rho hν) continuous_const))
  let d := 1-(ν*b)^2
  have hd : 0 < d := by
    dsimp [d]
    nlinarith [mul_pos (sub_pos.mpr hb) (by positivity : 0 < 1+ν*b)]
  let R := Real.sqrt (4/d)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  apply (isCompact_closedBall (0 : E) R).of_isClosed_subset hclosed
  intro x hx
  change x 0=0 ∧ a≤rho ν x ∧ rho ν x≤b at hx
  have hsum := spatial_sum_le_of_rho_le hν hb0 hb hx.2.2
  change u1 x+u2 x+1 ≤ 4/d at hsum
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro i
  rw [Real.norm_eq_abs]
  have hR2 : R^2=4/d := Real.sq_sqrt (div_nonneg (by norm_num) hd.le)
  apply (sq_le_sq₀ (abs_nonneg _) hR).mp
  rw [sq_abs,hR2]
  fin_cases i
  · change x 0^2 ≤ 4/d
    rw [hx.1,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  · change x 1^2 ≤ 4/d
    unfold u1 u2 at hsum
    nlinarith only [hsum,sq_nonneg (x 2),sq_nonneg (x 3),sq_nonneg (x 4)]
  · change x 2^2 ≤ 4/d
    unfold u1 u2 at hsum
    nlinarith only [hsum,sq_nonneg (x 1),sq_nonneg (x 3),sq_nonneg (x 4)]
  · change x 3^2 ≤ 4/d
    unfold u1 u2 at hsum
    nlinarith only [hsum,sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 4)]
  · change x 4^2 ≤ 4/d
    unfold u1 u2 at hsum
    nlinarith only [hsum,sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]

/-- The reparameterization of the toroidal levels strictly below the
axis, normalized to one at the horizon. -/
def toroidalRadius (ν : ℝ) (x : E) : ℝ :=
  (1-ν)/(1-ν*rho ν x)

theorem toroidalRadius_horizon {ν : ℝ} (hν1 : ν < 1) {x : E}
    (hx : rho ν x=1) : toroidalRadius ν x=1 := by
  rw [toroidalRadius,hx,mul_one,div_self (sub_pos.mpr hν1).ne']

theorem toroidalRadius_den_pos {ν : ℝ} (hν : 0 < ν) {x : E}
    (hx : x ∉ ringAxis) : 0 < 1-ν*rho ν x := by
  have h := (rho_below_axis_iff hν x).mpr hx
  have h1 := mul_lt_mul_of_pos_left h hν
  rw [mul_inv_cancel₀ hν.ne'] at h1
  linarith

theorem toroidalRadius_le_iff {ν : ℝ} (hν : 0 < ν)
    {S : ℝ} (hS : 0 < S) {x : E} (hx : x ∉ ringAxis) :
    toroidalRadius ν x ≤ S ↔ rho ν x ≤ (1-(1-ν)/S)/ν := by
  rw [toroidalRadius,div_le_iff₀ (toroidalRadius_den_pos hν hx),le_div_iff₀ hν]
  constructor
  · intro h
    have hd : (1-ν)/S ≤ 1-ν*rho ν x := (div_le_iff₀ hS).mpr (by nlinarith)
    linarith
  · intro h
    have hd : (1-ν)/S ≤ 1-ν*rho ν x := by linarith
    have hd' := (div_le_iff₀ hS).mp hd
    nlinarith

end TruthMines.Results.BlackRingRigidity
