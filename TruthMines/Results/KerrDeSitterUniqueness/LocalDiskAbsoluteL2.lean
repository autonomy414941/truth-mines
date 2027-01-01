/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskVanishingGradient
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientMoments
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
import Mathlib.Tactic

/-! # Actual absolute L² bound on a local disk

The previously verified mean-subtracted moment estimate and the
absolute L¹ bound on the same local field give a uniform absolute
L² bound without changing the field or the physical measure. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def diskAbsoluteL2Constant (c:Plane)(R M:ℝ):ℝ:=
  2*(diskMomentConstant R*Real.sqrt 2*Real.sqrt M)^2+
    volume.real (ball c R)*(2*(M/volume.real (ball c R))^2)

theorem diskAbsoluteL2Constant_nonneg (c:Plane)(R M:ℝ):0≤diskAbsoluteL2Constant c R M:=by
  unfold diskAbsoluteL2Constant
  positivity

theorem diskAbsoluteL2Constant_eq_zero_center (c:Plane){R M:ℝ}(hR:0≤R):
    diskAbsoluteL2Constant c R M=diskAbsoluteL2Constant 0 R M:=by
  unfold diskAbsoluteL2Constant
  rw [plane_ball_real_volume c hR,plane_ball_real_volume (0:Plane) hR]

theorem disk_absolute_L2_bound {u:Plane→ℝ}(c:Plane){R M:ℝ}
    (hR:0<R)(_hM:0≤M)(hu:ContDiffOn ℝ ∞ u (ball c (4*R)))
    (hi:IntegrableOn (fun z=>|u z|) (ball c (3*R)))
    (hmass:(∫ z in ball c (3*R),|u z|)≤M)
    (hgrad:(∫ z in ball c (3*R),gradSq u z)≤M):
    IntegrableOn (fun z=>u z^2) (ball c R) ∧
      (∫ z in ball c R,u z^2)≤diskAbsoluteL2Constant c R M:=by
  let m:=diskMean u c R
  have hc:ContinuousOn u (closedBall c R):=hu.continuousOn.mono
    (closedBall_subset_ball (by linarith))
  have i0:IntegrableOn (fun z=>u z^2) (ball c R):=
    ((hc.pow 2).integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have i1:IntegrableOn (fun z=>|u z-m|^2) (ball c R):=
    (((hc.sub continuousOn_const).abs.pow 2).integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hmassR:(∫ z in ball c R,|u z|)≤M:=
    (setIntegral_mono_set hi (Eventually.of_forall fun _=>abs_nonneg _)
      (Filter.Eventually.of_forall (ball_subset_ball (by linarith)))).trans hmass
  have hm:=diskMean_abs_le_mass c hR hmassR
  have hg:diskDirichletEnergy u c R≤M:=(diskDirichletEnergy_eq_gradSq u c R).symm ▸ hgrad
  have H:=diskMean_local_moment_le hR (by linarith:3*R<4*R) c hu (k:=2) (by norm_num)
  have hC:0≤diskMomentConstant R:=by
    have hS:=surfaceMass_pos
    unfold diskMomentConstant
    positivity
  have hmom:(∫ z in ball c R,|u z-m|^2)≤(diskMomentConstant R*Real.sqrt 2*Real.sqrt M)^2:=
    H.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) (by positivity)) 2)
  have hm2:m^2≤(M/volume.real (ball c R))^2:=by
    rw [←sq_abs m]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have i2:IntegrableOn (fun _ : Plane=>2*m^2) (ball c R):=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hb:(∫ z in ball c R,u z^2)≤∫ z in ball c R,2*|u z-m|^2+2*m^2:=by
    apply setIntegral_mono_on i0 ((i1.const_mul 2).add i2) measurableSet_ball
    intro z hz
    change u z^2≤2*|u z-m|^2+2*m^2
    rw [sq_abs]
    nlinarith [sq_nonneg (u z-2*m)]
  refine ⟨i0,hb.trans ?_⟩
  rw [integral_add (i1.const_mul 2) i2,integral_const_mul,integral_const]
  simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  unfold diskAbsoluteL2Constant
  exact add_le_add (mul_le_mul_of_nonneg_left hmom (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm2 (by norm_num)) (by positivity))

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
