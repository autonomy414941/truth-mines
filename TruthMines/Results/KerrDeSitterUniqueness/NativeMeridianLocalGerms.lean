/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistNoAlternating
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistCriticalJets
import Mathlib.Tactic

/-! # Signed meridian and the actual lifted three-dimensional twist germ -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def meridianEmbed (z:E₂):E₃:=WithLp.toLp 2 ![z 0,0,z 1]

theorem meridianEmbed_zero (z:E₂):meridianEmbed z 0=z 0:=rfl
theorem meridianEmbed_one (z:E₂):meridianEmbed z 1=0:=rfl
theorem meridianEmbed_two (z:E₂):meridianEmbed z 2=z 1:=rfl

theorem meridianEmbed_radialNorm (z:E₂):‖radialProj (meridianEmbed z)‖=|z 0|:=by
  have H:=radialNorm_sq (meridianEmbed z)
  rw [meridianEmbed_zero,meridianEmbed_one,zero_pow (by decide : 2≠0),add_zero] at H
  nlinarith [norm_nonneg (radialProj (meridianEmbed z)),abs_nonneg (z 0),sq_abs (z 0)]

theorem meridianEmbed_axis_translate (y:ℝ)(z:E₂):
    meridianEmbed (meridianVector2 0 y+z)=axisVector3 y+meridianEmbed z:=by
  ext i
  fin_cases i <;> simp [meridianEmbed,meridianVector2,axisVector3]

theorem meridianEmbed_smul (r:ℝ)(z:E₂):
    meridianEmbed (r•z)=r•meridianEmbed z:=by
  ext i
  fin_cases i <;> simp [meridianEmbed]

theorem horizonTwist3_meridian (S:Space)(Q:GlobalTwist S)(right:Bool)(z:E₂):
    horizonTwist3 S Q right (meridianEmbed z)=meridianTwist S Q right z:=by
  change horizonTwist S Q right (‖radialProj (meridianEmbed z)‖,meridianEmbed z 2)=
    horizonTwist S Q right (z 0,z 1)
  rw [meridianEmbed_radialNorm,meridianEmbed_two]
  rcases le_or_gt 0 (z 0) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    exact horizonTwist_even S Q right _ _

theorem horizonTwist3_meridian_translate (S:Space)(Q:GlobalTwist S)(right:Bool)
    (y r:ℝ)(v:E₂):
    horizonTwist3 S Q right (axisVector3 y+r•meridianEmbed v)=
      meridianTwist S Q right (meridianVector2 0 y+r•v):=by
  rw [←meridianEmbed_smul,←meridianEmbed_axis_translate,horizonTwist3_meridian]

theorem meridianStrip_small_ball (S:Space)(doubled:Bool)(p:E₂)
    (h0:(if doubled then -(S.μ*Real.pi) else 0)<p 0)
    (h1:p 0<S.μ*Real.pi)(h2:0<p 1)(h3:p 1<Real.pi):
    ∃ε>0,∀v:E₂,‖v‖≤ε→p+v∈meridianStrip S doubled:=by
  let ε:=min (min (p 0-(if doubled then -(S.μ*Real.pi) else 0)) (S.μ*Real.pi-p 0))
    (min (p 1) (Real.pi-p 1))
  have e:0<ε:=lt_min (lt_min (sub_pos.mpr h0) (sub_pos.mpr h1)) (lt_min h2 (sub_pos.mpr h3))
  refine ⟨ε,e,?_⟩
  intro v hv
  have B (i:Fin 2):|v i|≤ε:=by
    exact (show ‖v i‖≤‖v‖ from PiLp.norm_apply_le v i).trans hv
  have E0:ε≤p 0-(if doubled then -(S.μ*Real.pi) else 0):=(min_le_left _ _).trans (min_le_left _ _)
  have E1:ε≤S.μ*Real.pi-p 0:=(min_le_left _ _).trans (min_le_right _ _)
  have E2:ε≤p 1:=(min_le_right _ _).trans (min_le_left _ _)
  have E3:ε≤Real.pi-p 1:=(min_le_right _ _).trans (min_le_right _ _)
  change (p+v) 0∈Icc (if doubled then -(S.μ*Real.pi) else 0) (S.μ*Real.pi)∧
    (p+v) 1∈Icc (0:ℝ) Real.pi
  simp only [PiLp.add_apply,mem_Icc]
  exact ⟨⟨by linarith [(abs_le.mp (B 0)).1],by linarith [(abs_le.mp (B 0)).2]⟩,
    ⟨by linarith [(abs_le.mp (B 1)).1],by linarith [(abs_le.mp (B 1)).2]⟩⟩

theorem interiorMeridian_small_ball (S:Space){z:E₂}(hz:z∈interiorDomain2 S):
    ∃ε>0,∀v:E₂,‖v‖≤ε→z+v∈meridianStrip S false:=by
  have H:euclideanPlane z∈Ioo 0 (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi:=hz
  exact meridianStrip_small_ball S false z H.1.1 H.1.2 H.2.1 H.2.2

theorem horizonMeridian_small_ball (S:Space){y:ℝ}(hy:y∈Ioo (0:ℝ) Real.pi):
    ∃ε>0,∀v:E₂,‖v‖≤ε→meridianVector2 0 y+v∈meridianStrip S true:=by
  exact meridianStrip_small_ball S true (meridianVector2 0 y)
    (neg_lt_zero.mpr (mul_pos S.μ_pos Real.pi_pos)) (mul_pos S.μ_pos Real.pi_pos) hy.1 hy.2

theorem nativeInteriorMeridian_signPaths (S:Space)(Q:GlobalTwist S)(hJ:Q.J≠0)
    {z:E₂}(hz:z∈interiorDomain2 S):
    IsPathConnected (meridianStrip S false∩{v|interiorTwist2 S Q z < interiorTwist2 S Q v})∧
      IsPathConnected (meridianStrip S false∩{v|interiorTwist2 S Q v < interiorTwist2 S Q z}):=by
  have H:euclideanPlane z∈Ioo 0 (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi:=hz
  have hp:=horizonOrbit_closed S false (Ioo_subset_Icc_self H.1) (Ioo_subset_Icc_self H.2)
  have hr:=nativeTwist_range_strict S Q hJ hp H.2
  exact nativeMeridian_signPaths S Q false false hJ hr.1 hr.2

theorem nativeHorizonMeridian_signPaths (S:Space)(Q:GlobalTwist S)(right:Bool)(hJ:Q.J≠0)
    {y:ℝ}(hy:y∈Ioo (0:ℝ) Real.pi):
    let p:=meridianVector2 0 y
    IsPathConnected (meridianStrip S true∩{v|meridianTwist S Q right p < meridianTwist S Q right v})∧
      IsPathConnected (meridianStrip S true∩{v|meridianTwist S Q right v < meridianTwist S Q right p}):=by
  have hp:=horizonOrbit_closed S right
    (p:=(0,y)) ⟨le_rfl,(mul_pos S.μ_pos Real.pi_pos).le⟩ (Ioo_subset_Icc_self hy)
  have hr:=nativeTwist_range_strict S Q hJ hp hy
  exact nativeMeridian_signPaths S Q right true hJ hr.1 hr.2

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
