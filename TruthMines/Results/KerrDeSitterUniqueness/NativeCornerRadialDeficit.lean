/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRadialHarnackChain
import Mathlib.Tactic

/-! # Positive supersolution deficits of the true twist square

Subtracting the actual twist square from a strictly larger local
tail bound reverses the weighted divergence sign. The small
positive tolerance is retained explicitly.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Exact affine covariance of the divergence in its second
argument at smooth local germs. -/
theorem conductivityDiv_const_mul_local {a u:E₃→ℝ}{z:E₃}
    (ha:ContDiffAt ℝ ∞ a z)(hu:ContDiffAt ℝ ∞ u z)(c:ℝ):
    conductivityDiv a (fun y=>c*u y) z=c*conductivityDiv a u z:=by
  unfold conductivityDiv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he: (fun y=>a y*partialDeriv i (fun x=>c*u x) y)=ᶠ[𝓝 z]
      (fun y=>c*(a y*partialDeriv i u y)):=by
    filter_upwards [(hu.of_le (by simp:(1:ℕ∞ω)≤∞)).eventually (by norm_num)] with y hy
    have hd:=hy.differentiableAt (by norm_num)
    unfold partialDeriv
    rw [fderiv_const_mul hd,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have hd:DifferentiableAt ℝ (fun y=>a y*partialDeriv i u y) z:=
    (ha.mul ((hu.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)).differentiableAt (by simp)
  unfold partialDeriv at *
  rw [he.fderiv_eq,(hd.hasFDerivAt.const_mul c).fderiv]
  rfl

theorem conductivityDiv_upper_deficit {a u:E₃→ℝ}{z:E₃}
    (ha:ContDiffAt ℝ ∞ a z)(hu:ContDiffAt ℝ ∞ u z)(L M:ℝ):
    conductivityDiv a (fun y=>(L-u y)/M) z= -M⁻¹*conductivityDiv a u z:=by
  have E:(fun y=>(L-u y)/M)=(fun y=> -M⁻¹*(u y-L)):=by
    funext y
    ring
  rw [E,conductivityDiv_const_mul_local ha (hu.sub contDiffAt_const),conductivityDiv_sub_const]

def cornerRadialTwistDeficit (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 t L η B:ℝ)(z:E₃):ℝ:=
  (L+2*η-cornerEdgeTwistSquare3 S T left north upper r0 t z)/(B^2+2)

/-- Actual affine deficits on both reflected edge charts. The
upper bound with the smaller tolerance guarantees strict
positivity, including at every potential maximizing point. -/
theorem cornerRadialTwistDeficit_local_data (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 t m L η B κ:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0≤Real.pi/2)(ht:2≤t)
    (hL:L≤B^2)(hη:0<η)(hη1:η≤1)
    (ha:∀upper z,z∈cornerEdgeRadialDomain3→
      1/κ≤cornerEdgeDensity3 S T left north upper r0 t m z∧
      cornerEdgeDensity3 S T left north upper r0 t m z≤κ)
    (hupper:∀upper z,z∈cornerEdgeRadialDomain3→
      cornerEdgeTwistSquare3 S T left north upper r0 t z≤L+η):
    ∀upper,ContDiffOn ℝ ∞ (cornerEdgeDensity3 S T left north upper r0 t m) cornerEdgeRadialDomain3∧
      ContDiffOn ℝ ∞ (cornerRadialTwistDeficit S T left north upper r0 t L η B) cornerEdgeRadialDomain3∧
      ∀z∈cornerEdgeRadialDomain3,
      1/κ≤cornerEdgeDensity3 S T left north upper r0 t m z∧
      cornerEdgeDensity3 S T left north upper r0 t m z≤κ∧
      0<cornerRadialTwistDeficit S T left north upper r0 t L η B z∧
      cornerRadialTwistDeficit S T left north upper r0 t L η B z≤1∧
      conductivityDiv (cornerEdgeDensity3 S T left north upper r0 t m)
        (cornerRadialTwistDeficit S T left north upper r0 t L η B) z≤0:=by
  intro upper
  let a:=cornerEdgeDensity3 S T left north upper r0 t m
  let u:=cornerEdgeTwistSquare3 S T left north upper r0 t
  let h:=cornerRadialTwistDeficit S T left north upper r0 t L η B
  let D:=cornerEdgeRadialDomain3
  have hs:=cornerEdgeDensity3_smooth S T left north upper r0 t m
  obtain ⟨hu,hdiv⟩:=cornerEdgeTwistSquare3_subsolution S T left north upper m hr hrx hry ht
  have hM:0<B^2+2:=by positivity
  have hh:ContDiffOn ℝ ∞ h D:=((contDiffOn_const.sub hu).div_const _)
  refine ⟨hs.contDiffOn,hh,?_⟩
  intro z hz
  have hu0:0≤u z:=by dsimp [u];rw [cornerEdgeTwistSquare3_apply]; positivity
  have hpos:0<h z:=div_pos (by linarith [hupper upper z hz]) hM
  have hle:h z≤1:=(div_le_iff₀ hM).mpr (by linarith)
  have hsign:conductivityDiv a h z≤0:=by
    have huc:=hu.contDiffAt (cornerEdgeRadialDomain3_open.mem_nhds hz)
    change conductivityDiv a (fun y=>(L+2*η-u y)/(B^2+2)) z≤0
    rw [conductivityDiv_upper_deficit hs.contDiffAt huc]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hM.le)) (hdiv z hz)
  exact ⟨(ha upper z hz).1,(ha upper z hz).2,hpos,hle,hsign⟩

theorem cornerRadialTwistDeficit_switch (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 t L η B:ℝ)(z:E₃)(hz:‖radialProj z‖≤Real.pi/2):
    cornerRadialTwistDeficit S T left north false r0 t L η B (cornerRadialSwitch z)=
      cornerRadialTwistDeficit S T left north true r0 t L η B z:=by
  unfold cornerRadialTwistDeficit
  rw [cornerRadialSwitch_twist_eq S T left north r0 t z hz]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
