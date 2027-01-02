/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRadialChainGeometry
import Mathlib.Tactic

/-! # Quantitative Harnack propagation across the actual corner charts

The two finite same-chart chains are joined on the midpoint ball.
The inward radial coordinates on that ball fold into one another
without increasing the distance to its center.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.MoserLocal
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- A uniformly positive-measure lower bound in the lower radial
chart propagates to every center in either half of the true
angular meridian. All PDE data on the actual domains stay explicit. -/
theorem cornerRadial_two_chart_harnack_lower {κ δ μ:ℝ}
    (hκ:1≤κ)(hδ:0<δ)(hδ1:δ≤1)(hμ:0<μ):
    ∃b>0,∀(a h:Bool→E₃→ℝ),
      (∀upper,ContDiffOn ℝ ∞ (a upper) cornerEdgeRadialDomain3 ∧
        ContDiffOn ℝ ∞ (h upper) cornerEdgeRadialDomain3 ∧
        ∀z∈cornerEdgeRadialDomain3,1/κ≤a upper z∧a upper z≤κ∧
          0<h upper z∧h upper z≤1∧conductivityDiv (a upper) (h upper) z≤0) →
      (∀z∈ball (cornerRadialMeridian (Real.pi/4) 0) (1/16:ℝ),
        h false (cornerRadialSwitch z)=h true z) →
      ∀K:Set E₃,MeasurableSet K→K⊆ball (0:E₃) (2*(1/16:ℝ))→
        μ≤volume.real K→(∀z∈K,δ≤h false z)→
        ∀upper d,d∈Icc 0 (Real.pi/4)→b≤h upper (cornerRadialMeridian d 0):=by
  let R:ℝ:=1/16
  let mid:=cornerRadialMeridian (Real.pi/4) 0
  let v:=volume.real (ball mid R)
  have hR:0<R:=by norm_num [R]
  have hv:0<v:=ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne
  obtain ⟨b₀,hb₀,H₀⟩:=weighted_supersolution_finite_ball_chain_lower hR hκ hδ hδ1 hμ 16
  let δ₁:=min b₀ 1
  have hδ₁:0<δ₁:=lt_min hb₀ (by norm_num)
  obtain ⟨b₁,hb₁,H₁⟩:=weighted_supersolution_finite_ball_chain_lower hR hκ hδ₁ (min_le_right _ _) hv 16
  refine ⟨min b₀ b₁,lt_min hb₀ hb₁,?_⟩
  intro a h hloc hswitch K hK hKB hKM hgood upper d hd
  have hzero:(0:ℝ)∈Icc 0 (Real.pi/4):=⟨le_rfl,by positivity⟩
  have hmid:Real.pi/4∈Icc 0 (Real.pi/4):=⟨by positivity,le_rfl⟩
  have hlocal(u:Bool)(d₀ d₁:ℝ)(h₀:d₀∈Icc 0 (Real.pi/4))(h₁:d₁∈Icc 0 (Real.pi/4)):
      ∀j≤16,ContDiffOn ℝ ∞ (a u) (ball (cornerRadialChainCenter d₀ d₁ j) (4*R))∧
        ContDiffOn ℝ ∞ (h u) (ball (cornerRadialChainCenter d₀ d₁ j) (4*R))∧
        (∀z∈ball (cornerRadialChainCenter d₀ d₁ j) (4*R),
          1/κ≤a u z∧a u z≤κ∧0<h u z∧h u z≤1∧conductivityDiv (a u) (h u) z≤0):=by
    intro j hj
    have H:=cornerRadialChainCenter_ball_subset h₀ h₁ hj
    exact ⟨(hloc u).1.mono H,(hloc u).2.1.mono H,fun z hz=>(hloc u).2.2 z (H hz)⟩
  have hlo(d₀:ℝ)(h₀:d₀∈Icc 0 (Real.pi/4)):
      ∀z∈closedBall (cornerRadialMeridian d₀ 0) R,b₀≤h false z:=by
    have he:=cornerRadialChainCenter_ends d₀ 0
    have he0:cornerRadialMeridian 0 0=(0:E₃):=by ext i;fin_cases i <;> rfl
    have hKS:K⊆ball (cornerRadialChainCenter d₀ 0 16) (2*R):=by rwa [he.2,he0]
    have HL:=H₀ (cornerRadialChainCenter d₀ 0) (a false) (h false)
      (fun j _=>cornerRadialChainCenter_step h₀ hzero j)
      (hlocal false d₀ 0 h₀ hzero) K hK hKS hKM hgood
    rw [he.1] at HL
    exact HL
  cases upper
  · exact (min_le_left _ _).trans (hlo d hd _ (mem_closedBall_self hR.le))
  · have hmidGood:∀z∈ball mid R,δ₁≤h true z:=by
      intro z hz
      have hd:=cornerRadialSwitch_midpoint_dist_le z
      have hzm:cornerRadialSwitch z∈closedBall mid R:=
        mem_closedBall.mpr (hd.trans (mem_ball.mp hz).le)
      rw [←hswitch z hz]
      exact (min_le_left _ _).trans (hlo _ hmid _ hzm)
    have he:=cornerRadialChainCenter_ends d (Real.pi/4)
    have hsub:ball mid R⊆ball (cornerRadialChainCenter d (Real.pi/4) 16) (2*R):=by
      rw [he.2]
      exact ball_subset_ball (by linarith)
    have HH:=H₁ (cornerRadialChainCenter d (Real.pi/4)) (a true) (h true)
      (fun j _=>cornerRadialChainCenter_step hd hmid j)
      (hlocal true d (Real.pi/4) hd hmid) (ball mid R) measurableSet_ball hsub le_rfl hmidGood
    rw [he.1] at HH
    exact (min_le_right _ _).trans (HH _ (mem_closedBall_self hR.le))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
