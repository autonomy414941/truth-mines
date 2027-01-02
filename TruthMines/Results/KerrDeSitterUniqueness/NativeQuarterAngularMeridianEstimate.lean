/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularQuarterInputs
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAngularMeridionalMoments
import Mathlib.Tactic

/-! # The actual quarter angular input bundle and its meridional exit

The larger verified B3/B4 inputs are consumed literally, including
the per-field bounded projected source and exact scaled drift moment.
The kinetic estimate is pointwise on the closed half meridian, whereas
the logarithmic derivative moment is an ordinary integral on its open
meridian. The section is the actual geometric section, not a proxy.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem angularMeridianBall_half_volume (i:Bool):
    volume (angularMeridianBall i (1/2))≤ENNReal.ofReal surfaceMass:=by
  have H:volume (ball (0:Plane) (1/2))≤ENNReal.ofReal surfaceMass:=by
    rw [←ENNReal.ofReal_toReal (measure_ball_lt_top (μ:=(volume:Measure Plane))).ne]
    change ENNReal.ofReal (volume.real (ball (0:Plane) (1/2)))≤_
    rw [diskVolume_real _ (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [surfaceMass_pos])
  exact (measure_mono (inter_subset_left : angularMeridianBall i (1/2)⊆ball 0 (1/2))).trans H

theorem quarterAngular_meridian_estimate {n:ℕ}{proj:Euclidean n→E₂}{MQ NB U m:ℝ}
    (hm:0<m)(Hest:UnitAngularCoupledEstimate proj MQ NB U m):
    ∃εcap>0,∃K≥0,∃L4≥0,∀(i:Bool)(s:E₂→L[ℝ]Euclidean n),‖s‖≤1→
      (∀z∈closedBall (0:E₂) (1/2),(i=true→0≤z 0)→
        s z∈closedBall (0:Euclidean n) (1/2) ∧ proj (s z)=z)→
      ∀(q w ψ Q Tk V:Euclidean n→ℝ)(B P:E₂→ℝ)(η a ε:ℝ),
      0<η→0≤ε→ε≤εcap→QuarterAngularInputs proj q w ψ Q Tk V B P η m a U ε NB MQ→
      (∀z∈closedBall (0:E₂) (1/2),(i=true→0≤z 0)→
        0≤Tk (s z)∧Tk (s z)≤K*ε^2) ∧
      IntegrableOn (fun z=>‖fderiv ℝ (w∘s) z‖^4) (angularMeridianBall i (1/2)) ∧
      (∫ z in angularMeridianBall i (1/2),‖fderiv ℝ (w∘s) z‖^4)≤L4:=by
  obtain ⟨εcap,hεcap,L,hL,W,hW,N,hN,H⟩:=Hest
  let K:ℝ:=(4*m^4)⁻¹*L^2
  have hK:0≤K:=by dsimp[K];positivity
  let L4:=surfaceMass+32*(L^5*surfaceMass+N)
  have hS:0<surfaceMass:=surfaceMass_pos
  have hL4:0≤L4:=by dsimp[L4];positivity
  refine ⟨εcap,hεcap,K,hK,L4,hL4,?_⟩
  intro i s hs hsec q w ψ Q Tk V B P η a ε hη hε hε' HQ
  have b13:(ball (0:Euclidean n) 1)⊆ball 0 3:=ball_subset_ball (by norm_num)
  have b23:(ball (0:Euclidean n) 2)⊆ball 0 3:=ball_subset_ball (by norm_num)
  have b14:(ball (0:Euclidean n) 1)⊆ball 0 4:=ball_subset_ball (by norm_num)
  obtain ⟨w₀,G,hws,hLap,hval,hGm,hG0,hG5,hGrad,hBounds⟩:=
    H ε a η 0 q w ψ Q Tk V P B hε hε' hη HQ.q_smooth HQ.w_smooth HQ.ψ_smooth
      HQ.Q_smooth.contDiffOn HQ.P_measurable HQ.P_nonneg HQ.P_bounded HQ.P_moment
      (fun z hz=>HQ.Q_majorized z (b23 hz)) HQ.B_measurable HQ.B_nonneg HQ.B_moment
      (fun z hz=>HQ.drift_majorized z (b13 hz)) (fun z hz=>HQ.system z (b14 hz))
      (fun z hz=>HQ.radius_floor z (b14 hz)) (fun z hz=>HQ.log_bound z (b14 hz))
      (fun z hz=>HQ.twist_bound z (b14 hz))
  have hPoint:∀z∈closedBall (0:E₂) (1/2),(i=true→0≤z 0)→
      0≤Tk (s z)∧Tk (s z)≤K*ε^2:=by
    intro z hz hz'
    have Hp:=hBounds (s z) (hsec z hz hz').1
    exact ⟨Hp.2.2.1,Hp.2.2.2.trans_eq (by dsimp[K];ring)⟩
  have HS:=angular_meridional_derivative_moments proj s hs w w₀ HQ.w_smooth hws G hGm hG0
    hL hN surfaceMass_pos.le hG5 (angularMeridianBall i (1/2))
    (angularMeridianBall_measurable i _) (angularMeridianBall_half_volume i) (0:Euclidean n)
    (fun z hz=>hsec z (ball_subset_closedBall hz.1) hz.2)
    (fun z hz=>(hBounds z hz).1) (fun z hz=>hGrad z
      (closedBall_subset_ball (by norm_num : (1/2:ℝ)<1) hz))
  exact ⟨hPoint,HS.2.2.1,HS.2.2.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
