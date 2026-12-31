/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConformalGaugeDerivatives
import Mathlib.Tactic

/-! # The actual conformal gauge variation of target fields

The twist frame component is the contraction of the native target
covector with the gauge vector. The conformal scalar variation
includes the true infinitesimal dilation. The formulas below
identify all differentiated quantities with the actual covector
transport of the preceding calculus.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable (μ:ℝ)(G:ConformalGauge)(A:TargetBackground)

def gaugeP:OrbitPlane→ℝ:=gaugeDrift μ G A.p
def gaugeZ (p:OrbitPlane):ℝ:=G.u p*targetB μ A 0 p+G.η p*targetB μ A 1 p
def gaugeS (p:OrbitPlane):ℝ:=gaugeDrift μ G A.q p+gaugeDilation μ G p
def gaugeV:OrbitPlane→ℝ:=gaugeDrift μ G A.ρ

theorem gaugeZ_smoothAt {p:OrbitPlane}(ps:ContDiffAt ℝ ∞ A.p p)
    (Ys:ContDiffAt ℝ ∞ A.Y p):ContDiffAt ℝ ∞ (gaugeZ μ G A) p:=
  (G.us.contDiffAt.mul (targetB_smoothAt μ A 0 ps Ys)).add
    (G.ηs.contDiffAt.mul (targetB_smoothAt μ A 1 ps Ys))

theorem gaugeS_smoothAt {p:OrbitPlane}(qs:ContDiffAt ℝ ∞ A.q p):
    ContDiffAt ℝ ∞ (gaugeS μ G A) p:=
  (gaugeDrift_smoothAt μ G qs).add (d_smoothAt μ 0 G.us.contDiffAt)

theorem gaugeBVariation_eq (i:Fin 2){p:OrbitPlane}
    (ps:ContDiffAt ℝ ∞ A.p p)(Ys:ContDiffAt ℝ ∞ A.Y p):
    BVariation μ A (gaugeP μ G A) (gaugeZ μ G A) i p=
      gaugeCovector μ G (targetB μ A) i p:=by
  have u:=G.us.differentiable (by simp) p
  have η:=G.ηs.differentiable (by simp) p
  have B0:=(targetB_smoothAt μ A 0 ps Ys).differentiableAt (by simp)
  have B1:=(targetB_smoothAt μ A 1 ps Ys).differentiableAt (by simp)
  have E0:=targetB_curl μ A i 0 ps Ys
  have E1:=targetB_curl μ A i 1 ps Ys
  unfold BVariation gaugeP gaugeZ gaugeCovector gaugeDrift
  rw [d_sumTwo μ i (f:=fun q=>G.u q*targetB μ A 0 q) (g:=fun q=>G.η q*targetB μ A 1 q)
    (u.mul B0) (η.mul B1),
    d_product μ i (f:=G.u) (g:=targetB μ A 0) u B0,
    d_product μ i (f:=G.η) (g:=targetB μ A 1) η B1]
  linear_combination G.u p*E0+G.η p*E1

theorem gaugePotentialVariation_eq {p:OrbitPlane}
    (ps:ContDiffAt ℝ ∞ A.p p)(qs:ContDiffAt ℝ ∞ A.q p):
    2*targetPotential A p*(gaugeS μ G A p-gaugeP μ G A p)=
      gaugeDrift μ G (targetPotential A) p+2*gaugeDilation μ G p*targetPotential A p:=by
  unfold gaugeS gaugeP gaugeDrift
  rw [targetPotential_rate μ A 0 ps qs,targetPotential_rate μ A 1 ps qs]
  ring

theorem gaugePFlux_eq {U:Set OrbitPlane}(ho:IsOpen U)
    (rs:ContDiffOn ℝ ∞ A.ρ U)(ps:ContDiffOn ℝ ∞ A.p U)
    (i:Fin 2){p:OrbitPlane}(hp:p∈U):
    gaugeV μ G A p*d μ i A.p p+A.ρ p*d μ i (gaugeP μ G A) p=
      gaugeCovector μ G (fun j q=>A.ρ q*d μ j A.p q) i p:=by
  rw [gaugeCovector_product μ G ho rs (fun j=>d_smoothOn μ j ho ps) i hp,
    gaugeCovector_gradient μ G i (ps.contDiffAt (ho.mem_nhds hp))]
  rfl

theorem gaugeYFlux_eq {U:Set OrbitPlane}(ho:IsOpen U)
    (rs:ContDiffOn ℝ ∞ A.ρ U)(ps:ContDiffOn ℝ ∞ A.p U)(Ys:ContDiffOn ℝ ∞ A.Y U)
    (i:Fin 2){p:OrbitPlane}(hp:p∈U):
    gaugeV μ G A p*targetB μ A i p+A.ρ p*BVariation μ A (gaugeP μ G A) (gaugeZ μ G A) i p=
      gaugeCovector μ G (fun j q=>A.ρ q*targetB μ A j q) i p:=by
  have WS(j:Fin 2):ContDiffOn ℝ ∞ (targetB μ A j) U:=fun q hq=>
    (targetB_smoothAt μ A j (ps.contDiffAt (ho.mem_nhds hq))
      (Ys.contDiffAt (ho.mem_nhds hq))).contDiffWithinAt
  rw [gaugeCovector_product μ G ho rs WS i hp,gaugeBVariation_eq μ G A i
    (ps.contDiffAt (ho.mem_nhds hp)) (Ys.contDiffAt (ho.mem_nhds hp))]
  rfl

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
