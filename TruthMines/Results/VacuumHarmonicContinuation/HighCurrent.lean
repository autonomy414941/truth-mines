module

public import TruthMines.Results.VacuumHarmonicContinuation.TopProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The top wave current pays for the spacetime dissipation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

namespace Trial

variable (u : Trial) {p : V} {t s : ℝ} {x : Vec3}

def highK (Λ : ℝ) := 8*energyK Λ

theorem highK_pos {Λ : ℝ} (h : 0 < Λ) : 0 < highK Λ :=
  mul_pos (by norm_num) (energyK_pos h)

def topCost (p : V) := u.D p + (u.P p + u.Vcost p + u.M p) + u.E p
def net (p : V) := highK u.Λ * u.topCost p - u.q * u.D p
def top := waveEnergy u.g 4 u.W

theorem cCost : ContinuousOn u.topCost u.region :=
  (u.cD.add ((u.cP.add u.cV).add u.cM)).add u.cE

theorem cNet : ContinuousOn u.net u.region := (u.cCost.const_mul _).sub (u.cD.const_mul _)

theorem source_payment (hp : p ∈ u.region) (hd : 0 < depth p) :
    density u.g p * (u.W p * (energyK u.Λ*u.L p*source₄ (u.Y p) (u.S p)
      (mag u.g 4 p) (u.L p))) ≤ highK u.Λ * u.topCost p := by
  have hw := u.weights hp hd
  have hh := top_products (u.h_pos hp hd) (mag_nn u.g 2 p) (mag_nn u.g 3 p)
    (mag_nn u.g 4 p) (mag_nn u.g 5 p) (u.small_Y hp hd) (high_le u.g p) hw.cost
  have he := energyK_pos u.geom.pos
  have hu := mul_le_mul_of_nonneg_left hh (mul_nonneg
    (mul_nonneg (density_nn u.g p) (u.W_nn p)) he.le)
  have hv := mul_le_mul_of_nonneg_left (u.remainder_paid hp hd) he.le
  unfold topCost D P Vcost M sizeP mixed damp highK
  rw [u.time_eq hd]
  unfold Y S L
  unfold remainder at hv
  linarith only [hu,hv]

theorem dissipation (hp : p ∈ u.region) (hd : 0 < depth p) :
    Ddiv u.g (waveCurrent u.g 4 u.W) p ≤ u.net p := by
  have he := high_div u.geom.geo (u.inU hp) (u.geom.lapse_pos hp.1)
    (u.geom.upper hp.1) u.geom.wave
  have hh (v : Direction) (hv : causal (u.g p) v) :
      slope v u.W p ≤ -(u.Λ * (u.q * u.h p) * u.W p * v 0) := by
    rw [← mul_assoc u.Λ]
    exact u.plan.cover_slope u.geom hp hd hv
  have hu := current_coercive u.geom hp.1 4 (u.plan.cover_reg u.geom hp.1)
    (u.W_nn p) (mul_pos u.strength (u.h_pos hp hd)).le ((le_abs_self _).trans he) hh
  have hx := u.source_payment hp hd
  change _ ≤ density u.g p * (u.W p *
    (energyK u.Λ*u.L p*source₄ (u.Y p) (u.S p) (mag u.g 4 p) (u.L p)) -
      u.q*u.h p*u.W p*u.L p^2) at hu
  unfold net D damp
  exact hu.trans (by linarith only [hx])

theorem high_deriv (ht : t ∈ u.timespan) :
    ∃ v, HasDerivAt u.top v t ∧ v ≤ cut t u.net := by
  have hh := u.at_time ht
  exact energy_rate (f := u.W) u.geom hh 4
    (fun _ hx => u.plan.cover_reg u.geom (point_outer hh hx)) (fun _ => u.W_nn _)
    (strip_ball u.term u.cNet ht) (fun _ hx =>
      u.dissipation (u.member ht (Metric.ball_subset_closedBall hx)) (depth_pos hh.2 hx))

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
