module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TruthMines.Core.Analysis.TransportDual

/-!
# Statements for Planar Sliced Wasserstein Critical Endpoint Bounds

Declares the planar unit disk (`Disk`), projected interval (`Segment`), uniform angular
measure (`directions`), dual transport costs (`full`, `sliced`, `slicedCost`, `logTransport`,
`sw`), explicit constants, and the five endpoint claims (`Claim.endpoint`, `Claim.modular`,
`Claim.logarithmic_endpoint`, `Claim.logTransport_le_power`, `Claim.power_endpoint`).
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

export TruthMines.Core.Analysis.TransportDual (Charge quadratic Potentials payoff cost)

/-- Push forward uniform angle in radians to the unit circle. -/
def directions : Measure ℂ :=
  (ENNReal.ofReal (2 * π))⁻¹ • (volume.restrict (Ioc 0 (2 * π))).map (circleMap 0 1)

abbrev Disk := ↥(closedBall (0 : ℂ) 1)

abbrev Segment := ↥(Icc (-1 : ℝ) 1)

/-- Clipping only extends the parameter off the unit circle. -/
def project (z : ℂ) (x : Disk) : Segment :=
  ⟨min 1 (max (-1) ⟪(x : ℂ), z⟫), le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- Full squared distance in the plane. -/
def full (μ ν : Measure Disk) := cost μ ν id

/-- Cost of transport for the projections onto one line. -/
def projectionCost (μ ν : Measure Disk) (c : Charge) (z : ℂ) := cost μ ν (project z) c

/-- Average projected transport cost. -/
def slicedCost (μ ν : Measure Disk) (c : Charge) := ∫ z, projectionCost μ ν c z ∂directions

/-- Squared distance between projections on one line. -/
def projected (μ ν : Measure Disk) := projectionCost μ ν quadratic

/-- The average of squared line distances, i.e. the square of SW₂. -/
def sliced (μ ν : Measure Disk) := slicedCost μ ν quadratic

/-- The scale-h modular, equal to h times the Young function at d/h. -/
def logFee (h d : ℝ) := d * log (1 + d / h)

def logCharge {h : ℝ} (hh : 0 < h) : Charge where
  fee := logFee h
  continuous := by
    unfold logFee
    exact continuousOn_id.mul ((continuousOn_const.add
      (continuousOn_id.div_const h)).log (fun d hd => by
        have h0 := hd.1
        dsimp
        positivity))
  nonneg _ hd := mul_nonneg hd (log_nonneg (le_add_of_nonneg_right (by positivity)))
  bound := logFee h 2
  le d h0 h2 := by
    apply mul_le_mul h2 _ (log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)
    exact log_le_log (by positivity)
      (add_le_add le_rfl (div_le_div_of_nonneg_right h2 hh.le))

def scales (μ ν : Measure Disk) : Set ℝ :=
  {h | ∃ hh : 0 < h, slicedCost μ ν (logCharge hh) ≤ h}

def logTransport (μ ν : Measure Disk) := sInf (scales μ ν)

def powerCharge {q : ℝ} (hq : 1 < q) : Charge where
  fee d := d ^ q
  continuous := (continuous_rpow_const (by linarith : 0 ≤ q)).continuousOn
  nonneg d hd := rpow_nonneg hd _
  bound := 2 ^ q
  le d h0 h2 := rpow_le_rpow h0 h2 (by linarith)

def powerFactor (q : ℝ) := 1 + (q - 1)⁻¹

/-- The usual q-sliced distance, with q-th powers averaged over directions. -/
def sw (μ ν : Measure Disk) {q : ℝ} (hq : 1 < q) :=
  (slicedCost μ ν (powerCharge hq)) ^ (q⁻¹)

def kernel (s : ℝ) (u : ℂ) := log (max s ‖u‖) - log ‖u‖

def mass := ∫ u, kernel 1 u

def invBudget := ∫ u in ball (0 : ℂ) 8, ‖u‖⁻¹

def errorCost := 4 * invBudget + 10 * mass

def fieldCost := (2 * (π * 10)) ^ 2

def lineCost := 1 + 4 * (π * 10)

def remainderCost := 2 * errorCost + fieldCost

def denominator := 4 + 2 * remainderCost / mass

def endpointCost := 2 * denominator * lineCost / mass

def logPrice := 10 * (π * 10) + 60

def expCost := 8 * (π * 10) + 60 * 4

def modularConstant := 4 + (logPrice + expCost + 2 * errorCost) / mass

def powerConstant (q : ℝ) := 2 * modularConstant * (1 + powerFactor q)

/-- The two costs are squared distances. Equivalently, W₂² ≤ C SW₂
for an absolute C. No logarithmic factor and no density hypothesis. -/
def Claim.endpoint : Prop :=
  ∀ (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    full μ ν ^ 2 ≤ endpointCost * sliced μ ν

/-- At every scale h, W₂² is controlled by h plus the mean optimal line
cost for displacement charge d log(1 + d/h). -/
def Claim.modular : Prop :=
  ∀ {h : ℝ} (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hh : 0 < h),
    full μ ν ≤ modularConstant * (h + slicedCost μ ν (logCharge hh))

/-- W₂² is controlled by a constant times the joint Luxemburg norm
of the projected displacements for t ↦ t log(1+t). -/
def Claim.logarithmic_endpoint : Prop :=
  ∀ (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    full μ ν ≤ (2 * modularConstant) * logTransport μ ν

/-- The joint logarithmic Luxemburg norm is controlled by `(1 + powerFactor q) * SW_q`. -/
def Claim.logTransport_le_power : Prop :=
  ∀ {q : ℝ} (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hq : 1 < q),
    logTransport μ ν ≤ (1 + powerFactor q) * sw μ ν hq

/-- At the critical exponent, W₂² ≤ C(q) SW_q for all q > 1. -/
def Claim.power_endpoint : Prop :=
  ∀ {q : ℝ} (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hq : 1 < q),
    full μ ν ≤ powerConstant q * sw μ ν hq

end TruthMines.Results.PlanarSlicing

end
