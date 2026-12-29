/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingPullbackVacuum5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingStationaryFlowDifferential5
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar


@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma metricPair_smooth {U : Set Vec5} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g U) (u v : Vec5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => bilinForm5 (g z) u v) U :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((hg.smooth i j).mul contDiffOn_const).mul contDiffOn_const

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
