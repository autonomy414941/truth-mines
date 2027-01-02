/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalWindowHolderData

/-! Ordinary jets of the actual field, not just those of its global
representative. The point lies in the open matching ball, so the
iterated derivatives are identified by the actual germ. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped NNReal Topology
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem LocalWindowHolderRep.jet_bound {m:ℕ}{α:ℝ≥0}{u:E₂→ℝ}{r N:ℝ}
    (H:LocalWindowHolderRep m α u r N)(hN:0≤N)
    {k:ℕ}(hk:k≤m){x:E₂}(hx:x∈ball 0 r):
    ‖iteratedFDeriv ℝ k u x‖≤N:=by
  obtain ⟨U,hU,hUn⟩:=H
  have he: (U:E₂→ℝ)=ᶠ[𝓝 x]u :=
    (hU.mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
  rw [←(he.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
  exact ((U.norm_le_iff ⟨N,hN⟩).1 hUn).1 k hk x

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
