/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.FlatRadialTransport5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingBoundedShell5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma AmbientFlat5_radial (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : AmbientFlat5 S.collarDomain5 S.horizonSet5 f) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 (radialDeriv5 S f) :=
  AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) univ fun i _=>
    AmbientFlat5.mul_left S.isOpen_collarDomain5 (fun _ h=>h.1)
      (contDiffOn_radialDir5_coord S i) (hf.pderiv S.isOpen_collarDomain5 i)

lemma AmbientFlat5_iterate_radial (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : AmbientFlat5 S.collarDomain5 S.horizonSet5 f) (n : ℕ) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 ((radialDeriv5 S)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact AmbientFlat5_radial S ih

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
