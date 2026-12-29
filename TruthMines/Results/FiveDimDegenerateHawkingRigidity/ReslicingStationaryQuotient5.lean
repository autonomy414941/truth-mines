/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRadialCovector5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def stationaryQuotient5 (Ω₁ Ω₂ : ℝ) (x : Vec5) : Vec4 :=
  rotT2_4 (-(x 0)*Ω₁) (-(x 0)*Ω₂) (proj4 x)

lemma stationaryQuotient5_smooth (Ω₁ Ω₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stationaryQuotient5 Ω₁ Ω₂) := by
  have hθ (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => -(x 0)*a) :=
    (proj5CLM 0).contDiff.neg.mul contDiff_const
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => (-(x 0)*Ω₁,-(x 0)*Ω₂,proj4 x)) :=
    (hθ Ω₁).prodMk ((hθ Ω₂).prodMk contDiff_proj4)
  change ContDiff ℝ (⊤ : ℕ∞) ((fun p : ℝ×ℝ×Vec4 => rotT2_4 p.1 p.2.1 p.2.2) ∘
    (fun x : Vec5 => (-(x 0)*Ω₁,-(x 0)*Ω₂,proj4 x)))
  exact contDiff_rotT2_4.comp hp

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
