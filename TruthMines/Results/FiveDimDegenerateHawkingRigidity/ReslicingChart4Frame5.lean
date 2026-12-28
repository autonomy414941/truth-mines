/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingChart4Block5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma chart4_frame (v : Vec4) : v=∑ i : Fin 4, proj4CLM i v • basisVec4 i := vec4_eq_sum_basis v

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
