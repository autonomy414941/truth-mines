-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Adapt the module and namespace hierarchy to the shared arithmetic library.
module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Results
public import TruthMines.Core.NumberTheory.Arith.Gauge.NF
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Wedge
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Joint

/-! # The polygon theorem

Assembly steps, conditional only on the Arith adelic minima laws.
For the box count see BoxCount.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods

variable [Arith.Gauge.MinkowskiLaws.{0,0}]

theorem PolygonTheorem.assemblyStep : PolygonTheorem where
  equivs _ :=
    ⟨⟨JointSubspace.allGeneric, AllGeneric.joint⟩,
      ⟨AllGeneric.allConverge, fun h d _ A hA => (h d A hA).generic⟩⟩
  individual _ _ := TestSystem.HasLimits.polygon
  realizes A t := A.realizes t
  attained A t := A.attained t

theorem GeometryResults.assemblyStep : GeometryResults where
  polygon := PolygonTheorem.assemblyStep
  stableHull _ := TestSystem.Converges.stableHull
  retract := TestSystem.Converges.retract
  semistable := semistable_witness
  minimum_mono A t := A.minimum_mono t
  shortest A t := A.shortest t
  minimizing A t := A.minimizing t
  minsum A := A.minsum
  representative A := A.representative
  profile A := A.profile
  divergence A := A.divergence
  wedge B k := B.wedge k
  wedge_min B k := B.wedge_min k

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
