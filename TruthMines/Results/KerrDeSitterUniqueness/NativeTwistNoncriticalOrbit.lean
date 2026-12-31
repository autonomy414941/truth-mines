/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistNoncritical
import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.IndexTrace
import Mathlib.Tactic

/-! # Noncriticality directly on the frozen physical meridian chart -/
@[expose] public noncomputable section
open Set
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem nativeOrbitTwist_noncritical (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {p:OrbitPlane}(hp:p∈Exterior):
    ¬(orbD 0 T.Y p=0∧orbD 1 T.Y p=0):=by
  let z:=meridianCoordinate S false p
  have hz:z∈interiorDomain2 S:=by
    change (z 0,z 1)∈Ioo 0 (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi
    dsimp [z]
    rw [meridianCoordinate_first,meridianCoordinate_last]
    exact ⟨⟨mul_pos S.μ_pos hp.1.1,mul_lt_mul_of_pos_left hp.1.2 S.μ_pos⟩,hp.2⟩
  have H:=nativeInteriorTwist_noncritical S T hJ hz
  change ¬(d S.μ 0 T.Y (horizonOrbit S false (euclideanPlane z))=0∧
    d S.μ 1 T.Y (horizonOrbit S false (euclideanPlane z))=0) at H
  dsimp [z] at H
  rw [meridianCoordinate_leftInv] at H
  rintro ⟨h0,h1⟩
  apply H
  constructor <;> simp [d,directional_components,h0,h1]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
