-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.Transcendence.Schanuel.TensorHeight.Plane
import TruthMines.Core.NumberTheory.Transcendence.Arith.Geometry.Transference
import TruthMines.Core.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import TruthMines.Core.NumberTheory.Transcendence.Schanuel.TensorHeight.Existence
import TruthMines.Core.NumberTheory.Transcendence.Schanuel.Cube.Amplification
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.Final
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Robust.Final
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz

/-!
# A tensor profile with a height obstruction

Combine the diagonal estimates with the geometric price bounds and
transference. Cube amplification then provides the height obstruction.
-/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open TruthMines.Core.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open TruthMines.Core.NumberTheory.Transcendence.Schanuel

private theorem noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep

/-- A tight conic profile with a height obstruction on each number field containing `i`. -/
public theorem heightObstruction : TensorHeight.HeightObstruction := by
  have block := @Tropical.assemblyStepBlock PriceGeometry.assemblyStep
    MetricResults.assemblyStep noCrossing
  have laws := @TensorPrice.of_estimates Arith.TransferLaws.assemblyStep
    (@RobustPrice.assemblyStep block) PriceGeometry.assemblyStep
  exact TensorHeight.HeightObstruction.of_estimates laws (@Cube.of_estimates laws)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Height
