-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine the tensor steps from PadicLogarithms/Theorems
-- with the multiplicity step from Proofs/LogarithmIndependence.
module
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Spec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Multiplicity

import TruthMines.Core.NumberTheory.Arith.Geometry.Transfer
import TruthMines.Core.NumberTheory.Arith.Geometry.Transference
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.DiskSpec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.Final
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.Host
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PatchSpec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorGraded
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorSpec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Robust.BlockSpec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Robust.Final
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Robust.Spec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
import TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice

/-! # The multiplicity theorem from the diagonal obstruction -/

namespace TruthMines.Core.NumberTheory.Transcendence.Tensor

open Diagonal

public theorem Dual.Multiplicity.assembled : Dual.Multiplicity := by
  have patch := @PatchImpliesCompression.assemblyStep
    (@HasPanelCert.assemblyStep HasNames.assemblyStep)
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep
    SparseGenus.assemblyStep (@HasMeso.assemblyStep Graded.Numeric.assemblyStep)
  have noCross := @NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    patch phaseA Recut.assemblyStep
  have block := @Tropical.assemblyStepBlock WireGeometry.PriceGeometry.assemblyStep
    WireGeometry.MetricResults.assemblyStep noCross
  exact @Dual.Multiplicity.assemblyStep Arith.TransferLaws.assemblyStep
    (@RobustPrice.assemblyStep block)

end TruthMines.Core.NumberTheory.Transcendence.Tensor
