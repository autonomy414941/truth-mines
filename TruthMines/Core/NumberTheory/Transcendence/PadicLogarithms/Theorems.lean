-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

import TruthMines.Core.NumberTheory.Arith.Diophantine.Fixed
public import TruthMines.Core.NumberTheory.Arith.Diophantine.Transfer
public import TruthMines.Core.NumberTheory.Arith.Geometry.Transfer
import TruthMines.Core.NumberTheory.Arith.Geometry.Transference
import TruthMines.Core.NumberTheory.Transcendence.Compiler.Core.Pack
public import TruthMines.Core.NumberTheory.Transcendence.Compiler.Spec
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Consequences.GrossKuzmin
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Consequences.Leopoldt
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Consequences.Measure
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Consequences.Reduction
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Consequences.Relations
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Consequences.Specialization
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LocalLaw
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Proof
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Spec.GrossKuzmin
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Spec.Leopoldt
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Spec.Main
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Spec.Specialization
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Torus.Proof
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec
public import TruthMines.Core.NumberTheory.Transcendence.Mobile.Spec
import TruthMines.Core.NumberTheory.Transcendence.Mobile.Transfer
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.DiskSpec
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.Final
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.Host
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PatchSpec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorGraded
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorSpec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.LaurentSpec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Robust.BlockSpec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Robust.Final
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Robust.Spec
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.Core
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.Game
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.Principle
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.Transfer
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman
import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman.Game
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman.Reach
import TruthMines.Core.NumberTheory.Transcendence.MixedTate.LoopD.Scales
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.LoopD.World
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.LoopD.WorldProof

/-! # Algebraic independence and regulators of p-adic logarithms -/

public section

theorem TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled :
    TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec :=
  @TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assemblyStep

theorem TruthMines.Core.NumberTheory.Arith.TransferLaws.assembled :
    TruthMines.Core.NumberTheory.Arith.TransferLaws :=
  @TruthMines.Core.NumberTheory.Arith.TransferLaws.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasNames :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.BlockObstruction :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.RobustPrice.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.RobustPrice :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assemblyStep
    (@TruthMines.Core.NumberTheory.Arith.TransferLaws.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorCore :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Compiler.Principle.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Compiler.Principle :=
  @TruthMines.Core.NumberTheory.Transcendence.Compiler.Principle.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Mobile.MobilePrinciple :=
  @TruthMines.Core.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Compiler.Principle.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.LoopD.WorldScales.assembled :
    TruthMines.Core.NumberTheory.Transcendence.LoopD.WorldScales :=
  @TruthMines.Core.NumberTheory.Transcendence.LoopD.WorldScales.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.LoopD.WorldLaw.assembled :
    TruthMines.Core.NumberTheory.Transcendence.LoopD.WorldLaw :=
  @TruthMines.Core.NumberTheory.Transcendence.LoopD.WorldLaw.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.LoopD.WorldScales.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assembled :
    TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw :=
  @TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled :
    TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw :=
  @TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled :
    TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LocalLaw :=
  @TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.LoopD.WorldLaw.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.LoopD.WorldScales.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled :
    TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Independence :=
  @TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Independence.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled :
    TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Specialization :=
  @TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Specialization.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Relations.assembled :
    TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Relations :=
  @TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Relations.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Leopoldt.assembled :
    TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Leopoldt :=
  @TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Leopoldt.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.GrossKuzmin.assembled :
    TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.GrossKuzmin :=
  @TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.GrossKuzmin.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)

theorem TruthMines.Core.NumberTheory.Arith.FiniteTransfer.assembled :
    TruthMines.Core.NumberTheory.Arith.FiniteTransfer :=
  @TruthMines.Core.NumberTheory.Arith.Dioph.assemblyStepFixed

theorem TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assembled :
    TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType :=
  @TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled)
    (@TruthMines.Core.NumberTheory.Arith.FiniteTransfer.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.MeasureBound.assembled :
    TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.MeasureBound :=
  @TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.MeasureBound.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Independence.assembled)
    (@TruthMines.Core.NumberTheory.Arith.FiniteTransfer.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.FourExponentials.assembled :
    TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.FourExponentials :=
  @TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.FourExponentials.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Specialization.assembled)
