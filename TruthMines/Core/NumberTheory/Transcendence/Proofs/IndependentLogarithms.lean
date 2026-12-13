-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine the logarithm steps of Proofs/ExponentialAndLogarithmIndependence and Proofs/ZetaAndExponentials.
module

public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Kummer.Numerical
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Braid.Run
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.Character
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Instructions.Scales
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Lift.Config
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.Path
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Global
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Numeric
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Readout.Decoder
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Packet
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Integrals.Frame
public import TruthMines.Core.NumberTheory.Transcendence.Drive.Operations
import TruthMines.Core.NumberTheory.Transcendence.Exponential.Braid.Obstruction
import TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs
import TruthMines.Core.NumberTheory.Transcendence.Exponential.Instructions.Obstruction
import TruthMines.Core.NumberTheory.Transcendence.Exponential.Kummer.PathSystem
import TruthMines.Core.NumberTheory.Transcendence.Exponential.Lift.Close
import TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Primes
import TruthMines.Core.NumberTheory.Transcendence.Exponential.Readout.Final
import TruthMines.Core.NumberTheory.Transcendence.Drive.Closure
import TruthMines.Core.NumberTheory.Transcendence.Drive.Path
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodSubspace
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Assembly
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Transfer

/-! # Algebraic independence of logarithms -/

public section

theorem TruthMines.Core.NumberTheory.Transcendence.Drive.Closure.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Drive.Closure :=
  @TruthMines.Core.NumberTheory.Transcendence.Drive.assemblyStepClosure

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.CoverReadyQual :=
  @TruthMines.Core.NumberTheory.Transcendence.Drive.Path.assemblyStepReadyQual
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Windows :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Supply :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Supply.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Transfer :=
  @TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Transfer.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.Braid.NoBraid :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.Readout.NoApprox :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.Readout.assemblyStepReadout
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.Instructions.NoColumn :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.Lift.NoLift :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.Lift.NoLift.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.NoPacket :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.PathCharacterObstruction :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Shrinking.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.Kummer.Obstruction :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»} :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.LogAIScaled.{«u»} :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.LogAIScaled.assemblyStep.{«u»}
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Exponential.LogAI.assembled.{«u»} :
    TruthMines.Core.NumberTheory.Transcendence.Exponential.LogAI.{«u»} :=
  @TruthMines.Core.NumberTheory.Transcendence.Exponential.LogAI.assemblyStep.{«u»}
    (@TruthMines.Core.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»})
