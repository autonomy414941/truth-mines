-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine the needed steps from Proofs/LogarithmIndependence and Proofs/PolynomialApproximation.
module

public import TruthMines.Core.NumberTheory.Arith.Gauge.NF
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Armory.ArcPrimitives
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Boost.Spec
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.Link
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Frames.Spec
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Box
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Global
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.QMarks
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Results
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Jets.Spec
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Key
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Loop.Parameters
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Seed.Spec
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Swap.Jump
public import TruthMines.Core.NumberTheory.Transcendence.Curves.CaptureSpec
public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodSpec
public import TruthMines.Core.NumberTheory.Transcendence.Curves.ShrinkSpec
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Spec
import TruthMines.Core.NumberTheory.Arith.Gauge.Minkowski
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Armory.Path
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Boost.Transfer
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.Assembly
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Descent.Main
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Frames.Proof
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Proof
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Jets.Global
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Loop.Proof
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Integer
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Proof
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Reduction.Intensity
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Seed.Trim
import TruthMines.Core.NumberTheory.Transcendence.Curves.Capture
import TruthMines.Core.NumberTheory.Transcendence.Curves.Connectivity
import TruthMines.Core.NumberTheory.Transcendence.Curves.Integrals.Piecewise
import TruthMines.Core.NumberTheory.Transcendence.Curves.Paths.Affine
import TruthMines.Core.NumberTheory.Transcendence.Curves.Shrink
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Assembly
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations

/-! # Curve-period subspace theorem -/

public section

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Shrinking.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Shrinking :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Shrinking.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.FreeCurve.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.FreeCurve :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.FreeCurve.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Shrinking.assembled)

theorem TruthMines.Core.NumberTheory.Arith.Gauge.MinkowskiLaws.assembled.{«u», «v»} :
    TruthMines.Core.NumberTheory.Arith.Gauge.MinkowskiLaws.{«u», «v»} :=
  @TruthMines.Core.NumberTheory.Arith.Gauge.MinkowskiLaws.assemblyStep.{«u», «v»}

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.IteratedComparison.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.IteratedComparison :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.IteratedComparison.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveCoord.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.CurveConn.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.CurveConn :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.CurveConn.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.LoopCapture.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.LoopCapture :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.LoopCapture.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveConn.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.FreeCover.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.IteratedComparison.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveConn.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.LoopCapture.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled)

theorem TruthMines.Core.NumberTheory.Arith.Gauge.ScalarCover.assembled.{«u»} :
    TruthMines.Core.NumberTheory.Arith.Gauge.ScalarCover.{«u»} :=
  @TruthMines.Core.NumberTheory.Arith.Gauge.ScalarCover.assemblyStep.{«u»}

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate.assemblyStep
    (@TruthMines.Core.NumberTheory.Arith.Gauge.ScalarCover.assembled.{0})

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.JetEstimate.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.JetEstimate :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.JetEstimate.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Boost.Results.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Boost.Results :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Boost.Results.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.JetEstimate.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Seed.Results.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Seed.Results :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Seed.Results.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Boost.Results.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Seed.Results.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GeometryResults :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assemblyStep
    (@TruthMines.Core.NumberTheory.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Reduction.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Reduction :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Reduction.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled)
    (@TruthMines.Core.NumberTheory.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.FrameTransfer.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.FrameTransfer :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.FrameTransfer.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ArcPrimitivesGenerate.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Loop.ArcLeGate.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Reduction.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.FrameTransfer.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem.assembled :
    TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem :=
  @TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.IntegerTheorem.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ProjectiveTheorem.assembled)
