-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Transcendence.Curves.ComparisonSpec
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Continuation.Spec
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.RET
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Integrals.Piecewise
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Localization.CarrierSpec
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Localization.Defs
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Paths.GalRel
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Paths.Sheets
public import TruthMines.Core.NumberTheory.Transcendence.Curves.RCost.DetCost
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Scheme.ComponentSpec
public import TruthMines.Core.NumberTheory.Transcendence.Curves.ShrinkSpec
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Taylor.SpectralKit
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Taylor.Transfer
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Taylor.WindowKit
import TruthMines.Core.NumberTheory.Transcendence.Curves.Connectivity
import TruthMines.Core.NumberTheory.Transcendence.Curves.Continuation.Conclusion
import TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.Descent
import TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.Existence
import TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.Perfect
import TruthMines.Core.NumberTheory.Transcendence.Curves.Localization.Carrier
import TruthMines.Core.NumberTheory.Transcendence.Curves.Localization.Packet
import TruthMines.Core.NumberTheory.Transcendence.Curves.Localization.Trace
import TruthMines.Core.NumberTheory.Transcendence.Curves.Paths.Affine
import TruthMines.Core.NumberTheory.Transcendence.Curves.Paths.Cuts
import TruthMines.Core.NumberTheory.Transcendence.Curves.Paths.Riemann
import TruthMines.Core.NumberTheory.Transcendence.Curves.Paths.SheetBounds
import TruthMines.Core.NumberTheory.Transcendence.Curves.Perfect
import TruthMines.Core.NumberTheory.Transcendence.Curves.RCost.Height
import TruthMines.Core.NumberTheory.Transcendence.Curves.Taylor.SpectralProof
import TruthMines.Core.NumberTheory.Transcendence.Curves.Taylor.TransferProof
import TruthMines.Core.NumberTheory.Transcendence.Curves.Taylor.WindowProof

/-! # Curve Period Foundations -/

public section

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.FreeLine.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.FreeLine :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{«u»} :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.{«u»} :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.RET.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.RET :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{0})

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.CurveCoord.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.CurveCoord :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveCoord.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.KernelClaim :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.Clopen :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.Clopen.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.RCost.DetCost :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.RCost.Short.assemblyStepHeight
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.FreeCover.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.FreeCover :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.FreeCover.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.PerfectCover.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.PerfectCover :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.PerfectCover.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.FreeCover.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Perfect.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Perfect :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Perfect.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.PerfectCover.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.CurveComponents.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.CurveComponents :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.CurveComponents.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.ProGalois.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.ProGalois :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.ProGalois.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveComponents.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.FrameSheets :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.ProGalois.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.HasTransferQual :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled :
    TruthMines.Core.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim :=
  @TruthMines.Core.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled)
