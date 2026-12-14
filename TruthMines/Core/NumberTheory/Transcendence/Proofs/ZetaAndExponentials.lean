-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Transcendence.Curves.Integrals.Frame
public import TruthMines.Core.NumberTheory.Transcendence.Drive.Operations
import TruthMines.Core.NumberTheory.Transcendence.Drive.Closure
import TruthMines.Core.NumberTheory.Transcendence.Drive.Path
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations

/-! # Zeta And Exponentials -/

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
