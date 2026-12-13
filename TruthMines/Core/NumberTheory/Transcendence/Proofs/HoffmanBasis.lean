-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to group interface lemmas with their definitions.
module

public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.Actor
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.Defs
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.LoopD.Drive
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.LoopD.Engine
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.LoopD.Qual
import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Actor.Proof
import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.Independence
import TruthMines.Core.NumberTheory.Transcendence.MixedTate.LoopD.Scales
import TruthMines.Core.NumberTheory.Transcendence.MixedTate.CurveType
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Theorems
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import TruthMines.Core.NumberTheory.Transcendence.Proofs.ZetaAndExponentials

/-! # Hoffman Basis -/

public section

theorem TruthMines.Core.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assembled :
    TruthMines.Core.NumberTheory.Transcendence.LoopD.Engine.EngineScales :=
  @TruthMines.Core.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assemblyStep

theorem TruthMines.Core.NumberTheory.Transcendence.LoopD.DRigid.assembled :
    TruthMines.Core.NumberTheory.Transcendence.LoopD.DRigid :=
  @TruthMines.Core.NumberTheory.Transcendence.LoopD.DRigid.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.LoopD.Engine.EngineScales.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.LoopD.WorldLaw.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled :
    TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual :=
  @TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.LoopD.DRigid.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assembled :
    TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly :=
  @TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled)
    (@TruthMines.Core.NumberTheory.Transcendence.LoopD.DQual.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis.assembled :
    TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis :=
  @TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assembled :
    TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators :=
  @TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assembled)

theorem TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.PiOddIndependent.assembled :
    TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.PiOddIndependent :=
  @TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.PiOddIndependent.assemblyStep
    (@TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assembled)
