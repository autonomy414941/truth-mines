-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Rigid
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Endpoint

/-!
# Rigidity of endpoint tests
-/

public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

open Momentum

theorem Momentum.stable_clockHoriz : Stable ClockHoriz :=
  (stableObs_s.ge _).and (stableObs_s.le _)

theorem ClockSector.stable_core (I : ClockSector) : Stable I.core :=
  ((stableObs_coord _).gt _).and ((stableObs_coord _).lt _)

theorem ClockSector.stable_endpoint (I : ClockSector) : Stable I.Endpoint :=
  stable_clockHoriz.and I.stable_core

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
