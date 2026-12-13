-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Params
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Sector
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell

/-!
# The geometry supplied as input to a clock job
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- The geometry (sectors for the bit factor, anchor, and output, and holding polytopes for the
first two) supplied for one clock job. -/
structure Pitch (p : Params) where
  /-- Sector for the bit factor. -/
  Ix : ClockSector
  /-- Sector for the anchor. -/
  Iy : ClockSector
  /-- Output sector. -/
  Iw : ClockSector
  triple : ClockTriple p.q p.M Ix Iy Iw
  /-- Holding polytope for the bit and related signals. -/
  Ux : Cell
  /-- Holding polytope for the anchor. -/
  Uy : Cell
  wx : ∀ P, ¬ Ix.interior P → p.Z * ‖P‖ ≤ Ux.support P
  wy : ∀ P, ¬ Iy.interior P → p.M ^ 10 * ‖P‖ ≤ Uy.support P

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock
