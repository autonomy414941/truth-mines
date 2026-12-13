-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ABC.Effective.Fold.Network
import TruthMines.Core.NumberTheory.ABC.Effective.Fold.NetworkConstruction
import TruthMines.Core.NumberTheory.ABC.Effective.Fold.CongruenceBridge
import TruthMines.Core.NumberTheory.ABC.Effective.Fold.ElementaryMove
import TruthMines.Core.NumberTheory.ABC.Effective.Fold.BoxExpansion
import TruthMines.Core.NumberTheory.ABC.Effective.Bounds
import TruthMines.Core.NumberTheory.Transcendence.Arith.Scl

/-!
# Folding result for the one-target argument

Combine box expansion and repair modulo the auxiliary primes to construct the network.
-/

namespace TruthMines.Core.NumberTheory.ABC.Effective.Fold

/-- Transport for a target and congruent replacements. -/
public theorem simultaneous_transport : SimultaneousTransport := by
  intro p P y str hy small cong
  obtain ⟨r⟩ := plan p
  obtain ⟨b⟩ := exists_pad p P str (L := r.pad)
    (by scl only [p.bounds, r.bounds]) (by scl only [p.bounds, r.bounds])
  exact r.realize b (expand p (b.canMove str)) y hy small cong

end TruthMines.Core.NumberTheory.ABC.Effective.Fold
