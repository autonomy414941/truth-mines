-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to use the shared number-field arithmetic API.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

/-!
# The degree-one prime series for Dedekind zeta
-/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes

open TruthMines.Core.NumberTheory.Transcendence Arith

/-- For every continuation, the prime series counting degree-one places
gives the (negative) orders in the half-plane as residues. -/
public theorem zeta_hasResidues {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}
    (hg : IsContinuation K g) :
    HasResidues (fun p => ((Arith.Prime.PIT.ones K p).card : ℂ) * dLog p)
      (fun s => -((meromorphicOrderAt (meromorphicZeta g) s).untop₀ : ℂ)) := by
  have := Thesis.assemblyStepLTheory.{0}
  rw [hg.meromorphicZeta_eq_L]
  simpa [PeriodRelations.Frobenius.CharacterSums.weight] using hecke_hasResidues (1 : CFT.Hecke K)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes
