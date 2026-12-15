-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to use the shared number-field arithmetic API.
module

public import TruthMines.Core.NumberTheory.Arith.CFT.Spec
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.CFT.Reciprocity
import TruthMines.Core.NumberTheory.Arith.CFT.Existence
import TruthMines.Core.NumberTheory.Arith.CFT.Lower
import TruthMines.Core.NumberTheory.Arith.Cyclo.Auxiliary
import TruthMines.Core.NumberTheory.Arith.Prime.Chebotarev

/-!
# Class field theory input

We use the Hecke/Galois character correspondence for subfields of
ℂ, including compatibility at finite primes. We combine the existence
and reciprocity theorems with the bounds on norm indices.
-/

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT

/-- Reciprocity and existence for Hecke and Galois characters. -/
public theorem TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory : CFT.Full := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have := CycloAux.assemblyStep
  have := Descent.Counts.assemblyStep NormBound.assemblyStep UpperNorm.assemblyStep
  have := Reciprocity.assemblyStep
  have := Existence.assemblyStep WeakExistence.assemblyStep
  exact CFT.Full.assemblyStep
