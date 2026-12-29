-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.Statement
import TruthMines.Results.GL4BeyondEndoscopy.ArithmeticPoissonAssembly4
import TruthMines.Results.GL4BeyondEndoscopy.ZeroModeInitialContours4
import TruthMines.Results.GL4BeyondEndoscopy.PrimaryZeroModeShift4
import TruthMines.Results.GL4BeyondEndoscopy.DualPositiveZeroModeShift4
import TruthMines.Results.GL4BeyondEndoscopy.DualIndentedZeroModeShift4
import TruthMines.Results.GL4BeyondEndoscopy.IntermediatePoleCancel
import TruthMines.Results.GL4BeyondEndoscopy.RepresentativeIndependence4
import TruthMines.Results.GL4BeyondEndoscopy.IsolationAssembly4

open Set MeasureTheory Complex
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- The complete five-clause geometric regular-elliptic identity. -/
public theorem gl4_beyond_endoscopy_isolation : Claim.gl4_beyond_endoscopy_isolation := by
  exact ⟨exists_admissibleArchTest4_nonzero_traces, clause2_finitePlaceHecke_identities,
    clause3_gl4_complete, clause4_gl4_complete, clause5_gl4_complete⟩

end TruthMines.Results.GL4BeyondEndoscopy
