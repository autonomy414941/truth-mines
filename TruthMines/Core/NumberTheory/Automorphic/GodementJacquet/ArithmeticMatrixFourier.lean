-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.Local
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # The arithmetic local matrix pairing

This is the common measure and Fourier interface for the already evaluated
real-place Gaussian and the general adelic matrix transform.
-/

@[expose] public noncomputable section

open MeasureTheory NumberField
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K]

/-- The self-dual arithmetic measure on matrix entries at any place.
At a finite place this is not the measure normalized to give
the integer matrix lattice volume one: the latter uses unit-normalized
additive Haar in each entry. -/
def placeMatrixSelfDualMeasure (n : ℕ) (v : Place K) :
    Measure (Matrix (Fin n) (Fin n) v.Completion) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => v.dx

/-- The actual arithmetic matrix Fourier transform with the pairing
Tr(XY) and the same negative-character convention as scalar Fourier. -/
def placeMatrixTraceFourier (n : ℕ) (v : Place K)
    (F : Matrix (Fin n) (Fin n) v.Completion → ℂ)
    (Y : Matrix (Fin n) (Fin n) v.Completion) : ℂ :=
  ∫ X, v.psi (-Matrix.trace (X * Y)) * F X ∂placeMatrixSelfDualMeasure n v

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

end
