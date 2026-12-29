/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Spectral

/-!
# Integral representatives in the compact quotient

In each of the three copies of N₁,₂ backslash GL₃ take the rows of
an upper triangular representative with diagonal orders −a−b,a,b
and off-diagonal entry y πᵇ at (2,3). The rank-one matrix has
column order T. Write κ for the three orders of the open fiber
coordinates c. The remaining order p, of λ, can have either sign.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

abbrev Orders := B → ℕ

structure Base where
  T : Orders
  κ : Orders
  a : Orders
  b : Orders

namespace Base

variable (x : Base)

/-- Triviality of the bundle character on the top-row stabilizer. -/
def integral : Prop := ∀ i, 2 * x.a i + x.b i ≤ x.T i

def mass := ∑ i, (x.κ i + x.T i)

end Base

end TruthMines.Results.TripleProductBasic
