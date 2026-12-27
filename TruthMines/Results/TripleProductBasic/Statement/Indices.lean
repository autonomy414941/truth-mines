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

/-- The remaining simple-root inequality for the Whittaker support. -/
def dominant (p : ℤ) : Prop := ∀ i, (x.b i : ℤ) - x.a i ≤ p + x.κ i

/-- Multiply by the inverse central character of the auxiliary torus,
then reverse and negate the GL₃ weight (T−a−b, a, b−p−κ). -/
def highest (p : ℤ) (i : B) : B → ℕ :=
  ![((x.T i : ℤ) + p + x.κ i - x.b i).toNat, x.T i - x.a i, x.a i + x.b i]

end Base

end TruthMines.Results.TripleProductBasic
