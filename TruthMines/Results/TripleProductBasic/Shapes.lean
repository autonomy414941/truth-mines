/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Indices

/-!
# Reverse complementary weights for the spherical formula
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

namespace Base

variable (x : Base)

/-- The remaining simple-root inequality for the Whittaker support. -/
@[expose] public def dominant (p : ℤ) : Prop := ∀ i, (x.b i : ℤ) - x.a i ≤ p + x.κ i

/-- Multiply by the inverse central character of the auxiliary torus,
then reverse and negate the GL₃ weight (T−a−b, a, b−p−κ). -/
@[expose] public def highest (p : ℤ) (i : B) : B → ℕ :=
  ![((x.T i : ℤ) + p + x.κ i - x.b i).toNat, x.T i - x.a i, x.a i + x.b i]

end Base

end TruthMines.Results.TripleProductBasic
