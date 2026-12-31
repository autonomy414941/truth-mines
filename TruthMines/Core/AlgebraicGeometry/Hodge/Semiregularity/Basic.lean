module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.PolynomialCoefficients

/-!
# Curved differentials and closed traces

The parity automorphism records the signs in Leibniz and cyclicity.
We work first in a possibly noncommutative ring and later specialize
to a graded algebra over a characteristic-zero field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialCylinder

variable {A B : Type*} [Ring A] [Ring B]

/-- The usual identities for a curved differential on a superalgebra.
The inner derivation has the convention `d² = [F, -]`. -/
structure IsCurved (s : A →+* A) (d : A →+ A) (F : A) : Prop where
  involutive : ∀ x, s (s x) = x
  odd : ∀ x, d (s x) = -s (d x)
  leibniz : ∀ x y, d (x * y) = d x * y + s x * d y
  square : ∀ x, d (d x) = F * x - x * F
  even : s F = F
  bianchi : d F = 0

/-- A closed even graded trace. Setting y = 1 in cyclicity forces it to
kill odd inputs in a torsion-free target. For endomorphism-valued forms
one uses the even projection of matrix trace followed by a functional
killing exact forms, not the unprojected matrix trace. -/
structure IsTrace (s : A →+* A) (d : A →+ A) (tr : A →+ B) : Prop where
  cyclic : ∀ x y, tr (x * y) = tr (y * s x)
  closed : ∀ x, tr (d x) = 0

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
