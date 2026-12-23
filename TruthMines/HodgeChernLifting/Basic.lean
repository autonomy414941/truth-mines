module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.PolynomialCoefficients

/-!
# Curved differentials and Chern periods

The polynomial variable records holomorphic degree. All products
are ordered, so the mixed curvature need not commute with the
curvature error. For coefficientwise maps we need distinct source
and target rings, including traces from an associative algebra to
the scalar ring.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open TruthMines.Core.Geometry.Hodge.PolynomialCylinder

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

/-- Form the differential d + u ∂, where u denotes the polynomial variable. -/
def pencil (d e : A →+ A) : Polynomial A →+ Polynomial A :=
  coeffMap d + (AddMonoidHom.mulLeft Polynomial.X).comp (coeffMap e)

/-- The three curvature components F₀₂ + u F₁₁ + u² F₂₀. -/
def total (f b c : A) : Polynomial A :=
  Polynomial.C f + Polynomial.X * (Polynomial.C b + Polynomial.X * Polynomial.C c)

end TruthMines.HodgeChernLifting
