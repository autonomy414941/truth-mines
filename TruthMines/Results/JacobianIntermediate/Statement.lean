module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Basic

/-!
# Statements for No Proper Rational Intermediate Field over One Keller Coordinate

Defines the source function-field abbreviations shared with downstream elliptic-fiber
statements and the headline claim:

* `Claim.no_rational_intermediate`
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

variable {K : Type*} [Field K]

/-- The function field of the source plane. -/
abbrev Plane (K : Type*) [Field K] := FractionRing (MvPolynomial (Fin 2) K)

/-- Regard a polynomial as a rational function on the source. -/
noncomputable abbrev inc : MvPolynomial (Fin 2) K →+* Plane K := algebraMap _ _

/-- The subfield K(P) in the function field of the plane. -/
noncomputable abbrev ground (P : MvPolynomial (Fin 2) K) :=
  IntermediateField.adjoin K ({inc P} : Set (Plane K))

end TruthMines.JacobianIntermediate

namespace TruthMines.Results.JacobianIntermediate

open MvPolynomial TruthMines.JacobianIntermediate

/-- If K(P,H) contains Q, it equals K(P,Q). In particular no proper
intermediate extension of K(P,Q) in K(x,y) is rational over K(P). -/
def Claim.no_rational_intermediate : Prop :=
  ∀ {K : Type*} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    (_h : IsPlanarKellerPair P Q) (H : Plane K)
    (_hq : inc Q ∈ IntermediateField.adjoin K ({inc P, H} : Set (Plane K))),
    H ∈ IntermediateField.adjoin K ({inc P, inc Q} : Set (Plane K))

end TruthMines.Results.JacobianIntermediate
