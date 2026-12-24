module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Finiteness of affine Weierstrass points over finite fields

Over any finite field `A`, the affine nonsingular point group `V.Point` of a
Weierstrass curve `V` injects via `V.nonsingularPointEquiv` into
`WithZero {xy : A × A // V.Nonsingular xy.1 xy.2}` and is therefore finite.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open WeierstrassCurve

/-- Over a finite field, the affine nonsingular point group `V.Point` is finite. -/
scoped instance nativeAffinePointFinite {A : Type*} [Field A] [Finite A]
    (V : WeierstrassCurve.Affine A) : Finite V.Point := by
  let : Fintype {xy : A × A // V.Nonsingular xy.1 xy.2} := Fintype.ofFinite _
  let : Fintype (WithZero {xy : A × A // V.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Fintype (Option {xy : A × A // V.Nonsingular xy.1 xy.2}))
  exact Finite.of_injective _ V.nonsingularPointEquiv.injective

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
