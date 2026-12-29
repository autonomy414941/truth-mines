module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Basic
public import TruthMines.Results.JacobianIntermediate.Statement

/-!
# Statements for Reduced Degrees of a Keller Pair with an Elliptic Generic Fiber

Defines the headline claim:

* `Claim.reduced_degree`
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.Results.JacobianElliptic

open MvPolynomial TruthMines.JacobianIntermediate

/-- Suppose K(x,y) over K(P) is presented by a nonsingular Weierstrass
cubic. After lowering the mate by a polynomial in P and removing the
gcd, the first degree is 2 or 3 and the second has a nontrivial divisor
congruent to 1 modulo the first. No shear is used if P's degree does
not divide that of Q. -/
def Claim.reduced_degree : Prop :=
  ∀ {K : Type*} [Field K] [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    (_h : IsPlanarKellerPair P Q) {a b x y : Plane K}
    (_ha : a ∈ ground P) (_hb : b ∈ ground P)
    (_hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (_he : y ^ 2 = x ^ 3 + a * x + b)
    (_hg : IntermediateField.adjoin K ({inc P, x, y} : Set (Plane K)) = ⊤),
    ∃ B : Polynomial K, (¬ P.totalDegree ∣ Q.totalDegree → B = 0) ∧
      (Q - Polynomial.aeval P B).totalDegree ≤ Q.totalDegree ∧
      ∃ g m n : ℕ, 0 < g ∧ P.totalDegree = g * m ∧
        (Q - Polynomial.aeval P B).totalDegree = g * n ∧
        m.Coprime n ∧ (m = 2 ∨ m = 3) ∧ ∃ k : ℕ, 0 < k ∧ 1 + k * m ∣ n

end TruthMines.Results.JacobianElliptic
