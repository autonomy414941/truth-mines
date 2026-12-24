/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Cartan
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.PrincipalEigencharacter

/-!
# The normalized spherical Satake isomorphism for GL(n)

At every finite place of a number field, the complex volume-one spherical
Hecke algebra is isomorphic to the permutation-invariant Laurent algebra on
the diagonal torus. The construction uses the existing finite-place
Cartan theorem, then the dominance filtration on actual double cosets.
The minuscule generators have the normalization of Gross, *On the Satake
isomorphism*, (3.14), and all operators act by evaluation on the actual
unramified principal-series fixed line.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- The normalized Satake isomorphism in every positive rank, without any
Cartan or principal-series hypothesis on its input. -/
def finitePlaceNormalizedSatake (n : ℕ) (v : FinPlace K) :
    LocalHecke (n + 1) v ≃ₐ[ℂ] SymmetricLaurent (n + 1) :=
  normalizedSatake v

/-- A scalar uniformizer double coset goes to the corresponding determinant power. -/
theorem finitePlaceNormalizedSatake_central (n : ℕ) (v : FinPlace K) (m : ℤ) :
    finitePlaceNormalizedSatake n v (cartanOperator v (constantCartanWeight (n + 1) m)) =
      uniformLaurent (n + 1) m := by
  exact normalizedSatake_central v m

/-- An elementary minuscule double coset goes to its residue-normalized
elementary symmetric Laurent polynomial. -/
theorem finitePlaceNormalizedSatake_minuscule (n : ℕ) (v : FinPlace K) (i : Fin n) :
    finitePlaceNormalizedSatake n v (cartanOperator v (jumpCartanWeight i)) =
      (satakeNormalizationUnit v i : ℂ) • elementaryLaurent (n + 1) (n - i.val) := by
  exact normalizedSatake_noncentral v i

/-- The evaluation of the normalized Satake transform is the true Hecke
eigenvalue of every fixed vector of every normalized unramified principal series. -/
theorem finitePlaceNormalizedSatake_eigenvalue (n : ℕ) (v : FinPlace K)
    (α : Fin (n + 1) → ℂˣ) (t : LocalHecke (n + 1) v) (w : UnramifiedSphericalSpace v α) :
    principalHeckeAction v α t w =
      evaluateSymmetricLaurent α (finitePlaceNormalizedSatake n v t) • w := by
  exact principalHeckeAction_normalizedSatake v α t w

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
