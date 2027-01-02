module

public import TruthMines.NumberTheory.HorizontalMinimumLocus.Statement
import TruthMines.NumberTheory.HorizontalMinimumLocus.Proof.Necessity

/-!
# The weight criterion and failure of finite correction for unbounded exponents
-/

namespace TruthMines.NumberTheory.HorizontalMinimumLocus

/-- An exact criterion for all indicator polynomials, for arbitrary exponents. -/
public theorem realization : Claim.realization :=
  realization_proof

/-- Kriz–Nordentoft's finite-correction conclusion cannot hold in general
for any horizontal group of unbounded exponent, even at an attained minimum. -/
public theorem unbounded : Claim.unbounded :=
  unbounded_proof

end TruthMines.NumberTheory.HorizontalMinimumLocus
