module

public import TruthMines.Results.UniformSquarefree.Statement
import TruthMines.Results.UniformSquarefree.Results
import TruthMines.Results.UniformSquarefree.Lower

/-!
# Proofs for Uniform Power-Free Values of Polynomials
-/

namespace TruthMines.Results.UniformSquarefree

/-- The error is a square root of the number of terms times an arbitrarily
small power of a common upper bound for the start, step and length. -/
public theorem squarefree_progressions : Claim.squarefree_progressions :=
  fun {_} he => _root_.UniformSquarefree.squarefree_progressions he

/-- Absolute discrepancy, with all moduli and all polynomial heights allowed.
The multiplicative constant depends only on the degree bound, k and ε. -/
public theorem power_distribution : Claim.power_distribution :=
  fun d {_} hk {_} he => _root_.UniformSquarefree.power_distribution d hk he

/-- Uniform error for the Euler product count. No local hypothesis. -/
public theorem power_free : Claim.power_free :=
  fun d {_} hk {_} he => _root_.UniformSquarefree.power_free d hk he

/-- No fixed prime power gives positive density with a subpolynomial reciprocal. -/
public theorem density_lower : Claim.density_lower :=
  fun d {_} hk {_} he => _root_.UniformSquarefree.density_lower d hk he

/-- The first k-free value occurs at an input subpolynomial in the height.
Admissibility here means that no single p^k divides every value. -/
public theorem first_power_free : Claim.first_power_free :=
  fun d {_} hk {_} he => _root_.UniformSquarefree.first_power_free d hk he

/-- Uniform in degree-bounded integral polynomials with the displayed height bound. -/
public theorem squarefree_values : Claim.squarefree_values :=
  fun d {_} he => _root_.UniformSquarefree.squarefree_values d he

end TruthMines.Results.UniformSquarefree
