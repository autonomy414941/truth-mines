module

public import TruthMines.Results.JacobianDegreeSparsity.Statement
import TruthMines.Results.JacobianDegreeSparsity.Main

/-!
# Proofs for Total Degrees of Plane Keller Pairs
-/

set_option autoImplicit false

namespace TruthMines.Results.JacobianDegreeSparsity


/-- A terminal edge provides a divisor with numerator bounded by the input gcd. -/
public theorem terminal_divisor.{u} : Claim.terminal_divisor.{u} :=
  fun hg hm hn hc hp hq h =>
    TruthMines.JacobianDegreeSparsity.terminal_divisor hg hm hn hc hp hq h

/-- In the indicated interval the degree difference must divide both degrees. -/
public theorem small_gap_dvd.{u} : Claim.small_gap_dvd.{u} :=
  fun ha ht hp hq h hgap =>
    TruthMines.JacobianDegreeSparsity.small_gap_dvd ha ht hp hq h hgap

/-- For every maximum degree N a single set of size O_ε(N^(1/2+ε))
covers the possible smaller degrees in every characteristic-zero field. -/
public theorem keller_degree_count.{u} : Claim.keller_degree_count.{u} :=
  fun hε =>
    TruthMines.JacobianDegreeSparsity.keller_degree_count hε

end TruthMines.Results.JacobianDegreeSparsity
