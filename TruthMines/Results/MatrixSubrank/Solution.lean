module

public import TruthMines.Results.MatrixSubrank.Statement
import TruthMines.Results.MatrixSubrank.Table
import TruthMines.Results.MatrixSubrank.Four

/-!
# Solutions for the Ordinary Subrank of Square Matrix Multiplication
-/

namespace TruthMines.Results.MatrixSubrank

public theorem contract_mul : Claim.contract_mul :=
  fun x a => contract_mul_proof x a

public theorem subrank_multiplication : Claim.subrank_multiplication :=
  fun K _ n => subrank_multiplication_proof K n

public theorem subrank_four : Claim.subrank_four :=
  fun K _ => subrank_four_proof K

end TruthMines.Results.MatrixSubrank
