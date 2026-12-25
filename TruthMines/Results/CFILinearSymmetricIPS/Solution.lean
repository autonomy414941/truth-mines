module

public import TruthMines.Results.CFILinearSymmetricIPS.Statement
import TruthMines.Results.CFILinearSymmetricIPS.Circuit

/-!
# Proofs for Linear-Size Symmetric Linear IPS Refutations of the CFI Equations
-/

namespace TruthMines.Results.CFILinearSymmetricIPS

public theorem cfi_linear_sym_ips_refutation.{u} : Claim.cfi_linear_sym_ips_refutation.{u} := by
  intro V _ _ G _ hreg v₀
  exact exists_cfi_linear_sym_ips_refutation G hreg v₀

end TruthMines.Results.CFILinearSymmetricIPS
