module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement
import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.QuarticFKMInfiniteFamilySpectrum

/-!
# Solutions for Minimal Hypersurface Eigenvalues and the Quartic `(1, k)` FKM Second Eigenvalue

Proves `Claim.quarticFKMInfiniteFamilySecondEigenvalueAndLowSpectrum` from
`TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement`.
-/

set_option autoImplicit false

public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

theorem quarticFKMInfiniteFamilySecondEigenvalueAndLowSpectrum :
    Claim.quarticFKMInfiniteFamilySecondEigenvalueAndLowSpectrum :=
  fun k hk =>
    ⟨quarticFKM1k_trueFirstEigenvalue k hk,
     quarticFKM1k_first_eigenspace_eq_coord_span k hk,
     quarticFKM1k_secondDistinctEigenvalue k hk,
     quarticFKM1k_clifford_quadratics_eigenfunctions k hk,
     fun f lam hne heig => quarticFKM1k_eigenvalue_spectrum_gap k hk f lam hne heig⟩

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
