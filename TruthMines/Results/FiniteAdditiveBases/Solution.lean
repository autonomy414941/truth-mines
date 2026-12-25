module

public import TruthMines.Results.FiniteAdditiveBases.Statement
import TruthMines.Results.FiniteAdditiveBases.Tests

/-!
# Proofs of the Finite Additive 2-Basis Fourier Certificate Reduction Claims
-/

namespace TruthMines.Results.FiniteAdditiveBases

public theorem surplus_nonneg : Claim.surplus_nonneg :=
  fun h hk hl s => surplus_nonneg_aux h hk hl s

public theorem surplus_restricted : Claim.surplus_restricted :=
  fun h hs => surplus_restricted_aux h hs

public theorem norm_μ : Claim.norm_μ :=
  fun hk M j => norm_μ_aux hk M j

public theorem norm_ν : Claim.norm_ν :=
  fun ha hk hm h hl j => norm_ν_aux ha hk hm h hl j

public theorem approximation : Claim.approximation :=
  fun ha hk hl hl₀ hl₁ hj hj' => approximation_aux ha hk hl hl₀ hl₁ hj hj'

public theorem model_bound : Claim.model_bound :=
  fun ha h hk hl hl₀ hl₁ hj hj' => model_bound_aux ha h hk hl hl₀ hl₁ hj hj'

public theorem scalar_tests : Claim.scalar_tests :=
  fun hd hr h p => scalar_tests_aux hd hr h p

public theorem basis_test : Claim.basis_test :=
  fun hk h => basis_test_aux hk h

public theorem surplus_test : Claim.surplus_test :=
  fun ha h hk hl hl₀ hl₁ ht => surplus_test_aux ha h hk hl hl₀ hl₁ ht

end TruthMines.Results.FiniteAdditiveBases
