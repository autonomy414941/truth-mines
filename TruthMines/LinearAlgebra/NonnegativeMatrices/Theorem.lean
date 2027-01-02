/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.LinearAlgebra.NonnegativeMatrices.Statement
import TruthMines.LinearAlgebra.NonnegativeMatrices.Proof.CollatzWielandt
import TruthMines.LinearAlgebra.NonnegativeMatrices.Proof.IrreducibleSpectral
import TruthMines.LinearAlgebra.NonnegativeMatrices.Proof.PrimitiveConvergence

/-!
# Spectral Theory and Ergodic Convergence of Nonnegative Matrices

Public theorem gateway exporting proofs of the propositions declared in
`TruthMines.LinearAlgebra.NonnegativeMatrices.Statement`.
-/

set_option autoImplicit false

namespace TruthMines.LinearAlgebra.NonnegativeMatrices

universe u v

public theorem functional_and_irreducible_positivity_laws :
    Claim.functional_and_irreducible_positivity_laws.{u} :=
  ⟨fun hA i => exists_pos_entry_in_row hA i,
   fun hA i j => one_add_nonneg hA i j,
   fun hA i j => pow_one_add_pos_of_isIrreducible hA i j,
   fun hM _ hx hx0 i => mulVec_pos_of_pos_entries hM hx hx0 i,
   fun hM => ⟨fun hxy i => mulVec_mono_of_nonneg hM hxy i,
              fun hx i => mulVec_nonneg_of_nonneg hM hx i⟩,
   fun hA _ hx hx0 _ hμ i => pos_of_mulVec_le_smul hA hx hx0 hμ i,
   ⟨fun hA _ hx i => collatzWielandt_mul_le hA hx i,
    fun hx hx0 _ ht => le_collatzWielandt hx hx0 ht,
    fun hc => collatzWielandt_smul hc⟩,
   fun A => ⟨fun hx => collatzWielandt_eq_inf' hx, continuousOn_collatzWielandt A⟩,
   fun hA => isPrimitive_of_pos_entries hA⟩

public theorem irreducible_dominant_eigenvectors_and_uniqueness :
    Claim.irreducible_dominant_eigenvectors_and_uniqueness.{u} :=
  fun hA =>
    ⟨perronRoot_pos_of_isIrreducible hA,
     perronRoot_transpose hA,
     exists_pos_eigenvector_of_isIrreducible hA,
     exists_pos_left_eigenvector_of_isIrreducible hA,
     exists_normalized_perron_eigenvectors hA,
     fun hv_pos hv_eig =>
       ⟨fun hx_eig => eq_smul_of_mulVec_eq_perronRoot hA hv_pos hv_eig hx_eig,
        fun hx_nn hx0 _ hx_eig =>
          eq_perronRoot_and_pos_smul_of_nonneg_eigenvector hA hv_pos hv_eig hx_nn hx0 hx_eig⟩⟩

public theorem minmax_and_sub_super_eigenvector_bounds :
    Claim.minmax_and_sub_super_eigenvector_bounds.{u} :=
  fun hA =>
    ⟨fun hx hx0 _ =>
       ⟨fun hμ => ⟨perronRoot_le_of_mulVec_le_smul hA hx hx0 hμ,
                   fun hne => perronRoot_lt_of_mulVec_le_smul_ne hA hx hx0 hμ hne⟩,
        fun hμ => ⟨le_perronRoot_of_smul_le_mulVec hA hx hx0 hμ,
                   fun hne => lt_perronRoot_of_smul_le_mulVec_ne hA hx hx0 hμ hne⟩⟩,
     fun hx => collatzWielandt_bounds hA hx,
     collatzWielandt_minmax hA⟩

public theorem irreducible_spectral_radius_and_simplicity :
    Claim.irreducible_spectral_radius_and_simplicity.{u, v} :=
  ⟨fun M μ => mem_spectrum_iff_exists_eigenvector M μ,
   fun hA =>
     ⟨perronRoot_mem_spectrum hA,
      perronRoot_mem_spectrum_complex hA,
      fun hz heig =>
        ⟨norm_le_perronRoot_of_eigenvalue hA hz heig,
         fun hnorm => norm_eq_perronRoot_imp_abs_eigenvector hA hz heig hnorm⟩,
      fun hμ => norm_le_perronRoot_of_mem_spectrum hA hμ,
      fun hv_pos hv_eig =>
        ⟨fun hz_eig => eq_smul_of_map_mulVec_eq_perronRoot hA hv_pos hv_eig hz_eig,
         eigenspace_perronRoot_eq_span hA hv_pos hv_eig⟩,
      finrank_eigenspace_perronRoot hA,
      finrank_eigenspace_perronRoot_complex hA,
      maxGenEigenspace_perronRoot_eq_eigenspace hA,
      rootMultiplicity_charpoly_perronRoot hA,
      eval_derivative_charpoly_perronRoot_ne_zero hA,
      rootMultiplicity_charpoly_perronRoot_complex hA⟩⟩

public theorem irreducible_spectral_monotonicity :
    Claim.irreducible_spectral_monotonicity.{u} :=
  fun hA =>
    ⟨fun hB hBA => ⟨perronRoot_le_of_le hA hB hBA, fun hne => perronRoot_lt_of_le_ne hA hB hBA hne⟩,
     fun hB_nn hBA hne =>
       ⟨fun hz heig => norm_lt_perronRoot_of_le_ne hA hB_nn hBA hne hz heig,
        fun hμ => norm_lt_perronRoot_of_mem_spectrum_of_le_ne hA hB_nn hBA hne hμ⟩⟩

public theorem primitive_spectral_dominance_and_ergodic_convergence :
    Claim.primitive_spectral_dominance_and_ergodic_convergence.{u} :=
  ⟨fun hspec => tendsto_pow_zero_of_eigenvalues_norm_lt_one hspec,
   fun hA _ hμ hne => norm_lt_perronRoot_of_pos_entries hA hμ hne,
   fun hA =>
     ⟨fun hz heig hne => norm_lt_perronRoot_of_isPrimitive hA hz heig hne,
      fun hμ hne => norm_lt_perronRoot_of_mem_spectrum_of_isPrimitive hA hμ hne,
      fun hv_pos hv_eig hw_eig hwv =>
        ⟨tendsto_inv_perronRoot_pow_smul_pow hA hv_pos hv_eig hw_eig hwv,
         fun i j => tendsto_inv_perronRoot_pow_mul_pow_apply hA hv_pos hv_eig hw_eig hwv i j⟩⟩⟩

public theorem primitive_markov_stationary_convergence :
    Claim.primitive_markov_stationary_convergence.{u} :=
  ⟨fun hA hrow =>
     ⟨perronRoot_eq_one_of_rowStochastic hA hrow,
      existsUnique_stationary_of_isIrreducible_rowStochastic hA hrow⟩,
   fun hA hrow _ hπ_nn hπ_sum hπ_stat =>
     tendsto_pow_of_isPrimitive_rowStochastic hA hrow hπ_nn hπ_sum hπ_stat⟩

end TruthMines.LinearAlgebra.NonnegativeMatrices
