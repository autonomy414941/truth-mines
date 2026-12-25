module

public import TruthMines.Results.MonomialSquareForms.Statement
import TruthMines.Results.MonomialSquareForms.Basic
import TruthMines.Results.MonomialSquareForms.PrefixChainBounds
import TruthMines.Results.MonomialSquareForms.UniversalityCriterion

/-!
# Proofs of Universality Criteria Claims for Monomial Square Forms
-/

namespace TruthMines.Results.MonomialSquareForms

public theorem exists_monomialSquareForm_iff_coeff_shape :
    Claim.exists_monomialSquareForm_iff_coeff_shape :=
  fun F => exists_monomialSquareForm_iff_coeff_shape_proof F

public theorem exists_compressed_form_fin_2_pow :
    Claim.exists_compressed_form_fin_2_pow :=
  fun hF => exists_compressed_form_fin_2_pow_proof hF

public theorem represents_prefixSquareForm_of_le_coverBound :
    Claim.represents_prefixSquareForm_of_le_coverBound :=
  represents_prefixSquareForm_of_le_coverBound_proof

public theorem card_prefixValSet_le :
    Claim.card_prefixValSet_le :=
  card_prefixValSet_le_proof

public theorem tendsto_represented_density_prefixSquareForm :
    Claim.tendsto_represented_density_prefixSquareForm :=
  tendsto_represented_density_prefixSquareForm_proof

public theorem exists_nonuniversal_monomialSquareForm_representing_finset :
    Claim.exists_nonuniversal_monomialSquareForm_representing_finset :=
  exists_nonuniversal_monomialSquareForm_representing_finset_proof

public theorem no_finite_universality_criterion_set :
    Claim.no_finite_universality_criterion_set :=
  no_finite_universality_criterion_set_proof

public theorem no_finite_universality_criterion_set_mvPolynomial :
    Claim.no_finite_universality_criterion_set_mvPolynomial :=
  no_finite_universality_criterion_set_mvPolynomial_proof

public theorem not_exists_universalityCriterionSet_all :
    Claim.not_exists_universalityCriterionSet_all :=
  not_exists_universalityCriterionSet_all_proof

public theorem isUniversalityCriterionSet_fixedKCriterionSet :
    Claim.isUniversalityCriterionSet_fixedKCriterionSet :=
  isUniversalityCriterionSet_fixedKCriterionSet_proof

public theorem universality_criterion_set_exists_iff_finite :
    Claim.universality_criterion_set_exists_iff_finite :=
  universality_criterion_set_exists_iff_finite_proof

public theorem fixed_k_criterion_max_lower_bound :
    Claim.fixed_k_criterion_max_lower_bound :=
  fixed_k_criterion_max_lower_bound_proof

end TruthMines.Results.MonomialSquareForms
