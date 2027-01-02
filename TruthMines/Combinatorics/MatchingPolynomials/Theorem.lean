module

public import TruthMines.Combinatorics.MatchingPolynomials.Statement
import TruthMines.Combinatorics.MatchingPolynomials.Proof.MatchingSum
import TruthMines.Combinatorics.MatchingPolynomials.Proof.HalfPlane

/-!
# Theorems on Weighted Matching Polynomials and the Half-Plane Property
-/

universe u v

namespace TruthMines.Combinatorics.MatchingPolynomials

public theorem matchingSum_identities_and_deletion :
    Claim.matchingSum_identities_and_deletion.{u, v} :=
  ⟨fun G S w x ↦ matchingSum_eq_edgeProduct G S w x,
   fun hv w x ↦ complementaryMatchingSum_erase hv w x,
   fun w x hx ↦ matchingSum_eq_product_complementary w x hx⟩

public theorem multivariate_halfPlane :
    Claim.multivariate_halfPlane.{u} :=
  fun w hw S x hx ↦ heilmannLieb_halfPlane w hw S x hx

public theorem monomer_polynomial_eval_and_imaginary_roots :
    Claim.monomer_polynomial_eval_and_imaginary_roots.{u} :=
  fun G S w ↦ ⟨monomerMatchingPolynomial_eval G S w,
    fun hw _ hz ↦ heilmannLieb_monomer_root_re_eq_zero S w hw hz⟩

end TruthMines.Combinatorics.MatchingPolynomials
