module

public import TruthMines.Order.ScatteredLinearOrders.Statement
import TruthMines.Order.ScatteredLinearOrders.Proof.Basic
import TruthMines.Order.ScatteredLinearOrders.Proof.Condensation
import TruthMines.Order.ScatteredLinearOrders.Proof.FiniteCondensation

/-!
# Proofs of Hausdorff's Structure and Condensation Theorems for Scattered Linear Orders
-/

set_option autoImplicit false

namespace TruthMines.Order.ScatteredLinearOrders

public theorem scattered_sigmaLex.{u, v} :
    Claim.scattered_sigmaLex.{u, v} :=
  fun _ _ _ _ hι hα => scattered_sigmaLex_proof hι hα

public theorem hausdorff_structure_and_rank.{u} :
    Claim.hausdorff_structure_and_rank.{u} :=
  fun _ _ => ⟨hausdorff_structure_theorem_proof, hausdorff_rank_theorem_proof⟩

public theorem scattered_iff_finite_condensation_collapses.{u} :
    Claim.scattered_iff_finite_condensation_collapses.{u} :=
  fun _ _ => scattered_iff_finite_condensation_collapses_proof

public theorem hausdorff_condensation_decomposition.{u} :
    Claim.hausdorff_condensation_decomposition.{u} :=
  fun _ _ => hausdorff_condensation_decomposition_proof

public theorem hausdorff_condensation_unique.{u, v, w} :
    Claim.hausdorff_condensation_unique.{u, v, w} :=
  fun _ _ _ _ _ _ π₁ π₂ h1 h2 d1 d2 f1 f2 =>
    hausdorff_condensation_unique_proof π₁ π₂ h1 h2 d1 d2 f1 f2

end TruthMines.Order.ScatteredLinearOrders
