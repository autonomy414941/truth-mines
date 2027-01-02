module

public import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Statement
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.ChangLosSuszko
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.DLO
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.LosTarski
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.ModelCompleteness
import TruthMines.ModelTheory.PreservationAndQuantifierElimination.Proof.QuantifierElimination

/-!
# Preservation Theorems, Model-Completeness, and Quantifier Elimination

Verified theorem exports for the claims specified in `Statement.lean`.
-/

public section

set_option autoImplicit false

namespace TruthMines.ModelTheory.PreservationAndQuantifierElimination

public theorem los_tarski_theory.{u₁, v₁} : Claim.los_tarski_theory.{u₁, v₁} :=
  Proof.los_tarski_theory_proof

public theorem los_tarski_sentence.{u₁, v₁} : Claim.los_tarski_sentence.{u₁, v₁} :=
  fun L φ => ⟨Proof.los_tarski_sentence_proof L φ, Proof.los_tarski_existential_sentence_proof L φ⟩

public theorem chang_los_suszko.{u₁, v₁} : Claim.chang_los_suszko.{u₁, v₁} :=
  Proof.chang_los_suszko_proof

public theorem robinson_model_completeness_test.{u₁, v₁} :
    Claim.robinson_model_completeness_test.{u₁, v₁} :=
  Proof.robinson_model_completeness_test_proof

public theorem lindstrom_model_completeness_test.{u₁, v₁, w₁} :
    Claim.lindstrom_model_completeness_test.{u₁, v₁, w₁} :=
  Proof.lindstrom_model_completeness_test_proof

public theorem quantifier_elimination_iff_substructure_complete.{u₁, v₁} :
    Claim.quantifier_elimination_iff_substructure_complete.{u₁, v₁} :=
  Proof.quantifier_elimination_iff_substructure_complete_proof

public theorem dlo_quantifier_elimination_and_model_complete :
    Claim.dlo_quantifier_elimination_and_model_complete :=
  Proof.dlo_quantifier_elimination_and_model_complete_proof

end TruthMines.ModelTheory.PreservationAndQuantifierElimination
