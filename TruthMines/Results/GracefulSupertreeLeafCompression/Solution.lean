module

public import TruthMines.Results.GracefulSupertreeLeafCompression.Statement
import TruthMines.Results.GracefulSupertreeLeafCompression.PrescribedLabelLobsterCounterexample

/-!
# Solutions for Graceful Supertree Embeddings, Leading-Leaf Compression, and Lobsters

Exports the five public theorems matching `Claim.*` in `Statement.lean`.
-/

set_option autoImplicit false

namespace TruthMines.Results.GracefulSupertreeLeafCompression

public theorem gracefulSupertreeConjectureEquivalence_proved :
    Claim.gracefulSupertreeConjectureEquivalence_proved :=
  gracefulSupertreeConjectureEquivalence_proved_aux

public theorem leadingLeafCompressedSpanAndAcyclicHostBounds_proved :
    Claim.leadingLeafCompressedSpanAndAcyclicHostBounds_proved :=
  leadingLeafCompressedSpanAndAcyclicHostBounds_proved_aux

public theorem heightOrderedLeadingLeafGracefulSupertreeTheorem_proved :
    Claim.heightOrderedLeadingLeafGracefulSupertreeTheorem_proved :=
  heightOrderedLeadingLeafGracefulSupertreeTheorem_proved_aux

public theorem lobsterGracefulSupertreeThreeHalvesBound_proved :
    Claim.lobsterGracefulSupertreeThreeHalvesBound_proved :=
  lobsterGracefulSupertreeThreeHalvesBound_proved_aux

public theorem okechukwuPrescribedLobsterSupertreeCompletionQuestion_refuted :
    Claim.okechukwuPrescribedLobsterSupertreeCompletionQuestion_refuted :=
  okechukwuPrescribedLobsterSupertreeCompletionQuestion_refuted_aux

end TruthMines.Results.GracefulSupertreeLeafCompression
