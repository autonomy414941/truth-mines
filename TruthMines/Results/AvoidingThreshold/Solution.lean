module

public import TruthMines.Results.AvoidingThreshold.Statement
import TruthMines.Results.AvoidingThreshold.Protected
import TruthMines.Results.AvoidingThreshold.Half
import TruthMines.Results.AvoidingThreshold.Bound

/-!
# Proofs for Avoiding Thresholds of Complete Deterministic Automata
-/

namespace TruthMines.Results.AvoidingThreshold

public theorem avoiding_strongly_connected.{u, v} :
    Claim.avoiding_strongly_connected.{u, v} :=
  fun A hsc q ha => avoiding_strongly_connected_proof A hsc q ha

public theorem avoiding_word_half.{u, v} :
    Claim.avoiding_word_half.{u, v} :=
  fun A q ha => avoiding_word_half_proof A q ha

public theorem avoiding_threshold_half.{u, v} :
    Claim.avoiding_threshold_half.{u, v} :=
  fun A hsync hsc hn q => avoiding_threshold_half_proof A hsync hsc hn q

public theorem avoiding_word.{u, v} :
    Claim.avoiding_word.{u, v} :=
  fun A q ha => avoiding_word_proof A q ha

public theorem avoiding_threshold.{u, v} :
    Claim.avoiding_threshold.{u, v} :=
  fun A hsync hsc hn q => avoiding_threshold_proof A hsync hsc hn q

end TruthMines.Results.AvoidingThreshold
