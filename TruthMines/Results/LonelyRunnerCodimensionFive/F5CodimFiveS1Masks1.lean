module

public import TruthMines.Results.LonelyRunnerCodimensionFive.F5CodimFiveMasks

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Precompiled `625`-Bit `𝔽_5` Covering Mask Certificates (`s = 1`, Case A, `a_0 = 1`)
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFive

open TruthMines.LonelyRunnerCodimensionFour

private lemma c0 : allUnorderedTriplesChunk (s1SymPred 1) 2 sign62Nat = true := by decide +kernel
private lemma c1 : allUnorderedTriplesChunk (s1SymPred 1) 3 (sign62Nat.drop 2) = true := by decide +kernel
private lemma c2 : allUnorderedTriplesChunk (s1SymPred 1) 3 (sign62Nat.drop 5) = true := by decide +kernel
private lemma c3 : allUnorderedTriplesChunk (s1SymPred 1) 4 (sign62Nat.drop 8) = true := by decide +kernel
private lemma c4 : allUnorderedTriplesChunk (s1SymPred 1) 5 (sign62Nat.drop 12) = true := by decide +kernel
private lemma c5 : allUnorderedTriplesChunk (s1SymPred 1) 7 (sign62Nat.drop 17) = true := by decide +kernel
private lemma c6 : allUnorderedTriplesChunk (s1SymPred 1) 10 (sign62Nat.drop 24) = true := by decide +kernel
private lemma c7 : allUnorderedTriplesVec (s1SymPred 1) (sign62Nat.drop 34) = true := by decide +kernel

lemma f5_s1_codim5_caseA_1 : allUnorderedTriplesVec (s1SymPred 1) sign62Nat = true := by
  apply allUnorderedTriplesVec_of_chunk 2 sign62Nat c0
  apply allUnorderedTriplesVec_of_chunk 3 (sign62Nat.drop 2) c1; rw [List.drop_drop]
  apply allUnorderedTriplesVec_of_chunk 3 (sign62Nat.drop 5) c2; rw [List.drop_drop]
  apply allUnorderedTriplesVec_of_chunk 4 (sign62Nat.drop 8) c3; rw [List.drop_drop]
  apply allUnorderedTriplesVec_of_chunk 5 (sign62Nat.drop 12) c4; rw [List.drop_drop]
  apply allUnorderedTriplesVec_of_chunk 7 (sign62Nat.drop 17) c5; rw [List.drop_drop]
  apply allUnorderedTriplesVec_of_chunk 10 (sign62Nat.drop 24) c6; rw [List.drop_drop]
  exact c7

end TruthMines.LonelyRunnerCodimensionFive
