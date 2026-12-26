module

public import TruthMines.Results.BookRamsey.Statement
import TruthMines.Results.BookRamsey.GapFour

/-!
# Proofs for Book Ramsey Numbers with a Gap of Four
-/

namespace TruthMines.Results.BookRamsey

universe u

public theorem gap_four : Claim.gap_four.{u} :=
  @gap_four_proof.{u}

public theorem gap_four_iff : Claim.gap_four_iff.{u} :=
  @gap_four_iff_proof.{u}

end TruthMines.Results.BookRamsey
