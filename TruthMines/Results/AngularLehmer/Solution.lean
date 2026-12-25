module

public import TruthMines.Results.AngularLehmer.Statement
import TruthMines.Results.AngularLehmer.Presentation

/-!
# Proofs for A Near Inverse-Square Mahler Gap for Sparse Rational Presentations
-/

namespace TruthMines.Results.AngularLehmer

public theorem angular_gap : Claim.angular_gap :=
  @angular_gap_proof

public theorem sparse_presentation : Claim.sparse_presentation :=
  @sparse_presentation_proof

end TruthMines.Results.AngularLehmer
