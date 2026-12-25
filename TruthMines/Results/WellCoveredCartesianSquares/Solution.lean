module

public import TruthMines.Results.WellCoveredCartesianSquares.Statement
import TruthMines.Results.WellCoveredCartesianSquares.Classification

/-!
# Proofs for Well-Covered Cartesian Squares
-/

namespace TruthMines.Results.WellCoveredCartesianSquares

public theorem isCluster_of_isWellCovered_square.{u} :
    Claim.isCluster_of_isWellCovered_square.{u} :=
  @isCluster_of_isWellCovered_square_proof.{u}

public theorem isWellCovered_square_of_isCluster.{u} :
    Claim.isWellCovered_square_of_isCluster.{u} :=
  @isWellCovered_square_of_isCluster_proof.{u}

public theorem isWellCovered_square_iff_isCluster.{u} :
    Claim.isWellCovered_square_iff_isCluster.{u} :=
  @isWellCovered_square_iff_isCluster_proof.{u}

public theorem isWellCovered_square_iff.{u} :
    Claim.isWellCovered_square_iff.{u} :=
  @isWellCovered_square_iff_proof.{u}

public theorem isWellCovered_square_iff_eq_top.{u} :
    Claim.isWellCovered_square_iff_eq_top.{u} :=
  @isWellCovered_square_iff_eq_top_proof.{u}

public theorem eq_top_of_hasWellCoveredPowers_square.{u} :
    Claim.eq_top_of_hasWellCoveredPowers_square.{u} :=
  @eq_top_of_hasWellCoveredPowers_square_proof.{u}

public theorem hasWellCoveredPowers_square_iff_eq_top.{u} :
    Claim.hasWellCoveredPowers_square_iff_eq_top.{u} :=
  @hasWellCoveredPowers_square_iff_eq_top_proof.{u}

end TruthMines.Results.WellCoveredCartesianSquares
