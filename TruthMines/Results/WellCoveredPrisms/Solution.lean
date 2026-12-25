module

public import TruthMines.Results.WellCoveredPrisms.Statement
import TruthMines.Results.WellCoveredPrisms.Classification

/-!
# Proofs for Well-Covered Prisms of Triangle-Free Graphs
-/

namespace TruthMines.Results.WellCoveredPrisms

public theorem not_adj_of_isIsolatable_of_isWellCovered_prism.{u} :
    Claim.not_adj_of_isIsolatable_of_isWellCovered_prism.{u} :=
  @not_adj_of_isIsolatable_of_isWellCovered_prism_proof.{u}

public theorem not_isIsolatable_of_isWellCovered_prism.{u} :
    Claim.not_isIsolatable_of_isWellCovered_prism.{u} :=
  @not_isIsolatable_of_isWellCovered_prism_proof.{u}

public theorem isWellCovered_prism_of_isolatable_imp_isolated.{u} :
    Claim.isWellCovered_prism_of_isolatable_imp_isolated.{u} :=
  @isWellCovered_prism_of_isolatable_imp_isolated_proof.{u}

public theorem isWellCovered_prism_iff.{u} :
    Claim.isWellCovered_prism_iff.{u} :=
  @isWellCovered_prism_iff_proof.{u}

public theorem isWellCovered_prism_iff_of_connected.{u} :
    Claim.isWellCovered_prism_iff_of_connected.{u} :=
  @isWellCovered_prism_iff_of_connected_proof.{u}

end TruthMines.Results.WellCoveredPrisms
