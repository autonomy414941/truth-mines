module

public import TruthMines.Results.QuarticCMHochschildRank.Statement
import TruthMines.Results.QuarticCMHochschildRank.Main

/-!
# Proofs for Quartic CM Hochschild Contraction Rank `112`

Proves all three `Claim.*` propositions in `Statement.lean` by delegating to `Main.lean`.
-/

namespace TruthMines.Results.QuarticCMHochschildRank

/-- **Weight-Space Bridge Theorem**. -/
public theorem hochschildContractionRank2_eq_contractionNumber :
    Claim.hochschildContractionRank2_eq_contractionNumber :=
  fun hu hv e => TruthMines.QuarticCMHochschildRank.hochschildContractionRank2_eq_contractionNumber hu hv e

/-- **Headline Exterior-Algebra Classification Theorem**. -/
public theorem quartic_cm_lci_forces_hochschild_rank_112 :
    Claim.quartic_cm_lci_forces_hochschild_rank_112 :=
  fun σ u e c hu_nonsq he_herm hc_newton h33 h34 h44 =>
    TruthMines.QuarticCMHochschildRank.quartic_cm_lci_forces_hochschild_rank_112
      σ u e c hu_nonsq he_herm hc_newton h33 h34 h44

/-- **Explicit `ℚ(√6)` Algebraic Sharpness and Non-Vacuity Witness**. -/
public theorem qSqrt6_quartic_cm_lci_rank_112_witness :
    Claim.qSqrt6_quartic_cm_lci_rank_112_witness :=
  TruthMines.QuarticCMHochschildRank.qSqrt6_quartic_cm_lci_rank_112_witness

end TruthMines.Results.QuarticCMHochschildRank
