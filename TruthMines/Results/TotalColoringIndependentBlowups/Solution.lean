module

public import TruthMines.Results.TotalColoringIndependentBlowups.Statement
import TruthMines.Results.TotalColoringIndependentBlowups.RegularThreshold

/-!
# Proofs for Total Coloring and One-Factorizations of Independent Blowups
-/

set_option autoImplicit false

namespace TruthMines.Results.TotalColoringIndependentBlowups

public theorem evenBlowupBlockListAndPrescribedTotalColoring_proved :
    Claim.evenBlowupBlockListAndPrescribedTotalColoring_proved :=
  fun _ _ _ G _ b hb_pos hb_ev =>
    ⟨even_multiplicities_hasBlockListEdgeColoring G b hb_pos hb_ev,
     even_multiplicities_hasPrescribedBaseTotalExtension G b hb_pos hb_ev⟩

public theorem regularUniformBlowupFactorizationThreshold_proved :
    Claim.regularUniformBlowupFactorizationThreshold_proved :=
  fun _ _ hr ht => regular_blowup_threshold_iff hr ht

public theorem truszczynskiCubicBlowupOneFactorizationQuestion_proved :
    Claim.truszczynskiCubicBlowupOneFactorizationQuestion_proved :=
  fun _ _ _ G _ _ hreg ht => cubic_uniformBlowup_hasOneFactorization G hreg ht

public theorem truszczynskiPerfectMatchingImpliesOneFactorizationQuestion_disproved :
    Claim.truszczynskiPerfectMatchingImpliesOneFactorizationQuestion_disproved :=
  truszczynskiPerfectMatchingImpliesOneFactorizationQuestion_disproved_aux

public theorem irregularConnectedUniformBlowupColoring_proved :
    Claim.irregularConnectedUniformBlowupColoring_proved :=
  fun _ _ _ G _ _ _ hconn hr ht hdeg hirreg hthresh =>
    ⟨irregular_connected_blowup_hasBlockListEdgeColoring G hconn hr ht hdeg hirreg hthresh,
     irregular_connected_blowup_hasPrescribedBaseTotalExtension G hconn hr ht hdeg hirreg hthresh⟩

end TruthMines.Results.TotalColoringIndependentBlowups
