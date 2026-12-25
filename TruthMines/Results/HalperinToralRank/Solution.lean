module

public import TruthMines.Results.HalperinToralRank.Statement
import TruthMines.Results.HalperinToralRank.SullivanMultigrading

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.HalperinToralRank

public theorem amesCaglieroCruzMultigradingDeficit :
    Claim.amesCaglieroCruzMultigradingDeficit :=
  ⟨HalperinLie.nilpotencyLength_eq_3 (by decide) (by decide),
    HalperinLie.indecomposable (by decide) (by decide),
    naturalGrading_isLieMultigrading 5 15,
    fun _ h => naturalGrading_pos h,
    finrank_center_5_15,
    fun _ G hG => lieMultigrading_deficit_5_15 G hG⟩

public theorem halperinLieInfiniteFamilyExponentialDeficit :
    Claim.halperinLieInfiniteFamilyExponentialDeficit := by
  intro h hh
  have hhyp := family_hypotheses (show 2 ≤ h by omega)
  exact ⟨HalperinLie.nilpotencyLength_eq_3 hhyp.1 hhyp.2,
    HalperinLie.indecomposable hhyp.1 hhyp.2,
    naturalGrading_isLieMultigrading _ _,
    fun _ hne => naturalGrading_pos hne,
    fun _ G hG => infinite_family_lieMultigrading_exponential_deficit hh G hG⟩

public theorem halperinSullivanCDGAMultigradingObstruction :
    Claim.halperinSullivanCDGAMultigradingObstruction :=
  ⟨fun s m => ⟨cdgaDiff_comp_cdgaDiff s m,
      fun hx y => cdgaDiff_mul hx y,
      cdgaDeg_simply_connected s m,
      fun _ hx => cdgaDiff_mem_wordFiltration hx,
      topTrace_cdgaDiff_eq_zero s m,
      fun hx => poincarePairing_nondegenerate s m hx,
      naturalCDGAGrading_isCDGAMultigrading s m,
      fun _ G_C hG => cdgaEulerPoly_norm_le_finrank_cohomology G_C hG⟩,
    ⟨odd_formalDim_sub_center_5_15.2,
      fun _ G_C hG => cdgaMultigrading_deficit_5_15 G_C hG⟩,
    fun _ hh => ⟨fun hodd => odd_formalDim_sub_center_infinite_family hh hodd,
      fun _ G_C hG => infinite_family_cdgaMultigrading_exponential_deficit hh G_C hG⟩⟩

end TruthMines.Results.HalperinToralRank
