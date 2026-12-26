module

public import TruthMines.Results.PhaseOverlap.Statement
import TruthMines.Results.PhaseOverlap.Sharpness
import TruthMines.Results.PhaseOverlap.Sharp

/-!
# Solution: A sharp overlap inequality and a Plancherel formula for projective phases
-/

noncomputable section

namespace TruthMines.Results.PhaseOverlap

public theorem phase_overlap.{u} : Claim.phase_overlap.{u} :=
  fun hd μ ν _ _ l r hb => TruthMines.PhaseOverlap.phase_overlap hd μ ν l r hb

public theorem phase_cancellation.{u} : Claim.phase_cancellation.{u} :=
  fun hd μ ν _ _ l r => TruthMines.PhaseOverlap.phase_cancellation hd μ ν l r

public theorem finite_iff_phase_l2.{u} : Claim.finite_iff_phase_l2.{u} :=
  fun hd μ _ => TruthMines.PhaseOverlap.finite_iff_phase_l2 hd μ

public theorem phase_plancherel.{u} : Claim.phase_plancherel.{u} :=
  by intro _ _ _ _ _ _ hd μ _ _ h; exact TruthMines.PhaseOverlap.phase_plancherel hd μ h

public theorem sharp.{u} : Claim.sharp.{u} :=
  fun hd => TruthMines.PhaseOverlap.sharp hd

public theorem anchored.{u} : Claim.anchored.{u} :=
  by intro _ _ _ _ _ _ _ _ _ _ hd hi _ hh; exact TruthMines.PhaseOverlap.anchored hd hi hh

public theorem typical_phase.{u} : Claim.typical_phase.{u} :=
  fun hd hi => TruthMines.PhaseOverlap.typical_phase hd hi

public theorem no_cancellation.{u} : Claim.no_cancellation.{u} :=
  fun hd hi => TruthMines.PhaseOverlap.no_cancellation hd hi

public theorem positivity.{u} : Claim.positivity.{u} :=
  fun hd hi hp => TruthMines.PhaseOverlap.positivity hd hi hp

public theorem translations_sharp : Claim.translations_sharp :=
  fun l r ha hb fa fb => TruthMines.PhaseOverlap.Translations.sharp l r ha hb fa fb

public theorem translations_sharp_unit : Claim.translations_sharp_unit :=
  TruthMines.PhaseOverlap.Translations.sharp_unit

end TruthMines.Results.PhaseOverlap
