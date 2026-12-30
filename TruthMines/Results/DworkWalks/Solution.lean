module

public import TruthMines.Results.DworkWalks.Statement
import TruthMines.Results.DworkWalks.Moment
import TruthMines.Results.DworkWalks.Residues
import TruthMines.Results.DworkWalks.Doubling
import TruthMines.Results.DworkWalks.Norm
import TruthMines.Results.DworkWalks.Level

/-! Affine moments and the rank-three bound for the Dwork walk. -/

public section

namespace TruthMines.Results.DworkWalks

open Finset

theorem moment : Claim.moment := by
  intro p _ D f hD
  exact moment_eq D f hD

theorem residues : Claim.residues := by
  intro p _ D hD
  exact residue_moment D hD

theorem doubling : Claim.doubling := by
  intro p _ hp D hD u b
  exact double_walk hp D hD u b

theorem norm : Claim.norm := by
  intro p _ hp D h hD hb
  exact norm_le hp D hD hb

theorem levelOne : Claim.levelOne := by
  intro p _ hp D hD hb
  have h := level_norm hp D hD hb
  exact ⟨h, missing_bound D hD h⟩

end TruthMines.Results.DworkWalks
