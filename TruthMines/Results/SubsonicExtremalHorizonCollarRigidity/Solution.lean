/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.Statement

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCoveredCutoffLimit
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCollarPackaging
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceWitnesses

/-!
# Smooth two-sided subsonic extremal horizon collar rigidity

The finite calibrated cover proves the vanishing of every
stationary-generator metric derivative on a smaller signed
collar. The intrinsic metric and twist matching of the all-spin
Myers–Perry specialization supplies its lapse via the horizon
vacuum equations. The explicit Cartesian reference witnesses
are imported with their actual smoothness and vacuum proofs.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

theorem smoothCollarRigidity : Claim.smoothCollarRigidity := by
  apply smoothCollarRigidity_of_time_zero
  intro S Ω δ g Γ k hΩ hg
  classical
  obtain ⟨p⟩:=S.exists_angularPartition
  let A:=fun i:Fin p.n=>Classical.choice (p.exists_preparedPiece hg.toGaussianNullVacuumData4 hΩ i)
  exact p.prepared_cover_time_zero A hg hΩ

theorem extremalMyersPerryCollarRigidity : Claim.extremalMyersPerryCollarRigidity :=
  extremalMyersPerryCollarRigidity_of_smooth smoothCollarRigidity

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
