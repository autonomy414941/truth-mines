module

public import TruthMines.Results.SphericalSlicing.Statement
import TruthMines.Results.SphericalSlicing.Inverse
import TruthMines.Results.SphericalSlicing.SeparationLaw
import TruthMines.Results.SphericalSlicing.Optimal

/-!
# Solution: Sharp inverse stability for spherical sliced transport
-/

noncomputable section

namespace TruthMines.Results.SphericalSlicing

public theorem stabilityCost_pos : Claim.stabilityCost_pos :=
  TruthMines.SphericalSlicing.stabilityCost_pos

public theorem inverse.{u} : Claim.inverse.{u} :=
  by intro _ _ _ _ _ _ μ ν _ _ _ hd hn; exact TruthMines.SphericalSlicing.inverse μ ν hd hn

public theorem sliced_eq_zero.{u} : Claim.sliced_eq_zero.{u} :=
  by intro _ _ _ _ _ _ μ ν _ _ _ hd hn; exact TruthMines.SphericalSlicing.sliced_eq_zero μ ν hd hn

public theorem optimal.{u} : Claim.optimal.{u} :=
  by intro _ _ _ _ _ _ _ hd hn _ hq K; exact TruthMines.SphericalSlicing.optimal hd hn hq K

end TruthMines.Results.SphericalSlicing
