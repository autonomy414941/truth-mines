module

public import TruthMines.Results.ReciprocalCapacity.Statement
import TruthMines.Results.ReciprocalCapacity.Secant
import TruthMines.Results.ReciprocalCapacity.Sphere

/-!
# Solution: A compact partition criterion for reciprocal integrability
-/

noncomputable section

namespace TruthMines.Results.ReciprocalCapacity

public theorem secant_coe : Claim.secant_coe :=
  TruthMines.ReciprocalCapacity.secant_coe

public theorem secant_iff_capacity : Claim.secant_iff_capacity :=
  fun μ _ => TruthMines.ReciprocalCapacity.secant_iff_capacity μ

public theorem secant_iff_coverable : Claim.secant_iff_coverable :=
  fun μ _ => TruthMines.ReciprocalCapacity.secant_iff_coverable μ

public theorem secant_iff_clustered : Claim.secant_iff_clustered :=
  fun μ _ => TruthMines.ReciprocalCapacity.secant_iff_clustered μ

public theorem reciprocal_iff_potential.{u} : Claim.reciprocal_iff_potential.{u} :=
  fun μ _ _ => TruthMines.ReciprocalCapacity.reciprocal_iff_potential μ

public theorem reciprocal_iff_capacity.{u} : Claim.reciprocal_iff_capacity.{u} :=
  fun μ _ _ => TruthMines.ReciprocalCapacity.reciprocal_iff_capacity μ

public theorem reciprocal_iff_coverable.{u} : Claim.reciprocal_iff_coverable.{u} :=
  fun μ _ _ => TruthMines.ReciprocalCapacity.reciprocal_iff_coverable μ

public theorem reciprocal_iff_clustered.{u} : Claim.reciprocal_iff_clustered.{u} :=
  fun μ _ _ => TruthMines.ReciprocalCapacity.reciprocal_iff_clustered μ

end TruthMines.Results.ReciprocalCapacity
