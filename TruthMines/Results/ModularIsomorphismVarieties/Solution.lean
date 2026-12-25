module

public import TruthMines.Results.ModularIsomorphismVarieties.Statement
import TruthMines.Results.ModularIsomorphismVarieties.MainTheorems

/-!
# Proofs of Modular Isomorphism Varieties Claims
-/

namespace TruthMines.Results.ModularIsomorphismVarieties

public theorem no_halfDim_subspace_in_elliptic_variety.{u} :
    Claim.no_halfDim_subspace_in_elliptic_variety.{u} :=
  fun hr => no_halfDim_subspace_in_elliptic_variety_proof hr

public theorem no_linearEquiv_modularIsomorphism_varieties.{u} :
    Claim.no_linearEquiv_modularIsomorphism_varieties.{u} :=
  fun hr => no_linearEquiv_modularIsomorphism_varieties_proof hr

public theorem garciaLucas_margolis_problem_5_6.{u} :
    Claim.garciaLucas_margolis_problem_5_6.{u} :=
  fun hr hCube => garciaLucas_margolis_problem_5_6_proof hr hCube

public theorem linearEquiv_shiftedVarieties_iff_parity.{u} :
    Claim.linearEquiv_shiftedVarieties_iff_parity.{u} :=
  fun hr hLeft hRight => linearEquiv_shiftedVarieties_iff_parity_proof hr hLeft hRight

public theorem garciaLucasMargolisProblem5_6 :
    Claim.garciaLucasMargolisProblem5_6 :=
  fun _ _ _ _ hr hCube => garciaLucas_margolis_problem_5_6_proof hr hCube

public theorem char2ModularIsomorphismVarietiesNonEquivalent :
    Claim.char2ModularIsomorphismVarietiesNonEquivalent :=
  fun _ _ _ _ hr => no_linearEquiv_modularIsomorphism_varieties_proof hr

public theorem char2ShiftedVarietiesParityClassification :
    Claim.char2ShiftedVarietiesParityClassification :=
  fun _ _ _ _ _ _ hr hLeft hRight => linearEquiv_shiftedVarieties_iff_parity_proof hr hLeft hRight

end TruthMines.Results.ModularIsomorphismVarieties
