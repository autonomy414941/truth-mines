module

public import TruthMines.Results.PartialPetrial.Statement
import TruthMines.Results.PartialPetrial.PathExtension
import TruthMines.Results.PartialPetrial.SchurCorank

/-!
# Solutions for Partial Petrial Counterexamples and Schur-Complement Corank Preservation
-/

namespace TruthMines.Results.PartialPetrial

public theorem witness_extension_order : Claim.witness_extension_order :=
  witness_extension_order_proof

public theorem witness_extension_not_log_concave : Claim.witness_extension_not_log_concave :=
  witness_extension_not_log_concave_proof

public theorem symmetric_witness_extension_order : Claim.symmetric_witness_extension_order :=
  symmetric_witness_extension_order_proof

public theorem symmetric_witness_extension_not_log_concave :
    Claim.symmetric_witness_extension_not_log_concave :=
  symmetric_witness_extension_not_log_concave_proof

public theorem corank_fromBlocks.{u_1, u_2, u_3} : Claim.corank_fromBlocks.{u_1, u_2, u_3} :=
  fun A B C D _ => corank_fromBlocks_proof A B C D

public theorem corank_subdivision_1.{u} : Claim.corank_subdivision_1.{u} :=
  fun D u b => corank_subdivision_1_proof D u b

public theorem corank_subdivision_2.{u} : Claim.corank_subdivision_2.{u} :=
  fun D u c d => corank_subdivision_2_proof D u c d

end TruthMines.Results.PartialPetrial
