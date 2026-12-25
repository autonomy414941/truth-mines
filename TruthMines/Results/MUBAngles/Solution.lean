module

public import TruthMines.Results.MUBAngles.Statement
import TruthMines.Results.MUBAngles.Main

/-!
# Proofs for Irrational Geometric Phases in Complete Mutually Unbiased Bases
-/

namespace TruthMines.Results.MUBAngles

universe u

public theorem marked_ray_irrational_phase : Claim.marked_ray_irrational_phase.{u} :=
  @marked_ray_irrational_phase_proof.{u}

public theorem complete_mub_irrational_phase : Claim.complete_mub_irrational_phase.{u} :=
  @complete_mub_irrational_phase_proof.{u}

end TruthMines.Results.MUBAngles
