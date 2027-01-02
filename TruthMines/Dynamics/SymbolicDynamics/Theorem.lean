/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Dynamics.SymbolicDynamics.Statement
import TruthMines.Dynamics.SymbolicDynamics.Proof.CurtisHedlundLyndon
import TruthMines.Dynamics.SymbolicDynamics.Proof.SubshiftOfFiniteType
import TruthMines.Dynamics.SymbolicDynamics.Proof.TopologicalEntropy

/-!
# Symbolic Dynamics: Public Theorem Gateway

Exports the ten verified theorems matching `TruthMines.Dynamics.SymbolicDynamics.Claim.*`.
-/

set_option autoImplicit false

namespace TruthMines.Dynamics.SymbolicDynamics

public theorem curtis_hedlund_lyndon.{u, v} : Claim.curtis_hedlund_lyndon.{u, v} :=
  curtis_hedlund_lyndon_proof.{u, v}

public theorem sft_conjugate_vertex_shift.{u} : Claim.sft_conjugate_vertex_shift.{u} :=
  sft_conjugate_vertex_shift_proof.{u}

public theorem sft_conjugacy_invariant.{u, v} : Claim.sft_conjugacy_invariant.{u, v} :=
  sft_conjugacy_invariant_proof.{u, v}

public theorem vertex_shift_periodic_points_eq_trace.{u} :
    Claim.vertex_shift_periodic_points_eq_trace.{u} :=
  vertex_shift_periodic_points_eq_trace_proof.{u}

public theorem vertex_shift_mixing_iff_primitive.{u} :
    Claim.vertex_shift_mixing_iff_primitive.{u} :=
  vertex_shift_mixing_iff_primitive_proof.{u}

public theorem topological_entropy_tendsto.{u} : Claim.topological_entropy_tendsto.{u} :=
  topological_entropy_tendsto_proof.{u}

public theorem topological_entropy_factor_le.{u, v} : Claim.topological_entropy_factor_le.{u, v} :=
  topological_entropy_factor_le_proof.{u, v}

public theorem topological_entropy_full_shift.{u} : Claim.topological_entropy_full_shift.{u} :=
  topological_entropy_full_shift_proof.{u}

public theorem topological_entropy_prod.{u, v} : Claim.topological_entropy_prod.{u, v} :=
  topological_entropy_prod_proof.{u, v}

public theorem vertex_shift_word_count_and_entropy.{u} :
    Claim.vertex_shift_word_count_and_entropy.{u} :=
  vertex_shift_word_count_and_entropy_proof.{u}

end TruthMines.Dynamics.SymbolicDynamics
