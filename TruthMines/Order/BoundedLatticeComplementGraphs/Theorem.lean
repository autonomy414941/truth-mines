module

public import TruthMines.Order.BoundedLatticeComplementGraphs.Statement
import TruthMines.Order.BoundedLatticeComplementGraphs.Proof.ComplementGraph
import TruthMines.Order.BoundedLatticeComplementGraphs.Proof.UniversalRealization
import TruthMines.Order.BoundedLatticeComplementGraphs.Proof.TriangleFreeObstruction

/-!
# Proofs for Bounded Lattice Complement Graphs
-/

set_option autoImplicit false

namespace TruthMines.Order.BoundedLatticeComplementGraphs

universe u

public theorem boundedLattice_complementComponent_classification :
    Claim.boundedLattice_complementComponent_classification.{u} :=
  fun _ graph _ hConn => exists_completeLattice_component_iso graph hConn

public theorem pentagonGraph_component_realization :
    Claim.pentagonGraph_component_realization :=
  exists_finite_boundedLattice_pentagon_component

public theorem boundedLattice_triangleFree_complement_obstruction :
    Claim.boundedLattice_triangleFree_complement_obstruction.{u} :=
  fun _ _ _ =>
    ⟨fun hTriFree _ _ => nonExtremalComplementGraph_compl_adj_iff_comparable hTriFree,
     fun _ hLen => not_nonExtremalComplementGraph_iso_oddCycle_compl hLen,
     not_nonExtremalComplementGraph_iso_pentagon⟩

end TruthMines.Order.BoundedLatticeComplementGraphs
