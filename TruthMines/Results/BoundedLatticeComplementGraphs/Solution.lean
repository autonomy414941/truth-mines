module

public import TruthMines.Results.BoundedLatticeComplementGraphs.Statement
import TruthMines.Results.BoundedLatticeComplementGraphs.ComplementGraph
import TruthMines.Results.BoundedLatticeComplementGraphs.UniversalRealization
import TruthMines.Results.BoundedLatticeComplementGraphs.TriangleFreeObstruction

/-!
# Proofs for Bounded Lattice Complement Graphs
-/

set_option autoImplicit false

namespace TruthMines.Results.BoundedLatticeComplementGraphs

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

end TruthMines.Results.BoundedLatticeComplementGraphs
