module

public import TruthMines.Results.WeaklyZeroDivisorConnectivity.Statement
import TruthMines.Results.WeaklyZeroDivisorConnectivity.Main

/-!
# Proofs of Vertex Connectivity Claims for Weakly Zero-Divisor Graphs
-/

namespace TruthMines.Results.WeaklyZeroDivisorConnectivity

public theorem weaklyZeroDivisorGraph_connected.{u} :
    Claim.weaklyZeroDivisorGraph_connected.{u} :=
  fun R _ _ => weaklyZeroDivisorGraph_connected_proof R

public theorem weaklyZeroDivisorGraph_vertexConnectivity_eq_minDegree.{u} :
    Claim.weaklyZeroDivisorGraph_vertexConnectivity_eq_minDegree.{u} :=
  fun R _ _ => weaklyZeroDivisorGraph_vertexConnectivity_eq_minDegree_proof R

public theorem reduced_infiniteMinimalPrimes_connectivity_eq_minDegree.{u} :
    Claim.reduced_infiniteMinimalPrimes_connectivity_eq_minDegree.{u} :=
  fun R _ _ hInf => reduced_infiniteMinimalPrimes_connectivity_eq_minDegree_proof R hInf

public theorem nonArtinian_connectivity_eq_minDegree.{u} :
    Claim.nonArtinian_connectivity_eq_minDegree.{u} :=
  fun R _ hNA _ => nonArtinian_connectivity_eq_minDegree_proof R hNA

public theorem weaklyZeroDivisorGraph_completeMultipartite_and_cutSets.{u} :
    Claim.weaklyZeroDivisorGraph_completeMultipartite_and_cutSets.{u} :=
  fun R _ _ => weaklyZeroDivisorGraph_completeMultipartite_and_cutSets_proof R

public theorem reducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity :
    Claim.reducedInfiniteMinimalPrimesWeaklyZeroDivisorConnectivity :=
  fun R _ _ hInf => reduced_infiniteMinimalPrimes_connectivity_eq_minDegree_proof R hInf

public theorem arbitraryCommRingWeaklyZeroDivisorConnectivityClassification :
    Claim.arbitraryCommRingWeaklyZeroDivisorConnectivityClassification :=
  fun R _ _ => weaklyZeroDivisorGraph_completeMultipartite_and_cutSets_proof R

end TruthMines.Results.WeaklyZeroDivisorConnectivity
