import TruthMines.AffinePartitionHardness.SparseGraph
import TruthMines.AffinePartitionHardness.SparseLinear

set_option autoImplicit false

namespace AffinePartitionSparseGraph
open AffinePartitionGraphBridge AffinePartitionOptimum AffinePartitionSparse

def pointImage {n : Nat} (G : GraphCoordinates n) (vs : List Nat)
    (x : PointLabel n) : Nat :=
  linearValue (sparseAssignment G vs) n (fun i => touch G i x)

theorem graph_sparse_image {n : Nat} (G : GraphCoordinates n) (vs : List Nat)
    (hn : vs.Nodup) :
    let xs := pointLabels n vs
    let k := 6*xs.length + 12*xs.length^3
    (∀ x, pointImage G vs x < 2^(k.log2+1)) ∧
      (∀ ts ∈ tuples xs 2 ++ tuples xs 4,
        xorFold (ts.map (pointImage G vs)) = 0 ↔
          ∀ i < n, parityAt (touch G) i ts = false) := by
  intro xs k
  have h := graph_sparse_support G vs hn
  refine ⟨fun x => linearValue_bound _ _ _ _ h.1,?_⟩
  intro ts ht
  change xorFold (ts.map (fun x => linearValue (sparseAssignment G vs) n
    (fun i => touch G i x))) = 0 ↔ _
  rw [← linearValue_tuple]
  exact h.2 ts ht

#print axioms graph_sparse_image
end AffinePartitionSparseGraph
