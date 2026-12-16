import TruthMines.AffinePartitionHardness.SparseEmitter
import TruthMines.AffinePartitionHardness.Optimum

set_option autoImplicit false

namespace AffinePartitionSparseGraph
open AffinePartitionIncidence AffinePartitionGraphBridge AffinePartitionOptimum
open AffinePartitionSparse

def touchingLabels {n : Nat} (G : GraphCoordinates n) (i : Fin n) : List (PointLabel n) :=
  match G.coord i with
  | .edge a b => [.unit i, .vertex a, .vertex b]
  | .privateTag a _ => [.unit i, .vertex a]

theorem touching_length {n : Nat} (G : GraphCoordinates n) (i : Fin n) :
    (touchingLabels G i).length ≤ 3 := by
  unfold touchingLabels
  split <;> simp

theorem touching_complete {n : Nat} (G : GraphCoordinates n) (i : Fin n)
    (q : PointLabel n) (h : point G q i = true) : q ∈ touchingLabels G i := by
  cases q with
  | unit j =>
    have hj : j = i := by simpa [point,unitPoint] using h
    subst j
    unfold touchingLabels
    split <;> simp
  | vertex v =>
    cases hc : G.coord i with
    | edge a b =>
      simp only [point,vertexPoint,hc,supports,Bool.or_eq_true,beq_iff_eq] at h
      rcases h with h | h <;> subst v <;> simp [touchingLabels,hc]
    | privateTag a t =>
      have hv : v = a := by simpa [point,vertexPoint,hc,supports] using h
      subst v
      simp [touchingLabels,hc]

def touch {n : Nat} (G : GraphCoordinates n) (i : Nat) (q : PointLabel n) : Bool :=
  if h : i < n then point G q ⟨i,h⟩ else false

theorem graph_occurrence_three {n : Nat} (G : GraphCoordinates n)
    (vs : List Nat) (hn : vs.Nodup) (i : Nat) :
    (pointLabels n vs).countP (touch G i) ≤ 3 := by
  by_cases hi : i < n
  · rw [List.countP_eq_length_filter]
    have hh : ((pointLabels n vs).filter (touch G i)).Nodup :=
      (pointLabels_nodup n vs hn).sublist List.filter_sublist
    refine Nat.le_trans (hh.length_le_of_subset ?_) (touching_length G ⟨i,hi⟩)
    intro q hq
    have hx := (List.mem_filter.mp hq).2
    exact touching_complete G ⟨i,hi⟩ q (by simpa [touch,hi] using hx)
  · have he : touch G i = (fun _ => false) := by funext q; simp [touch,hi]
    rw [he,List.countP_false]
    exact Nat.zero_le 3

def sparseAssignment {n : Nat} (G : GraphCoordinates n) (vs : List Nat) : Nat → Nat :=
  let xs := pointLabels n vs
  let k := 6*xs.length + 12*xs.length^3
  compressSupports k n ((tuples xs 2 ++ tuples xs 4).filterMap (emitTuple (touch G) n))

theorem graph_sparse_support {n : Nat} (G : GraphCoordinates n) (vs : List Nat)
    (hn : vs.Nodup) :
    let xs := pointLabels n vs
    let k := 6*xs.length + 12*xs.length^3
    (∀ i, sparseAssignment G vs i < 2^(k.log2+1)) ∧
      (∀ ts ∈ tuples xs 2 ++ tuples xs 4,
        evaluate (sparseAssignment G vs) (support (fun i => parityAt (touch G) i ts) n) = 0 ↔
          ∀ i < n, parityAt (touch G) i ts = false) :=
  exact_sparse_palette (pointLabels n vs) n (touch G) (graph_occurrence_three G vs hn)

#print axioms graph_occurrence_three
#print axioms graph_sparse_support
end AffinePartitionSparseGraph
