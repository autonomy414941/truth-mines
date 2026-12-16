import TruthMines.AffinePartitionHardness.SparseVectors
import TruthMines.AffinePartitionHardness.EndToEnd

set_option autoImplicit false

namespace AffinePartitionSparseTable
open AffinePartitionCore AffinePartitionSparse AffinePartitionSparseVectors AffinePartitionGeometry
  AffinePartitionGraphBridge AffinePartitionOptimum AffinePartitionConstruction
  AffinePartitionTruthTable AffinePartitionTransfer AffinePartitionCompressedGeometry
  AffinePartitionEndToEnd

theorem tuple_mem {α : Type} (xs ys : List α) (h : ∀ y ∈ ys, y ∈ xs) :
    ys ∈ tuples xs ys.length := by
  induction ys with
  | nil => simp [tuples]
  | cons a as ih =>
    exact List.mem_flatMap.mpr ⟨a,h a (by simp), List.mem_map.mpr
      ⟨as,ih (fun y hy => h y (by simp [hy])),rfl⟩⟩

theorem vecFold_pair {n : Nat} (a b : Vec n) : vecFold [a,b] = plus a b := by
  funext i
  simp [vecFold,plus,zeroVec]

theorem vecFold_four {n : Nat} (a b c d : Vec n) : vecFold [a,b,c,d] = xor4 a b c d := by
  funext i
  simp [vecFold,plus,xor4,zeroVec]

theorem bool_eq_of_false_iff {a b : Bool} (h : a = false ↔ b = false) : a = b := by
  cases a <;> cases b <;> simp_all

noncomputable def sparseBitMap {n : Nat} (G : GraphCoordinates n) (vs : List Nat)
    (a : List Bool) : List Bool :=
  bitsOf (vectorImage G vs (liftLabel (bitLabel G) (pointLabels n vs) a))

theorem sparseBitMap_on_label {n : Nat} (G : GraphCoordinates n) (vs : List Nat)
    (hthree : ∀ v ∈ vs, rowCount (vertexPoint G v) = 3) (a : PointLabel n)
    (ha : a ∈ pointLabels n vs) :
    sparseBitMap G vs (bitLabel G a) = bitsOf (vectorImage G vs a) := by
  have h := liftLabel_spec (bitLabel G) (pointLabels n vs) (bitLabel G a)
    (List.mem_map.mpr ⟨a,ha,rfl⟩)
  unfold sparseBitMap
  rw [bit_label_injective G vs hthree h.1 ha h.2]

theorem sparse_tests {n : Nat} (G : GraphCoordinates n) (vs : List Nat) (hn : vs.Nodup)
    (hthree : ∀ v ∈ vs, rowCount (vertexPoint G v) = 3) :
    HasPairTest (sparseBitMap G vs) (graphBits G vs) ∧
      HasPlaneTest (sparseBitMap G vs) (graphBits G vs) := by
  constructor
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    change (xorVector (sparseBitMap G vs (bitLabel G p)) (sparseBitMap G vs (bitLabel G q))).any id =
      (xorVector (bitsOf (point G p)) (bitsOf (point G q))).any id
    rw [sparseBitMap_on_label G vs hthree p hp,sparseBitMap_on_label G vs hthree q hq]
    rw [← bitsOf_add,← bitsOf_add]
    apply bool_eq_of_false_iff
    rw [bits_zero_iff,bits_zero_iff]
    have hm : [p,q] ∈ tuples (pointLabels n vs) 2 :=
      tuple_mem _ _ (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl <;> assumption)
    have h := graph_sparse_vectors G vs hn _ (List.mem_append_left _ hm)
    simpa only [List.map_cons,List.map_nil,vecFold_pair] using h
  · intro a ha b hb c hc d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
    change (xorFour (sparseBitMap G vs (bitLabel G p)) (sparseBitMap G vs (bitLabel G q))
      (sparseBitMap G vs (bitLabel G r)) (sparseBitMap G vs (bitLabel G s))).any id =
      (xorFour (bitsOf (point G p)) (bitsOf (point G q)) (bitsOf (point G r)) (bitsOf (point G s))).any id
    rw [sparseBitMap_on_label G vs hthree p hp,sparseBitMap_on_label G vs hthree q hq,
      sparseBitMap_on_label G vs hthree r hr,sparseBitMap_on_label G vs hthree s hs]
    rw [← bitsOf_xor4,← bitsOf_xor4]
    apply bool_eq_of_false_iff
    rw [bits_zero_iff,bits_zero_iff]
    have hm : [p,q,r,s] ∈ tuples (pointLabels n vs) 4 :=
      tuple_mem _ _ (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
    have h := graph_sparse_vectors G vs hn _ (List.mem_append_right _ hm)
    simpa only [List.map_cons,List.map_nil,vecFold_four] using h

def sparseGraphBits {n : Nat} (G : GraphCoordinates n) (vs : List Nat) : List (List Bool) :=
  (pointLabels n vs).map (fun p => bitsOf (vectorImage G vs p))

theorem sparse_graph_bits_eq {n : Nat} (G : GraphCoordinates n) (vs : List Nat)
    (hthree : ∀ v ∈ vs, rowCount (vertexPoint G v) = 3) :
    sparseGraphBits G vs = (graphBits G vs).map (sparseBitMap G vs) := by
  unfold sparseGraphBits graphBits
  rw [List.map_map]
  exact List.map_congr_left (fun a ha => (sparseBitMap_on_label G vs hthree a ha).symm)

theorem cubic_graph_to_boolean_table (A : GraphInput) (hno : OriginalNoCliqueFour A)
    (hverts : A.vertices ≠ []) :
    let G := graphCoordinates A
    let ys := sparseGraphBits G A.vertices
    let t := sparseWidth (n := (coordinates A).length) A.vertices
    let m := A.vertices.length + (coordinates A).length
    (tableOf t ys).length ≤ 2 * (6*m + 12*m^3) ∧
      (∀ k, k ≤ pairingBaseline A →
        ((∃ vs : List Nat, OriginalIndependent A vs ∧ (∀ v ∈ vs, v ∈ A.vertices) ∧ k ≤ vs.length) ↔
          AdmissibleCost ys (pairingBaseline A - k))) ∧
      (∀ o u v w : Vec t,
        (∀ s, bitsOf (atFrame o u v w s) ∈ ys) →
        (∀ ⦃a b⦄, atFrame o u v w a = atFrame o u v w b → a = b) → False) := by
  intro G ys t m
  have hthree := coordinate_weight_three A
  have hy : ys = (graphBits G A.vertices).map (sparseBitMap G A.vertices) :=
    sparse_graph_bits_eq G A.vertices hthree
  have ht := sparse_tests G A.vertices A.vertices_nodup hthree
  have hw : ∀ a ∈ graphBits G A.vertices, a.length = (coordinates A).length := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact bitsOf_width _
  have hm : (pointLabels (coordinates A).length A.vertices).length = m := by
    simp [pointLabels,m]
  have hmv : m ≠ 0 := by
    have hpos : 0 < A.vertices.length := List.length_pos_iff.mpr hverts
    unfold m
    omega
  have hpos : 6*m + 12*m^3 ≠ 0 := by omega
  refine ⟨?_,?_,?_⟩
  · rw [tableOf_length]
    change 2^((6*(pointLabels (coordinates A).length A.vertices).length +
      12*(pointLabels (coordinates A).length A.vertices).length^3).log2+1) ≤ _
    rw [hm]
    exact sparse_table_bound _ hpos
  · intro k hk
    rw [hy]
    exact (concrete_decision_reduction A hno k hk).symm.trans
      ((label_partition_iff_bits G A.vertices hthree _).trans
        (partition_cost_invariant _ _ _ _ hw ht.1 ht.2))
  · rw [hy]
    intro o u v w hin hi
    exact no_new_three_frame _ (markBits G A.vertices) _ ht.2
      (graph_bits_marks G A.vertices hthree ((noClique_constructed A).mpr hno)) o u v w hin hi

#print axioms sparse_tests
#print axioms cubic_graph_to_boolean_table
end AffinePartitionSparseTable
