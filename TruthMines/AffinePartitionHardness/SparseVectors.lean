import TruthMines.AffinePartitionHardness.SparseImage
import TruthMines.AffinePartitionHardness.CompressedGeometry

set_option autoImplicit false

namespace AffinePartitionSparseVectors
open AffinePartitionSparse AffinePartitionSparseGraph AffinePartitionGeometry
  AffinePartitionGraphBridge AffinePartitionOptimum

def natVec (t x : Nat) : Vec t := fun i => x.testBit i.val

def vecFold {n : Nat} : List (Vec n) → Vec n
  | [] => zeroVec
  | a :: as => plus a (vecFold as)

theorem natVec_fold (t : Nat) (xs : List Nat) :
    natVec t (xorFold xs) = vecFold (xs.map (natVec t)) := by
  induction xs with
  | nil => funext i; simp [natVec,xorFold,vecFold,zeroVec]
  | cons x xs ih =>
    simp only [xorFold,List.map_cons,vecFold,← ih]
    funext i
    exact Nat.testBit_xor _ _ _

theorem natVec_zero {t x : Nat} (h : x < 2^t) :
    natVec t x = zeroVec ↔ x = 0 := by
  rw [← bounded_bits_zero_iff h]
  exact ⟨fun he i hi => congrFun he ⟨i,hi⟩,fun hh => funext (fun i => hh i.val i.isLt)⟩

theorem xorFold_bound (t : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < 2^t) :
    xorFold xs < 2^t := by
  induction xs with
  | nil => exact Nat.two_pow_pos t
  | cons x xs ih =>
    exact Nat.xor_lt_two_pow (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem vecFold_graph_apply {n : Nat} (G : GraphCoordinates n) (ts : List (PointLabel n))
    (i : Fin n) : vecFold (ts.map (point G)) i = parityAt (touch G) i.val ts := by
  induction ts with
  | nil => rfl
  | cons x xs ih => simp [vecFold,plus,ih,parityAt,touch,i.isLt]

def sparseWidth {n : Nat} (vs : List Nat) : Nat :=
  let m := (pointLabels n vs).length
  (6*m + 12*m^3).log2+1

def vectorImage {n : Nat} (G : GraphCoordinates n) (vs : List Nat) (p : PointLabel n) :
    Vec (sparseWidth (n := n) vs) := natVec _ (pointImage G vs p)

theorem graph_sparse_vectors {n : Nat} (G : GraphCoordinates n) (vs : List Nat)
    (hn : vs.Nodup) (ts : List (PointLabel n))
    (ht : ts ∈ tuples (pointLabels n vs) 2 ++ tuples (pointLabels n vs) 4) :
    vecFold (ts.map (vectorImage G vs)) = zeroVec ↔ vecFold (ts.map (point G)) = zeroVec := by
  have h := graph_sparse_image G vs hn
  unfold vectorImage
  change vecFold (ts.map (natVec _ ∘ pointImage G vs)) = zeroVec ↔ _
  rw [← List.map_map]
  change vecFold ((ts.map (pointImage G vs)).map (natVec _)) = zeroVec ↔ _
  rw [← natVec_fold,natVec_zero (xorFold_bound _ _ (fun x hx => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact h.1 p))]
  refine (h.2 ts ht).trans ⟨?_,?_⟩
  · intro hh
    funext i
    exact (vecFold_graph_apply G ts i).trans (hh i.val i.isLt)
  · intro hh i hi
    exact (vecFold_graph_apply G ts ⟨i,hi⟩).symm.trans (congrFun hh ⟨i,hi⟩)

#print axioms graph_sparse_vectors
end AffinePartitionSparseVectors
