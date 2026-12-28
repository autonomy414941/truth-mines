module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.HierarchicalRegister

/-! Exact recursive matrix elements on the genuine hierarchical
data/witness register. Lifting the physical pre/post frame gates
around the nine child operators gives the environment-conditioned
transfer recursion, not an assumed effective channel. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem wireLift_mul_row {n k : ℕ} (e : Fin k ↪ Fin n)
    (B : Matrix (ABNOut n) (ABNOut n) ℂ) (A : Matrix (ABNOut k) (ABNOut k) ℂ) (x y : ABNOut n) :
    (B*wireLift e A) x y=∑ z : ABNOut k, B x (wirePatch e y z)*A z (wireSlice e y) := by
  classical
  rw [Matrix.mul_apply]
  unfold wireLift
  simp only [Matrix.of_apply,mul_ite,mul_zero]
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun z _ => wirePatch e y z)
  · intro z _
    apply Finset.mem_filter.2
    exact ⟨Finset.mem_univ _,fun j hj => wirePatch_outside e y z j hj⟩
  · intro z _ z' _ h
    simpa using congrArg (wireSlice e) h
  · intro z hz
    refine ⟨wireSlice e z,Finset.mem_univ _,?_⟩
    exact (sameSpectators_iff_wirePatch e y z).1 (fun j hj => ((Finset.mem_filter.1 hz).2 j hj).symm)
  · intro z _
    rw [wireSlice_patch]

def treeSetRoot {r : ℕ} (x : ABNOut (treeWireCount r)) (b : Fin 2) : ABNOut (treeWireCount r) :=
  Function.update x (treeRoot r) b

theorem treeSetRoot_at {r : ℕ} (x : ABNOut (treeWireCount r)) (b : Fin 2) :
    treeSetRoot x b (treeRoot r)=b := Function.update_self _ _ _

/-- Fitting an arbitrary parent-frame word into the full register
fits its corresponding bit in each child root and changes no other
child coordinate. -/
theorem treeSlice_patchFrame (r : ℕ) (x : ABNOut (treeWireCount (r+1)))
    (z : ABNOut 9) (k : Fin 9) :
    wireSlice (treeChildEmbedding r k) (wirePatch (treeFrameEmbedding r) x z) =
      treeSetRoot (wireSlice (treeChildEmbedding r k) x) (z k) := by
  funext w
  change wirePatch (treeFrameEmbedding r) x z (treeChildEmbedding r k w) =
    Function.update (wireSlice (treeChildEmbedding r k) x) (treeRoot r) (z k) w
  by_cases h : w=treeRoot r
  · subst w
    rw [Function.update_self]
    exact wirePatch_at (treeFrameEmbedding r) x z k
  · rw [Function.update_of_ne h]
    exact wirePatch_outside _ _ _ _ (fun ⟨i,hi⟩ => h ((treeFrame_intersects_child_iff r i k w).1 hi).2)

theorem treeFrame_slice_setRoot (r : ℕ) (x : ABNOut (treeWireCount (r+1))) (b : Fin 2) :
    wireSlice (treeFrameEmbedding r) (treeSetRoot x b) =
      frameRecoveredWord b+frameEraseRoot (wireSlice (treeFrameEmbedding r) x) := by
  funext k
  by_cases hk : k=0
  · subst k
    change Function.update x (treeRoot (r+1)) b (treeFrameEmbedding r 0) =
      frameRecoveredWord b 0+frameEraseRoot (wireSlice (treeFrameEmbedding r) x) 0
    rw [treeFrameEmbedding_zero,Function.update_self]
    simp [frameRecoveredWord,frameEraseRoot]
  · have hn : treeFrameEmbedding r k≠treeRoot (r+1) := by
      rw [←treeFrameEmbedding_zero]
      exact fun he => hk ((treeFrameEmbedding r).injective he)
    change Function.update x (treeRoot (r+1)) b (treeFrameEmbedding r k) =
      frameRecoveredWord b k+frameEraseRoot (wireSlice (treeFrameEmbedding r) x) k
    rw [Function.update_of_ne hn]
    simp [frameRecoveredWord,frameEraseRoot,hk,wireSlice]

theorem treePatch_setRoot (r : ℕ) (x : ABNOut (treeWireCount (r+1))) (b : Fin 2) (z : ABNOut 9) :
    wirePatch (treeFrameEmbedding r) (treeSetRoot x b) z =
      wirePatch (treeFrameEmbedding r) x z := by
  funext j
  by_cases h : ∃ i,treeFrameEmbedding r i=j
  · obtain ⟨i,rfl⟩ := h
    rw [wirePatch_at,wirePatch_at]
  · rw [wirePatch_outside _ _ _ _ h,wirePatch_outside _ _ _ _ h]
    unfold treeSetRoot
    exact Function.update_of_ne (fun he => h ⟨0,(treeFrameEmbedding_zero r).trans he.symm⟩) _ _

/-- Effective matrix of any actual subtree operator in a fixed
environment of all nonretained wires. -/
def treeEffective {r : ℕ} (A : Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ)
    (x y : ABNOut (treeWireCount r)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun b a => A (treeSetRoot y b) (treeSetRoot x a)

/-- Actual operator of one hierarchical node: physical encoder/decoder
on retained child roots surrounding the genuine disjoint child
registers. -/
def treeNodeOperator (r : ℕ) (pre post : Matrix (ABNOut 9) (ABNOut 9) ℂ)
    (A : Fin 9 → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ) :
    Matrix (ABNOut (treeWireCount (r+1))) (ABNOut (treeWireCount (r+1))) ℂ :=
  wireLift (treeFrameEmbedding r) post *
    wireFamilyProduct (d:=fun _ => treeWireCount r) (treeChildEmbedding r) A (List.finRange 9) *
    wireLift (treeFrameEmbedding r) pre

def parentFrameEnvironment (r : ℕ) (x y : ABNOut (treeWireCount (r+1))) : FrameEnvironment :=
  ⟨frameEraseRoot (wireSlice (treeFrameEmbedding r) x),
    frameEraseRoot (wireSlice (treeFrameEmbedding r) y),rfl,rfl⟩

/-- Exact matrix-element identity. No assumption of product input is
made in deriving the recursive transfer: the matrix element equality
suffices for every vector by linearity. -/
theorem treeEffective_node (r : ℕ) (pre post : Matrix (ABNOut 9) (ABNOut 9) ℂ)
    (A : Fin 9 → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ)
    (x y : ABNOut (treeWireCount (r+1))) :
    treeEffective (treeNodeOperator r pre post A) x y =
      frameTransferMatrix pre post (parentFrameEnvironment r x y)
        (fun k => treeEffective (A k) (wireSlice (treeChildEmbedding r k) x)
          (wireSlice (treeChildEmbedding r k) y)) := by
  classical
  ext b a
  unfold treeEffective treeNodeOperator frameTransferMatrix
  simp only [Matrix.of_apply]
  rw [mul_assoc,wireLift_mul_col]
  rw [show (post*frameChildTensor (fun k =>
      Matrix.of fun b a => A k (treeSetRoot (wireSlice (treeChildEmbedding r k) y) b)
        (treeSetRoot (wireSlice (treeChildEmbedding r k) x) a))*pre) =
      post*(frameChildTensor (fun k =>
      Matrix.of fun b a => A k (treeSetRoot (wireSlice (treeChildEmbedding r k) y) b)
        (treeSetRoot (wireSlice (treeChildEmbedding r k) x) a))*pre) by rw [mul_assoc]]
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [wireLift_mul_row,treeFrame_slice_setRoot]
  change post (frameRecoveredWord b+(parentFrameEnvironment r x y).output) u * _ = _
  congr 1
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro v _
  rw [treeFrame_slice_setRoot,treePatch_setRoot,treePatch_setRoot]
  congr 1
  rw [wireFamilyProduct_apply_cover _ _ (fun i j h => treeChildEmbedding_disjoint r h)
    _ (List.nodup_finRange 9)]
  · unfold frameChildTensor
    simp only [Matrix.of_apply,treeSlice_patchFrame,Fin.prod_univ_def]
  · intro j
    obtain ⟨k,w,h⟩ := treeChildEmbedding_cover r j
    exact ⟨k,by simp,w,h⟩

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
