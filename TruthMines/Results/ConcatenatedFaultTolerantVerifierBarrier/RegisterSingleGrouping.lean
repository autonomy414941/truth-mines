module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.TreeRootReadout

/-! Moving independent one-wire operators into the genuine register
groups. This applies to Bell noise as well as arbitrary witness
preparations and root readout operators. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def singleProduct {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ws : List (Fin n)) :
    Matrix (ABNOut n) (ABNOut n) ℂ :=
  (ws.map fun w => wireSingleOperator w (A w)).prod

theorem singleProduct_append {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (ws vs : List (Fin n)) :
    singleProduct A (ws++vs)=singleProduct A ws*singleProduct A vs := by
  simp [singleProduct,List.map_append,List.prod_append]

theorem wireLift_singleProduct {n k : ℕ} (e : Fin k ↪ Fin n)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ws : List (Fin k)) :
    wireLift e (singleProduct (fun i => A (e i)) ws)=singleProduct A (ws.map e) := by
  induction ws with
  | nil => exact wireLift_one _
  | cons i ws ih =>
    change wireLift e (wireSingleOperator i (A (e i))*singleProduct (fun j => A (e j)) ws) =
      wireSingleOperator (e i) (A (e i))*singleProduct A (ws.map e)
    rw [wireLift_mul,wireLift_single,ih]

theorem wireLift_fullSingleBatch {n k : ℕ} (e : Fin k ↪ Fin n)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    wireLift e (fullSingleBatch (fun i => A (e i)))=singleProduct A ((List.finRange k).map e) :=
  wireLift_singleProduct e A _

theorem RegisterGroup.fullSingle_split {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    fullSingleBatch A=G.batch (fun a => fullSingleBatch (fun i => A (G.embedding a i)))*G.idle A := by
  have h : G.batch (fun a => fullSingleBatch (fun i => A (G.embedding a i)))=singleProduct A G.activeWires := by
    unfold RegisterGroup.batch wireFamilyProduct RegisterGroup.activeWires
    generalize G.members=as
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons,List.prod_cons,List.flatMap_cons,singleProduct_append,ih,wireLift_fullSingleBatch]
  rw [h]
  change singleProduct A (List.finRange n)=singleProduct A G.activeWires*singleProduct A G.inactiveWires
  rw [←singleProduct_append]
  exact listProd_map_perm_distinct _ (fun i j h => wireSingleOperator_comm i j h (A i) (A j))
    G.wireLists_perm (List.nodup_finRange _)

private theorem singleProduct_one_of {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (ws : List (Fin n)) (h : ∀ w∈ws, A w=1) : singleProduct A ws=1 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change wireSingleOperator w (A w)*singleProduct A ws=1
    rw [h w List.mem_cons_self,wireSingleOperator_one,ih (fun k hk => h k (List.mem_cons_of_mem w hk)),one_mul]

theorem RegisterGroup.idle_one_of {α : Type*} {n k : ℕ} (G : RegisterGroup α n k)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ w∈G.inactiveWires,A w=1) : G.idle A=1 :=
  singleProduct_one_of A _ h

def childRegisterGroup (r : ℕ) : RegisterGroup (Fin 9) (treeWireCount (r+1)) (treeWireCount r) :=
  ⟨treeChildEmbedding r,List.finRange 9,List.nodup_finRange 9,fun _ _ h => treeChildEmbedding_disjoint r h⟩

theorem childRegisterGroup_batch (r : ℕ)
    (A : Fin 9 → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ) :
    (childRegisterGroup r).batch A=childOperators r A := rfl

theorem childRegisterGroup_active_cover (r : ℕ) (w : Fin (treeWireCount (r+1))) :
    w∈(childRegisterGroup r).activeWires := by
  obtain ⟨k,i,h⟩ := treeChildEmbedding_cover r w
  exact ((childRegisterGroup r).mem_active w).2 ⟨k,by simp [childRegisterGroup],i,h⟩

theorem childOperators_fullSingleBatch (r : ℕ)
    (A : Fin (treeWireCount (r+1)) → Matrix (Fin 2) (Fin 2) ℂ) :
    fullSingleBatch A=childOperators r (fun i => fullSingleBatch (fun w => A (treeChildEmbedding r i w))) := by
  rw [(childRegisterGroup r).fullSingle_split]
  have h : (childRegisterGroup r).idle A=1 :=
    (childRegisterGroup r).idle_one_of A (fun w hw =>
      False.elim (((childRegisterGroup r).mem_inactive w).1 hw (childRegisterGroup_active_cover r w)))
  rw [h,mul_one,childRegisterGroup_batch]
  rfl

/-- A product of single-wire matrices acting only at a specified root
is exactly the corresponding lifted root matrix. -/
theorem fullSingleBatch_single (n : ℕ) (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    fullSingleBatch (fun w => if w=i then A else 1)=wireSingleOperator i A := by
  classical
  ext x y
  rw [fullSingleBatch_apply,wireSingleOperator_apply]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
  simp only [ite_true]
  by_cases h : ∀ j : Fin n, j≠i → x j=y j
  · rw [ite_eq_left h]
    have hp : ∏ j∈Finset.univ \ {i}, (if j=i then A else 1) (x j) (y j)=1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hn : j≠i := fun he => (Finset.mem_sdiff.1 hj).2 (by simp [he])
      rw [ite_eq_right hn,h j hn,Matrix.one_apply_eq]
    rw [hp,mul_one]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j,hji,hxy⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨Finset.mem_univ j,by simpa using hji⟩)
        (by rw [ite_eq_right hji,Matrix.one_apply_ne hxy]),mul_zero]

/-- The local data-root phase operation and the independent witness
preprocessing can be separated using exact tensor multiplication. -/
theorem fullSingleBatch_split_root {r : ℕ}
    (A : Fin (treeWireCount r) → Matrix (Fin 2) (Fin 2) ℂ) :
    fullSingleBatch A =
      wireSingleOperator (treeRoot r) (A (treeRoot r)) *
      fullSingleBatch (fun w => if w=treeRoot r then 1 else A w) := by
  rw [←fullSingleBatch_single,←fullSingleBatch_mul]
  congr 1
  funext w
  by_cases h : w=treeRoot r
  · simp [h]
  · simp [h]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
