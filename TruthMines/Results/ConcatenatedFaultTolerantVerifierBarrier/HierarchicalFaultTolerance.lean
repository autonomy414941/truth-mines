module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.HierarchicalTransfer

/-! Coherent fault tolerance on the actual hierarchical Hilbert space
of all data/witness wires. The environment-conditioned effective
matrices arise from the actual physical matrix entries proved in
the preceding module. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

universe u

/-- Hierarchical quantum circuit with the exact pre/post frame
operators at internal nodes and arbitrary physical data/witness
pair operators at leaves. It is indexed by the same real fault tree. -/
inductive HierarchicalCircuit {Ω : Type u} : {r : ℕ} → FaultRectangle Ω 9 r → Type u
  | leaf (S : Finset Ω) (A : Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ) :
      HierarchicalCircuit (.leaf S)
  | node {r : ℕ} (S : Finset Ω) (C : Fin 9 → FaultRectangle Ω 9 r)
      (pre post : Matrix (ABNOut 9) (ABNOut 9) ℂ)
      (children : ∀ i, HierarchicalCircuit (C i)) :
      HierarchicalCircuit (.node S C)

def HierarchicalCircuit.operator {Ω : Type u} :
    {r : ℕ} → {T : FaultRectangle Ω 9 r} → HierarchicalCircuit T →
      Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ
  | _, _, .leaf _ A => A
  | _, _, .node _ _ pre post children =>
    treeNodeOperator _ pre post (fun i => (children i).operator)

/-- Transfer data of an actual circuit at specified full-register
input/output configurations. -/
def HierarchicalCircuit.transferData {Ω : Type u} :
    {r : ℕ} → {T : FaultRectangle Ω 9 r} → HierarchicalCircuit T →
      ABNOut (treeWireCount r) → ABNOut (treeWireCount r) → CoherentRectangleData T
  | _, _, .leaf S A,x,y => .leaf S (treeEffective A x y)
  | _, _, .node S C pre post children,x,y =>
    .node S C pre post (parentFrameEnvironment _ x y)
      (fun i => (children i).transferData (wireSlice (treeChildEmbedding _ i) x)
        (wireSlice (treeChildEmbedding _ i) y))

theorem HierarchicalCircuit.effective_eq {Ω : Type u} {r : ℕ}
    {T : FaultRectangle Ω 9 r} (d : HierarchicalCircuit T)
    (x y : ABNOut (treeWireCount r)) :
    treeEffective d.operator x y=(d.transferData x y).transfer := by
  induction d with
  | leaf S A => rfl
  | @node r S C pre post children ih =>
    rw [HierarchicalCircuit.operator,treeEffective_node]
    change frameTransferMatrix pre post (parentFrameEnvironment r x y)
      (fun k => treeEffective (children k).operator (wireSlice (treeChildEmbedding r k) x)
        (wireSlice (treeChildEmbedding r k) y)) =
      frameTransferMatrix pre post (parentFrameEnvironment r x y)
        (fun k => ((children k).transferData (wireSlice (treeChildEmbedding r k) x)
          (wireSlice (treeChildEmbedding r k) y)).transfer)
    congr 1
    funext k
    exact ih k _ _

/-- Local clean conditions derived from the actual physical
preactivation and active-gate fault rectangles. -/
def HierarchicalCircuit.cleanCompatible {Ω : Type u} (F : Ω → Prop) (z : Fin 2) :
    {r : ℕ} → {T : FaultRectangle Ω 9 r} → HierarchicalCircuit T →
      ABNOut (treeWireCount r) → ABNOut (treeWireCount r) → Prop
  | _, _, .leaf S A,x,y =>
    (¬∃ loc∈S,F loc) → ∃ c : ℂ, treeEffective A x y=c • frameIdealZ z
  | _, _, .node S _ pre post children,x,y =>
    ((¬∃ loc∈S,F loc) → pre=frameEncoder ∧ post=frameDecoder ∧
      (parentFrameEnvironment _ x y).input=0) ∧
    ∀ i, (children i).cleanCompatible F z (wireSlice (treeChildEmbedding _ i) x)
      (wireSlice (treeChildEmbedding _ i) y)

theorem HierarchicalCircuit.cleanCompatible_transfer {Ω : Type u} (F : Ω→Prop) (z : Fin 2)
    {r : ℕ} {T : FaultRectangle Ω 9 r} (d : HierarchicalCircuit T)
    (x y : ABNOut (treeWireCount r)) (h : d.cleanCompatible F z x y) :
    (d.transferData x y).localCompatible F z := by
  induction d with
  | leaf S A => exact h
  | @node r S C pre post children ih =>
    exact ⟨h.1,fun i => ih i _ _ (h.2 i)⟩

/-- General full-depth coherent root recovery with arbitrary physical
bad subcircuits, exact environment independence, and no bound on
the total number of faulty locations or leaves. -/
theorem HierarchicalCircuit.operator_good {Ω : Type u} (F : Ω→Prop) (z : Fin 2)
    {r : ℕ} {T : FaultRectangle Ω 9 r} (d : HierarchicalCircuit T)
    (x y : ABNOut (treeWireCount r)) (hc : d.cleanCompatible F z x y) (hg : ¬T.bad F) :
    ∃ c : ℂ, treeEffective d.operator x y=c • frameIdealZ z := by
  rw [d.effective_eq]
  exact (d.transferData x y).transfer_good F z (d.cleanCompatible_transfer F z x y hc) hg

/-- In particular no wrong retained bit can occur in the support, for
any input/output environments that satisfy the local clean conditions. -/
theorem HierarchicalCircuit.wrongRoot_zero {Ω : Type u} (F : Ω→Prop) (z : Fin 2)
    {r : ℕ} {T : FaultRectangle Ω 9 r} (d : HierarchicalCircuit T)
    (x y : ABNOut (treeWireCount r)) (hc : d.cleanCompatible F z x y) (hg : ¬T.bad F)
    (h : y (treeRoot r)≠x (treeRoot r)) :
    d.operator y x=0 := by
  obtain ⟨c,hc'⟩ := d.operator_good F z x y hc hg
  have he := congrFun (congrFun hc' (y (treeRoot r))) (x (treeRoot r))
  have hx : treeSetRoot x (x (treeRoot r))=x := by
    funext k; by_cases hk : k=treeRoot r
    · subst k; exact treeSetRoot_at x _
    · exact Function.update_of_ne hk _ _
  have hy : treeSetRoot y (y (treeRoot r))=y := by
    funext k; by_cases hk : k=treeRoot r
    · subst k; exact treeSetRoot_at y _
    · exact Function.update_of_ne hk _ _
  change d.operator (treeSetRoot y (y (treeRoot r))) (treeSetRoot x (x (treeRoot r))) =
    (c • frameIdealZ z) (y (treeRoot r)) (x (treeRoot r)) at he
  rw [hx,hy,Matrix.smul_apply,smul_eq_mul,frameIdealZ_apply,ite_eq_right h,mul_zero] at he
  exact he

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
