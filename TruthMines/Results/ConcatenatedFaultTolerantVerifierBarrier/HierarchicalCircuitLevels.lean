module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.HierarchicalFaultTolerance

/-! Breadth-first physical encoding, independent leaf operations and
reverse breadth-first physical decoding equal the recursive
hierarchical circuit. Products on distinct child registers are
regrouped only by exact disjoint-wire commutation identities. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

universe u

theorem wireFamilyProduct_mul {α : Type*} {n : ℕ} {d : α → ℕ}
    (e : ∀ a, Fin (d a) ↪ Fin n)
    (A B : ∀ a, Matrix (ABNOut (d a)) (ABNOut (d a)) ℂ)
    (hd : WireFamilyDisjoint e) (as : List α) (hn : as.Nodup) :
    wireFamilyProduct e (fun a => A a*B a) as =
      wireFamilyProduct e A as * wireFamilyProduct e B as := by
  unfold wireFamilyProduct
  simp only [wireLift_mul]
  symm
  exact listProd_map_mul _ _ _ hn (fun a b h => wireLift_comm_disjoint (hd a b h) (A a) (B b))

theorem wireFamilyProduct_one {α : Type*} {n : ℕ} {d : α → ℕ}
    (e : ∀ a, Fin (d a) ↪ Fin n) (as : List α) :
    wireFamilyProduct e (fun _ => 1) as=1 := by
  unfold wireFamilyProduct
  simp [wireLift_one]

theorem wireLift_familyProduct {α : Type*} {n k : ℕ} {d : α → ℕ}
    (E : Fin k ↪ Fin n) (e : ∀ a, Fin (d a) ↪ Fin k)
    (A : ∀ a, Matrix (ABNOut (d a)) (ABNOut (d a)) ℂ) (as : List α) :
    wireLift E (wireFamilyProduct e A as)=
      wireFamilyProduct (fun a => (e a).trans E) A as := by
  induction as with
  | nil => exact wireLift_one _
  | cons a as ih =>
    change wireLift E (wireLift (e a) (A a)*wireFamilyProduct e A as) = _
    rw [wireLift_mul,wireLift_nested,ih]
    rfl

def childOperators (r : ℕ)
    (A : Fin 9 → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ) :
    Matrix (ABNOut (treeWireCount (r+1))) (ABNOut (treeWireCount (r+1))) ℂ :=
  wireFamilyProduct (d:=fun _ => treeWireCount r) (treeChildEmbedding r) A (List.finRange 9)

theorem childOperators_mul (r : ℕ)
    (A B : Fin 9 → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ) :
    childOperators r (fun i => A i*B i)=childOperators r A*childOperators r B :=
  wireFamilyProduct_mul _ A B (fun _ _ h => treeChildEmbedding_disjoint r h)
    _ (List.nodup_finRange 9)

theorem childOperators_one (r : ℕ) : childOperators r (fun _ => 1)=1 :=
  wireFamilyProduct_one _ _

/-- Physical encoder operators at one depth from the current root. -/
def HierarchicalCircuit.levelPre {Ω : Type u} :
    {r : ℕ} → {T : FaultRectangle Ω 9 r} → HierarchicalCircuit T → ℕ →
      Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ
  | _, _, .leaf _ _, _ => 1
  | _, _, .node _ _ pre _ _,0 => wireLift (treeFrameEmbedding _) pre
  | _, _, .node _ _ _ _ children,k+1 =>
    childOperators _ (fun i => (children i).levelPre k)

/-- Reverse physical decoder operators at one depth. -/
def HierarchicalCircuit.levelPost {Ω : Type u} :
    {r : ℕ} → {T : FaultRectangle Ω 9 r} → HierarchicalCircuit T → ℕ →
      Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ
  | _, _, .leaf _ _, _ => 1
  | _, _, .node _ _ _ post _,0 => wireLift (treeFrameEmbedding _) post
  | _, _, .node _ _ _ _ children,k+1 =>
    childOperators _ (fun i => (children i).levelPost k)

def HierarchicalCircuit.middle {Ω : Type u} :
    {r : ℕ} → {T : FaultRectangle Ω 9 r} → HierarchicalCircuit T →
      Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ
  | _, _, .leaf _ A => A
  | _, _, .node _ _ _ _ children => childOperators _ (fun i => (children i).middle)

def HierarchicalCircuit.entrancePrefix {Ω : Type u} {r : ℕ} {T : FaultRectangle Ω 9 r}
    (d : HierarchicalCircuit T) : ℕ → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ
  | 0 => 1
  | s+1 => d.levelPre s * d.entrancePrefix s

def HierarchicalCircuit.exitPrefix {Ω : Type u} {r : ℕ} {T : FaultRectangle Ω 9 r}
    (d : HierarchicalCircuit T) : ℕ → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ
  | 0 => 1
  | s+1 => d.exitPrefix s * d.levelPost s

theorem entrancePrefix_node {Ω : Type u} {r : ℕ} (S : Finset Ω) (C : Fin 9 → FaultRectangle Ω 9 r)
    (pre post : Matrix (ABNOut 9) (ABNOut 9) ℂ) (children : ∀ i, HierarchicalCircuit (C i)) (s : ℕ) :
    (HierarchicalCircuit.node S C pre post children).entrancePrefix (s+1) =
      childOperators r (fun i => (children i).entrancePrefix s)*wireLift (treeFrameEmbedding r) pre := by
  induction s with
  | zero =>
    change wireLift _ pre*1=childOperators r (fun _ => 1)*wireLift _ pre
    rw [childOperators_one,one_mul,mul_one]
  | succ s ih =>
    change childOperators r (fun i => (children i).levelPre s)*
      (HierarchicalCircuit.node S C pre post children).entrancePrefix (s+1) = _
    rw [ih,←mul_assoc,←childOperators_mul]
    rfl

theorem exitPrefix_node {Ω : Type u} {r : ℕ} (S : Finset Ω) (C : Fin 9 → FaultRectangle Ω 9 r)
    (pre post : Matrix (ABNOut 9) (ABNOut 9) ℂ) (children : ∀ i, HierarchicalCircuit (C i)) (s : ℕ) :
    (HierarchicalCircuit.node S C pre post children).exitPrefix (s+1) =
      wireLift (treeFrameEmbedding r) post*childOperators r (fun i => (children i).exitPrefix s) := by
  induction s with
  | zero =>
    change 1*wireLift _ post=wireLift _ post*childOperators r (fun _ => 1)
    rw [childOperators_one,one_mul,mul_one]
  | succ s ih =>
    change (HierarchicalCircuit.node S C pre post children).exitPrefix (s+1)*
      childOperators r (fun i => (children i).levelPost s) = _
    rw [ih,mul_assoc,←childOperators_mul]
    rfl

/-- The full temporal level schedule equals the recursive operator
used in the coherent fault-tolerance theorem. -/
theorem HierarchicalCircuit.operator_eq_levels {Ω : Type u} {r : ℕ}
    {T : FaultRectangle Ω 9 r} (d : HierarchicalCircuit T) :
    d.operator=d.exitPrefix r*d.middle*d.entrancePrefix r := by
  induction d with
  | leaf S A =>
    change A=1*A*1
    simp
  | @node r S C pre post children ih =>
    rw [exitPrefix_node,entrancePrefix_node]
    change wireLift (treeFrameEmbedding r) post*childOperators r (fun i => (children i).operator)*
      wireLift (treeFrameEmbedding r) pre =
        wireLift (treeFrameEmbedding r) post*childOperators r (fun i => (children i).exitPrefix r)*
          childOperators r (fun i => (children i).middle)*
          (childOperators r (fun i => (children i).entrancePrefix r)*wireLift (treeFrameEmbedding r) pre)
    simp_rw [ih]
    simp only [childOperators_mul,mul_assoc]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
