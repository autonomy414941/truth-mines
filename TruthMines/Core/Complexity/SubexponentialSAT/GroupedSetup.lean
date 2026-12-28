module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafSource

/-! Compute the copy budget, Hasse interpolation order, and linear
prime cutoff directly from the input's genuine runtime counts. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary

def interpolationOrder (Q R m : ℕ) : ℕ := m*(2*R)/Q+1

theorem interpolationOrder_pos (Q R m : ℕ) : 0 < interpolationOrder Q R m := by unfold interpolationOrder; exact Nat.succ_pos _

theorem interpolationOrder_degree {Q R m : ℕ} (hQ : 0<Q) : m*(2*R)<Q*interpolationOrder Q R m := by
  have hMod := Nat.mod_lt (m*(2*R)) hQ
  have hDiv := Nat.mod_add_div (m*(2*R)) Q
  unfold interpolationOrder
  rw [Nat.mul_add,Nat.mul_one]
  omega

def copiesExpr (Q g : ℕ) : Expr Scalar Buffer :=
  .binary .add (.binary .div (.binary .mul (.constant 2) (.reg incidenceCount)) (.constant ((g*g)^Q))) (.constant 1)

def orderExpr (Q R : ℕ) : Expr Scalar Buffer :=
  .binary .add (.binary .div (.binary .mul (.reg incidenceCount) (.constant (2*R))) (.constant Q)) (.constant 1)

def cutoffExpr (c : ℕ) : Expr Scalar Buffer :=
  .binary .mul (.constant c) (.binary .add (.reg variableCount) (.constant 1))

def groupedSetup (Q g R c : ℕ) : List (Scalar×Expr Scalar Buffer) :=
  [(copies,copiesExpr Q g),(polyLength,orderExpr Q R),(primeLimit,cutoffExpr c)]

structure SizeSetupBounds (Q g R c d m B : ℕ) : Prop where
  boundTwo : 2≤B
  boundD : (g*g)^Q≤B
  boundQ : Q≤B
  boundR : 2*R≤B
  boundInc : 2*m≤B
  boundDegree : m*(2*R)≤B
  boundCopies : copyBudget Q g m≤B
  boundOrder : interpolationOrder Q R m≤B
  boundC : c≤B
  boundD1 : d+1≤B
  boundCutoff : c*(d+1)≤B

structure GroupedSetupData {d k Q g R c B : ℕ} (G : ClauseFamily (Fin d×Bool))
    (M : Registers Scalar Buffer) : Prop where
  bitmapData : BitmapSource (k:=k) G B M
  copies' : M.scalar copies=copyBudget Q g (Fintype.card (LiteralIndex G))
  length : M.scalar polyLength=interpolationOrder Q R (Fintype.card (LiteralIndex G))
  cutoff : M.scalar primeLimit=c*(d+1)

theorem groupedSetup_run {d k Q g R c B : ℕ} {G : ClauseFamily (Fin d×Bool)} (M : Registers Scalar Buffer)
    (h : BitmapSource (k:=k) G B M) (hB : SizeSetupBounds Q g R c d (Fintype.card (LiteralIndex G)) B) :
    ∃ N,Run B (setMany (groupedSetup Q g R c)) M N (setManyCost (groupedSetup Q g R c)) ∧ GroupedSetupData (k:=k) (Q:=Q) (g:=g) (R:=R) (c:=c) (B:=B) G N := by
  let m := Fintype.card (LiteralIndex G)
  let N := setManyState (groupedSetup Q g R c) M
  have hmB : m≤B := by dsimp only [m]; rw [← h.count]; exact h.leaf.bounded.scalar _
  have hdB : d≤B := h.leaf.variables' ▸ h.leaf.bounded.scalar _
  have h1 : 1≤B := by have := hB.boundTwo; omega
  have hG : setManyGood B (groupedSetup Q g R c) M := by
    simp (disch := decide) only [groupedSetup,copiesExpr,orderExpr,cutoffExpr,setManyGood,Expr.Good,Expr.eval,Op.eval,
      Registers.scalar_set_ne,h.count,h.leaf.variables']
    exact ⟨⟨⟨⟨hB.boundTwo,hmB,hB.boundInc⟩,hB.boundD,(Nat.div_le_self _ _).trans hB.boundInc⟩,h1,hB.boundCopies⟩,
      ⟨⟨⟨hmB,hB.boundR,hB.boundDegree⟩,hB.boundQ,(Nat.div_le_self _ _).trans hB.boundDegree⟩,h1,hB.boundOrder⟩,
      ⟨hB.boundC,⟨hdB,h1,hB.boundD1⟩,hB.boundCutoff⟩,trivial⟩
  have hN : Run B (setMany (groupedSetup Q g R c)) M N (setManyCost (groupedSetup Q g R c)) := setMany_run _ _ _ hG
  have hNb := hN.bounded h.leaf.bounded
  have hSc (x : Scalar) (h1 : x≠copies) (h2 : x≠polyLength) (h3 : x≠primeLimit) : N.scalar x=M.scalar x := by
    simp only [N,groupedSetup,setManyState,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2,Registers.scalar_set_ne _ h3]
  have hFrame : LeafFrame M N := by
    refine ⟨?_,rfl⟩
    intro x hx
    simp only [leafScalars,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact hSc _ (by decide) (by decide) (by decide)
  refine ⟨N,hN,⟨h.reframe hNb hFrame (hSc _ (by decide) (by decide) (by decide)) rfl,?_,?_,?_⟩⟩
  all_goals simp (disch := decide) only [N,groupedSetup,copiesExpr,orderExpr,cutoffExpr,setManyState,Expr.eval,Op.eval,
    Registers.scalar_set_ne,Registers.scalar_set_same,h.count,h.leaf.variables',copyBudget,interpolationOrder]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
