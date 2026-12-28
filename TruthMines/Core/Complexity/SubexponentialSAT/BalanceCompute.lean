module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleGood
public import TruthMines.Core.Complexity.SubexponentialSAT.BalanceScan

/-! Native integer test of a complete bucket-count table. The test
multiplies each count by a fixed integer and compares it against
the runtime upper bound; it does not evaluate probabilities. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression

def balanceRoles : BalanceScan.Roles Scalar where
  toFun := ![213,214,215,216,217,218]
  inj' := by decide

def balanceUpper : Scalar := 219
def incidenceBalanceFlag : Scalar := 220

def balanceSetup (n m : ℕ) : List (Scalar×Expr Scalar Buffer) :=
  [(balanceRoles 0,.constant 0),(balanceRoles 1,.constant n),(balanceRoles 2,.constant 1),
    (balanceRoles 3,.constant 1),(balanceRoles 4,.constant m),(balanceRoles 5,.reg balanceUpper)]

def balanceCompute (n m : ℕ) (cnt : Buffer) : Stmt Scalar Buffer :=
  .seq (setMany (balanceSetup n m)) (BalanceScan.loop balanceRoles cnt)

def balanceComputeCost (n m : ℕ) : ℕ := setManyCost (balanceSetup n m)+21*n+1

structure BalanceFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,(∀ j : Fin 6,balanceRoles j≠x)→N.scalar x=M.scalar x
  array : N.array=M.array

theorem balanceCompute_run {n m c B : ℕ} (cnt : Buffer) (f : Fin n→ℕ)
    (M : Registers Scalar Buffer) (hM : BoundedLanguage.Bounded B M) (hc : M.scalar balanceUpper=c)
    (hA : ArraySpec f (M.array cnt)) (hn : n≤B) (hm : m≤B) (h1 : 1≤B)
    (hCap : ∀ i,f i*m≤B) :
    ∃ N u,u≤balanceComputeCost n m ∧ Run B (balanceCompute n m cnt) M N u ∧
      BoundedLanguage.Bounded B N ∧ BalanceFrame M N ∧
      N.scalar (balanceRoles 3)=(if ∀ i,f i*m≤c then 1 else 0) := by
  let V := setManyState (balanceSetup n m) M
  have hG : setManyGood B (balanceSetup n m) M := by
    simp (disch := decide) only [balanceSetup,setManyGood,Expr.Good,Expr.eval,Registers.scalar_set_ne]
    exact ⟨Nat.zero_le _,hn,h1,h1,hm,hM.scalar _,trivial⟩
  have hV : Run B (setMany (balanceSetup n m)) M V (setManyCost (balanceSetup n m)) := setMany_run _ _ _ hG
  have hVb := hV.bounded hM
  have hVI : V.scalar (balanceRoles 0)=0 := by
    simp (disch := decide) only [V,balanceSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
  have hVR : V.scalar (balanceRoles 1)=n := by
    simp (disch := decide) only [V,balanceSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
  have hVD : BalanceScan.Data balanceRoles cnt f m c V B 0 := by
    refine ⟨hVb,hA,hCap,?_,?_,?_,?_⟩
    · simp (disch := decide) only [V,balanceSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
    · simp (disch := decide) only [V,balanceSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
    · simp (disch := decide) only [V,balanceSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hc]
    · have hPre : BalanceScan.goodPrefix f m c 0 := by intro i hi; omega
      simp (disch := decide) only [V,balanceSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hPre,ite_true]
  obtain ⟨N,u,hu,hN,hND,_⟩ := BalanceScan.loop_run balanceRoles cnt f m c V B hVI hVR hVD
  refine ⟨N,setManyCost (balanceSetup n m)+u,by unfold balanceComputeCost; omega,Run.seq hV hN,hND.bounded,?_,?_⟩
  · refine ⟨?_,?_⟩
    · intro x hx
      have hNo : ¬(BalanceScan.loop balanceRoles cnt).writesScalar x := by
        simp [BalanceScan.loop,BoundedLanguage.Expression.forRange,rangeBody,BalanceScan.step,Stmt.writesScalar,hx 0,hx 1,hx 3]
      have hSet : ¬(setMany (balanceSetup n m)).writesScalar x := by
        rw [setMany_writesScalar]
        rintro ⟨e,he⟩
        simp only [balanceSetup,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
        rcases he with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
        all_goals first | exact hx 0 he.symm | exact hx 1 he.symm | exact hx 2 he.symm | exact hx 3 he.symm | exact hx 4 he.symm | exact hx 5 he.symm
      exact (hN.scalar_preserved x hNo).trans (hV.scalar_preserved x hSet)
    · funext a
      exact (hN.array_preserved a (by simp [BalanceScan.loop,BoundedLanguage.Expression.forRange,rangeBody,BalanceScan.step,Stmt.writesArray])).trans
        (hV.array_preserved a (setMany_writesArray _ _))
  · rw [hND.acc]
    have hEq : BalanceScan.goodPrefix f m c n ↔ ∀ i,f i*m≤c := ⟨fun h i => h i i.isLt,fun h i _ => h i⟩
    simp only [hEq]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
