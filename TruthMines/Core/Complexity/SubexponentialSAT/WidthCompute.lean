module

public import TruthMines.Core.Complexity.SubexponentialSAT.ColorCompute
public import TruthMines.Core.Complexity.SubexponentialSAT.BitWidth

/-! Logarithmic seed widths are computed from the actual runtime
numbers of variable and factor codes, not embedded in the finite control. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression

def widthRoles : BitWidth.Roles Scalar where
  toFun := ![183,184,185,186,187]
  inj' := by decide

def widthSetup (src : Scalar) : List (Scalar×Expr Scalar Buffer) :=
  [(widthRoles 0,.reg src),(widthRoles 1,.constant 0),(widthRoles 2,.constant 1),
    (widthRoles 3,.constant 2),(widthRoles 4,.constant 1)]

def widthCompute (src : Scalar) : Stmt Scalar Buffer :=
  .seq (setMany (widthSetup src)) (.primitive (BitWidth.loop widthRoles))

def widthComputeCost (src : Scalar) (n : ℕ) : ℕ := setManyCost (widthSetup src)+4*n+1

structure WidthFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,(∀ j : Fin 5,widthRoles j≠x)→N.scalar x=M.scalar x
  array : N.array=M.array

theorem widthCompute_run (src : Scalar) (M : Registers Scalar Buffer) (B n : ℕ)
    (hM : BoundedLanguage.Bounded B M) (hn : M.scalar src=n) (hB : 2*(n+1)≤B) :
    ∃ N u w,u≤widthComputeCost src n ∧ Run B (widthCompute src) M N u ∧
      BoundedLanguage.Bounded B N ∧ WidthFrame M N ∧ N.scalar (widthRoles 1)=w ∧
      N.scalar (widthRoles 2)=2^w ∧ n < 2^w ∧ 2^w≤2*(n+1) := by
  let V := setManyState (widthSetup src) M
  have hG : setManyGood B (widthSetup src) M := ⟨hM.scalar _,Nat.zero_le _,by change 1≤B; omega,by change 2≤B; omega,by change 1≤B; omega,trivial⟩
  have hV : Run B (setMany (widthSetup src)) M V (setManyCost (widthSetup src)) := setMany_run _ _ _ hG
  have hVb := hV.bounded hM
  have hV0 : V.scalar (widthRoles 0)=n := by
    simp (disch := decide) only [V,widthSetup,setManyState,Expr.eval,Registers.scalar_set_same,Registers.scalar_set_ne,hn]
  have hV1 : V.scalar (widthRoles 1)=0 := by
    simp (disch := decide) only [V,widthSetup,setManyState,Expr.eval,Registers.scalar_set_same,Registers.scalar_set_ne]
  have hV2 : V.scalar (widthRoles 2)=1 := by
    simp (disch := decide) only [V,widthSetup,setManyState,Expr.eval,Registers.scalar_set_same,Registers.scalar_set_ne]
  have hV3 : V.scalar (widthRoles 3)=2 := by
    simp (disch := decide) only [V,widthSetup,setManyState,Expr.eval,Registers.scalar_set_same,Registers.scalar_set_ne]
  have hV4 : V.scalar (widthRoles 4)=1 := by
    simp (disch := decide) only [V,widthSetup,setManyState,Expr.eval,Registers.scalar_set_same]
  obtain ⟨N,u,w,hu,hN,hNb,hW,hP,hLT,hPow⟩ := BitWidth.initial_run widthRoles V B n hB hVb hV0 hV1 hV2 hV3 hV4
  refine ⟨N,setManyCost (widthSetup src)+u,w,by unfold widthComputeCost; omega,Run.seq hV (Run.primitive hN hNb),hNb,?_,hW,hP,hLT,hPow⟩
  refine ⟨?_,?_⟩
  · intro x hx
    have hNo : ¬(BitWidth.loop (A:=Buffer) widthRoles).writesScalar x := by
      simp [BitWidth.loop,BitWidth.step,BoundedLanguage.Cmd.writesScalar,hx 0,hx 1,hx 2]
    have hSet : ¬(setMany (widthSetup src)).writesScalar x := by
      rw [setMany_writesScalar]
      rintro ⟨e,he⟩
      simp only [widthSetup,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
      rcases he with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
      all_goals first | exact hx 0 he.symm | exact hx 1 he.symm | exact hx 2 he.symm | exact hx 3 he.symm | exact hx 4 he.symm
    exact (hN.scalar_preserved x hNo).trans (hV.scalar_preserved x hSet)
  · funext a
    exact (hN.array_preserved a (by simp [BitWidth.loop,BitWidth.step,BoundedLanguage.Cmd.writesArray])).trans
      (hV.array_preserved a (setMany_writesArray _ _))

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
