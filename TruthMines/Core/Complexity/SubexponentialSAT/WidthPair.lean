module

public import TruthMines.Core.Complexity.SubexponentialSAT.WidthCompute

/-! Compute both seed widths, their concatenated word length, and the
factor seed offset using the actual sizes in the register file. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary

def vWidth : Scalar := 145
def eWidth : Scalar := 146
def seedVLen : Scalar := 147
def seedTotalLen : Scalar := 148
def scheduleFound : Scalar := 149

def seedLenExpr (Q s : ℕ) (w : Scalar) : Expr Scalar Buffer :=
  .binary .mul (.constant Q) (.binary .mul (.constant s) (.reg w))

def widthLengthSetup (Q s : ℕ) : List (Scalar×Expr Scalar Buffer) :=
  [(seedVLen,seedLenExpr Q s vWidth),
    (seedTotalLen,.binary .add (.reg seedVLen) (seedLenExpr Q s eWidth))]

def widthPairCompute (Q s : ℕ) : Stmt Scalar Buffer :=
  .seq (widthCompute variableCount) (.seq (.set vWidth (.reg (widthRoles 1)))
    (.seq (widthCompute factorCount) (.seq (.set eWidth (.reg (widthRoles 1))) (setMany (widthLengthSetup Q s)))))

def widthPairCost (Q s d f : ℕ) : ℕ :=
  widthComputeCost variableCount d+2+widthComputeCost factorCount f+2+setManyCost (widthLengthSetup Q s)

structure WidthPairFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,(∀ j : Fin 5,widthRoles j≠x)→x≠vWidth→x≠eWidth→x≠seedVLen→x≠seedTotalLen→N.scalar x=M.scalar x
  array : N.array=M.array

structure WidthPairData (Q s d f dv de B : ℕ) (M : Registers Scalar Buffer) : Prop where
  bounded : BoundedLanguage.Bounded B M
  variables' : M.scalar variableCount=d
  factors : M.scalar factorCount=f
  vwidth : M.scalar vWidth=dv
  ewidth : M.scalar eWidth=de
  firstLength : M.scalar seedVLen=Q*(s*dv)
  length : M.scalar seedTotalLen=seedPairLength Q s dv de
  vbound : d<2^dv
  ebound : f<2^de
  vpow : 2^dv≤2*(d+1)
  epow : 2^de≤2*(f+1)

theorem widthPairCompute_run (Q s d f B : ℕ) (M : Registers Scalar Buffer)
    (hM : BoundedLanguage.Bounded B M) (hd : M.scalar variableCount=d) (hf : M.scalar factorCount=f)
    (hdB : 2*(d+1)≤B) (hfB : 2*(f+1)≤B)
    (hQ : 1≤Q) (hs : s≤B) (hQB : Q≤B)
    (hLen : Q*(s*(2*(d+1)))+Q*(s*(2*(f+1)))≤B) :
    ∃ N u dv de,u≤widthPairCost Q s d f ∧ Run B (widthPairCompute Q s) M N u ∧
      WidthPairData Q s d f dv de B N ∧ WidthPairFrame M N := by
  obtain ⟨V,t,dv,ht,hV,hVb,hVF,hVW,_,hDV,hDP⟩ := widthCompute_run variableCount M B d hM hd hdB
  let W := V.setScalar vWidth dv
  have hW : Run B (.set vWidth (.reg (widthRoles 1))) V W 2 := by
    simpa only [W,Expr.eval,hVW,Expr.slots] using Run.set V vWidth (.reg (widthRoles 1)) (hVb.scalar _)
  have hWb := hW.bounded hVb
  have hWF : W.scalar factorCount=f := by
    rw [Registers.scalar_set_ne _ (by decide : factorCount≠vWidth),hVF.scalar factorCount (by decide),hf]
  obtain ⟨X,v,de,hv,hX,hXb,hXF,hXW,_,hDE,hEP⟩ := widthCompute_run factorCount W B f hWb hWF hfB
  let Y := X.setScalar eWidth de
  have hY : Run B (.set eWidth (.reg (widthRoles 1))) X Y 2 := by
    simpa only [Y,Expr.eval,hXW,Expr.slots] using Run.set X eWidth (.reg (widthRoles 1)) (hXb.scalar _)
  have hYb := hY.bounded hXb
  have hYV : Y.scalar vWidth=dv := by
    rw [Registers.scalar_set_ne _ (by decide : vWidth≠eWidth),hXF.scalar vWidth (by decide),Registers.scalar_set_same]
  have hYE : Y.scalar eWidth=de := by simp [Y]
  have hPow (n : ℕ) : n≤2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hp : 0<(2:ℕ)^n := by positivity
      omega
  have hDv : dv≤2*(d+1) := (hPow dv).trans hDP
  have hDe : de≤2*(f+1) := (hPow de).trans hEP
  have hFirst : Q*(s*dv)≤Q*(s*(2*(d+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDv)
  have hSecond : Q*(s*de)≤Q*(s*(2*(f+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDe)
  have hTotal : Q*(s*dv)+Q*(s*de)≤B := by omega
  have hVSmall : s*dv≤B := (Nat.le_mul_of_pos_left _ (by omega : 0<Q)).trans (by omega)
  have hESmall : s*de≤B := (Nat.le_mul_of_pos_left _ (by omega : 0<Q)).trans (by omega)
  let N := setManyState (widthLengthSetup Q s) Y
  have hG : setManyGood B (widthLengthSetup Q s) Y := by
    simp (disch := decide) only [widthLengthSetup,seedLenExpr,setManyGood,Expr.Good,Expr.eval,Op.eval,Registers.scalar_set_ne,
      Registers.scalar_set_same,hYV,hYE]
    exact ⟨⟨hQB,⟨hs,by omega,hVSmall⟩,by omega⟩,⟨by omega,⟨hQB,⟨hs,by omega,hESmall⟩,by omega⟩,hTotal⟩,trivial⟩
  have hN : Run B (setMany (widthLengthSetup Q s)) Y N (setManyCost (widthLengthSetup Q s)) := setMany_run _ _ _ hG
  have hNb := hN.bounded hYb
  have hNF : WidthPairFrame M N := by
    refine ⟨?_,?_⟩
    · intro x hx h1 h2 h3 h4
      have hNo : ¬(setMany (widthLengthSetup Q s)).writesScalar x := by
        rw [setMany_writesScalar]
        rintro ⟨e,he⟩
        simp only [widthLengthSetup,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
        rcases he with ⟨he,_⟩|⟨he,_⟩
        · exact h3 he
        · exact h4 he
      exact (hN.scalar_preserved x hNo).trans ((Registers.scalar_set_ne _ h2 _).trans
        ((hXF.scalar x hx).trans ((Registers.scalar_set_ne _ h1 _).trans (hVF.scalar x hx))))
    · funext a
      exact (hN.array_preserved a (setMany_writesArray _ _)).trans ((congrFun hXF.array a).trans (congrFun hVF.array a))
  refine ⟨N,t+(2+(v+(2+setManyCost (widthLengthSetup Q s)))),dv,de,by unfold widthPairCost; omega,
    Run.seq hV (Run.seq hW (Run.seq hX (Run.seq hY hN))),?_,hNF⟩
  refine ⟨hNb,(hNF.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd,
    (hNF.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hf,?_,?_,?_,?_,hDV,hDE,hDP,hEP⟩
  all_goals simp (disch := decide) only [N,widthLengthSetup,seedLenExpr,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne,
    Registers.scalar_set_same,hYV,hYE,seedPairLength]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
