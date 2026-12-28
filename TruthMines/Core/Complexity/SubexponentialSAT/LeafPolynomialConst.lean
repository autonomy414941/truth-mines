module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafClauseLoop

/-! Overwrite an allocated coefficient array with a scalar constant
polynomial. Reusable for the nested unit and zero accumulators. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial
open scoped Polynomial

def constIndex : Scalar := 44
def constRem : Scalar := 45

def constantSetup : List (Scalar×Expr Scalar Buffer) := [(constIndex,.constant 0),(constRem,.reg polyLength)]
def constantExpr (src : Scalar) : Expr Scalar Buffer :=
  .binary .mul (.binary .eq (.reg constIndex) (.constant 0)) (.reg src)

def constantFill (dst : Buffer) (src : Scalar) : Stmt Scalar Buffer :=
  .seq (setMany constantSetup) (fillRange constIndex constRem one dst (constantExpr src))

def constantCost (src : Scalar) (J : ℕ) : ℕ :=
  setManyCost constantSetup+((constantExpr src).slots+11)*J+1

theorem constantFill_run {p J B : ℕ} [Fact p.Prime] (dst : Buffer) (src : Scalar)
    (z : ZMod p) (M : Registers Scalar Buffer) (hM : BoundedLanguage.Bounded B M)
    (hLen : M.scalar polyLength=J) (hOne : M.scalar one=1) (hZ : M.scalar src=z.val)
    (hDst : (M.array dst).length=J) (hsi : src≠constIndex) (hsr : src≠constRem) :
    ∃ N u,u≤constantCost src J ∧ Run B (constantFill dst src) M N u ∧
      BoundedLanguage.Bounded B N ∧ FillFrame constIndex constRem dst M N ∧
      Coeffs J (Polynomial.C z) (N.array dst) := by
  let V := (M.setScalar constIndex 0).setScalar constRem J
  have hSetup : setManyGood B constantSetup M := by
    change 0≤B ∧ (M.setScalar constIndex 0).scalar polyLength≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : polyLength≠constIndex)]
    exact ⟨Nat.zero_le _,hM.scalar _,trivial⟩
  have hV1 : Run B (setMany constantSetup) M V (setManyCost constantSetup) := by
    simpa only [constantSetup,V,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : polyLength≠constIndex),hLen] using
      setMany_run constantSetup M B hSetup
  have hV := hV1.bounded hM
  have hF (s : Scalar) (hi : s≠constIndex) (hr : s≠constRem) : V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ hi,Registers.scalar_set_ne _ hr]
  have hVI : V.scalar constIndex=0 := by simp [V,Registers.scalar_set_ne _ (by decide : constIndex≠constRem)]
  have hVR : V.scalar constRem=J := by simp [V]
  obtain ⟨N,u,hu,hN,hNb,hNF,hC⟩ := fillRange_run constIndex constRem one dst (by decide) (by decide) (by decide)
    (constantExpr src) B (fun j : Fin J => ((Polynomial.C z).coeff j.val).val) V hV hVI hVR
    ((hF one (by decide) (by decide)).trans hOne) hDst (by
      intro j W hW hf hI _ _
      have h1 : 1≤B := ((hf.scalar one (by decide) (by decide)).trans ((hF one (by decide) (by decide)).trans hOne)) ▸ hW.scalar one
      have hEq := eq_good (A:=Buffer) (.reg constIndex) (.constant 0) W B (hW.scalar _) (Nat.zero_le _) h1
      have hEqV : (Expr.binary .eq (.reg constIndex) (.constant 0) : Expr Scalar Buffer).eval W =
          if j.val=0 then 1 else 0 := by simp [Expr.eval,Op.eval,hI]
      have hSrc := ((hf.scalar src hsi hsr).trans (hF src hsi hsr)).trans hZ
      have hB : (Expr.binary .eq (.reg constIndex) (.constant 0) : Expr Scalar Buffer).eval W≤1 := by rw [hEqV]; split <;> omega
      refine ⟨⟨hEq,hW.scalar _,?_⟩,?_⟩
      · change (Expr.binary .eq (.reg constIndex) (.constant 0) : Expr Scalar Buffer).eval W*W.scalar src≤B
        exact (Nat.mul_le_mul hB (hW.scalar _)).trans (by simp)
      · change (Expr.binary .eq (.reg constIndex) (.constant 0) : Expr Scalar Buffer).eval W*W.scalar src=_
        rw [hEqV,hSrc]
        by_cases hj : j.val=0 <;> simp [hj,Polynomial.coeff_C])
  exact ⟨N,setManyCost constantSetup+u,by unfold constantCost; omega,Run.seq hV1 hN,hNb,
    ⟨fun s hi hr => (hNF.scalar s hi hr).trans (hF s hi hr),fun a ha => hNF.array a ha⟩,ArraySpec.coeffs hC⟩

theorem constant_source {M N : Registers Scalar Buffer} {dst : Buffer}
    (hf : FillFrame constIndex constRem dst M N) (hd : ∀ a∈sourceArrays,a≠dst) :
    StaticFrame M N := by
  refine ⟨?_,fun a ha => hf.array a (hd a ha)⟩
  intro s hs
  apply hf.scalar
  all_goals
    simp only [sourceScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
