module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafJetTable
public import TruthMines.Core.Complexity.SubexponentialSAT.FiniteResidueCount
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularTriangular
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPower

/-! Truncated linear factors for finite Hasse interpolation. All
coefficients, including the case of length one, are written in the
actual register machine. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial
open scoped Polynomial

def interpDivisor : Buffer := 30
def interpLinear : Buffer := 31
def interpScratch : Buffer := 32
def interpTarget : Buffer := 33
def interpSolution : Buffer := 34

def interpShift : Scalar := 110
def interpNeg : Scalar := 111
def interpOutside : Scalar := 112
def interpRepeat : Scalar := 113
def interpRem : Scalar := 114
def interpInverse : Scalar := 115

def linearExpr (src : Scalar) : Expr Scalar Buffer :=
  .binary .add (constantExpr src) (.binary .eq (.reg constIndex) (.constant 1))

def linearFill (dst : Buffer) (src : Scalar) : Stmt Scalar Buffer :=
  .seq (setMany constantSetup) (fillRange constIndex constRem one dst (linearExpr src))

def linearCost (src : Scalar) (J : ℕ) : ℕ :=
  setManyCost constantSetup+((linearExpr src).slots+11)*J+1

theorem linearFill_run {p J B : ℕ} [Fact p.Prime] (dst : Buffer) (src : Scalar)
    (z : ZMod p) (M : Registers Scalar Buffer) (hM : BoundedLanguage.Bounded B M)
    (hLen : M.scalar polyLength=J) (hOne : M.scalar one=1) (hZ : M.scalar src=z.val)
    (hDst : (M.array dst).length=J) (hsi : src≠constIndex) (hsr : src≠constRem) (hB : 2*p≤B) :
    ∃ N u,u≤linearCost src J ∧ Run B (linearFill dst src) M N u ∧ BoundedLanguage.Bounded B N ∧
      FillFrame constIndex constRem dst M N ∧ Coeffs J (Polynomial.X+Polynomial.C z) (N.array dst) := by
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
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨N,u,hu,hN,hNb,hNF,hC⟩ := fillRange_run constIndex constRem one dst (by decide) (by decide) (by decide)
    (linearExpr src) B (fun j : Fin J => ((Polynomial.X+Polynomial.C z).coeff j.val).val) V hV hVI hVR
    ((hF one (by decide) (by decide)).trans hOne) hDst (by
      intro j W hW hf hI _ _
      have h1 : 1≤B := by omega
      have hEq0 := eq_good (A:=Buffer) (.reg constIndex) (.constant 0) W B (hW.scalar _) (Nat.zero_le _) h1
      have hEq1 := eq_good (A:=Buffer) (.reg constIndex) (.constant 1) W B (hW.scalar _) h1 h1
      have hEq0V : (Expr.binary .eq (.reg constIndex) (.constant 0) : Expr Scalar Buffer).eval W =
          if j.val=0 then 1 else 0 := by simp [Expr.eval,Op.eval,hI]
      have hEq1V : (Expr.binary .eq (.reg constIndex) (.constant 1) : Expr Scalar Buffer).eval W =
          if j.val=1 then 1 else 0 := by simp [Expr.eval,Op.eval,hI]
      have hSrc := ((hf.scalar src hsi hsr).trans (hF src hsi hsr)).trans hZ
      have hC : (constantExpr src).eval W=(if j.val=0 then 1 else 0)*z.val := by
        change (Expr.binary .eq (.reg constIndex) (.constant 0) : Expr Scalar Buffer).eval W*W.scalar src=_
        rw [hEq0V,hSrc]
      have hz := ZMod.val_lt z
      have hCB : (constantExpr src).eval W≤p := by
        rw [hC]
        split
        · simp; omega
        · simp
      have hCG : (constantExpr src).Good B W := ⟨hEq0,hW.scalar _,hCB.trans (by omega)⟩
      have hOneVal : (1 : ZMod p).val=1 := by simp [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp]
      refine ⟨⟨hCG,hEq1,?_⟩,?_⟩
      · change (constantExpr src).eval W+(Expr.binary .eq (.reg constIndex) (.constant 1) : Expr Scalar Buffer).eval W≤B
        rw [hEq1V]; split <;> omega
      · change (constantExpr src).eval W+(Expr.binary .eq (.reg constIndex) (.constant 1) : Expr Scalar Buffer).eval W=_
        rw [hC,hEq1V,Polynomial.coeff_add,Polynomial.coeff_X,Polynomial.coeff_C]
        by_cases h0 : j.val=0
        · simp [h0]
        · by_cases h' : j.val=1
          · simp [h',hOneVal]
          · simp [h0,h',Ne.symm h'])
  exact ⟨N,setManyCost constantSetup+u,by unfold linearCost; omega,Run.seq hV1 hN,hNb,
    ⟨fun s hi hr => (hNF.scalar s hi hr).trans (hF s hi hr),fun a ha => hNF.array a ha⟩,ArraySpec.coeffs hC⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
