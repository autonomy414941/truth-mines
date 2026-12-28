module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafSupportParity

/-! Add or subtract the requested coefficient according to the
calculated support parity. Every intermediate is a bounded integer. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial ModularRegister
open scoped Polynomial

def jetDegree : Scalar := 98
def jetAccumulator : Scalar := 99
def jetValueExpr : Expr Scalar Buffer := .lookup measurementSum (.reg jetDegree)
def jetPlus : Expr Scalar Buffer := modAdd modulus (.reg jetAccumulator) jetValueExpr
def jetMinus : Expr Scalar Buffer :=
  .binary .mod (.binary .sub (.binary .add (.reg jetAccumulator) (.reg modulus)) jetValueExpr) (.reg modulus)

def jetAdd : Stmt Scalar Buffer :=
  .ifNonzero parityAcc (.set jetAccumulator jetMinus) (.set jetAccumulator jetPlus)

def jetAddCost : ℕ := max jetPlus.slots jetMinus.slots+2

theorem jetAdd_run {p J B j n : ℕ} [Fact p.Prime] (z : ZMod p) (P : Polynomial (ZMod p))
    (M : Registers Scalar Buffer) (hM : BoundedLanguage.Bounded B M) (hP : M.scalar modulus=p) (hB : 2*p≤B)
    (hj : j<J) (hJ : M.scalar jetDegree=j) (hZ : M.scalar jetAccumulator=z.val)
    (hPar : M.scalar parityAcc=n%2) (hC : Coeffs J P (M.array measurementSum)) :
    ∃ N u,u≤jetAddCost ∧ Run B jetAdd M N u ∧ BoundedLanguage.Bounded B N ∧
      N.scalar jetAccumulator=(z+(-1 : ZMod p)^n*P.coeff j).val ∧
      (∀ s,s≠jetAccumulator→N.scalar s=M.scalar s) ∧ N.array=M.array := by
  obtain ⟨hCG,hCV⟩ := lookup_index M B measurementSum jetDegree hM hC.arraySpec ⟨j,hj⟩ hJ
  have hCG : jetValueExpr.Good B M := hCG
  have hCV : jetValueExpr.eval M=(P.coeff j).val := hCV
  have h1 := ZMod.val_lt z
  have h2 := ZMod.val_lt (P.coeff j)
  obtain ⟨hPG,hPV⟩ := modAdd_correct modulus (.reg jetAccumulator) jetValueExpr z (P.coeff j) M B hM hP hB
    (hM.scalar _) hCG hZ hCV
  have hPlus : jetPlus.Good B M := hPG
  have hPlusV : jetPlus.eval M=(z+P.coeff j).val := hPV
  have hMinus : jetMinus.Good B M := by
    have hSum : M.scalar jetAccumulator+M.scalar modulus≤B := by rw [hZ,hP]; omega
    have hSub : M.scalar jetAccumulator+M.scalar modulus-jetValueExpr.eval M≤B := (Nat.sub_le _ _).trans hSum
    exact ⟨⟨⟨hM.scalar _,hM.scalar _,hSum⟩,hCG,hSub⟩,hM.scalar _,(Nat.mod_le _ _).trans hSub⟩
  have hMinusV : jetMinus.eval M=(z-P.coeff j).val := by
    change (M.scalar jetAccumulator+M.scalar modulus-jetValueExpr.eval M)%M.scalar modulus=_
    rw [hZ,hP,hCV,val_sub_mod]
  by_cases he : n%2=0
  · let N := M.setScalar jetAccumulator (z+P.coeff j).val
    have hN : Run B (.set jetAccumulator jetPlus) M N (jetPlus.slots+1) := by
      simpa only [N,hPlusV] using Run.set M jetAccumulator jetPlus hPlus
    refine ⟨N,1+(jetPlus.slots+1),?_,Run.ifFalse (by rw [hPar,he]) hN,hN.bounded hM,?_,
      fun s hs => Registers.scalar_set_ne _ hs _,rfl⟩
    · unfold jetAddCost
      have := le_max_left jetPlus.slots jetMinus.slots
      omega
    · rw [negOnePow_mod,he]
      simp [N]
  · have he' : n%2=1 := by have := Nat.mod_lt n (by decide : 0<2); omega
    let N := M.setScalar jetAccumulator (z-P.coeff j).val
    have hN : Run B (.set jetAccumulator jetMinus) M N (jetMinus.slots+1) := by
      simpa only [N,hMinusV] using Run.set M jetAccumulator jetMinus hMinus
    refine ⟨N,1+(jetMinus.slots+1),?_,Run.ifTrue (by rw [hPar,he']; decide) hN,hN.bounded hM,?_,
      fun s hs => Registers.scalar_set_ne _ hs _,rfl⟩
    · unfold jetAddCost
      have := le_max_right jetPlus.slots jetMinus.slots
      omega
    · rw [negOnePow_mod,he']
      simp [N,sub_eq_add_neg]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
