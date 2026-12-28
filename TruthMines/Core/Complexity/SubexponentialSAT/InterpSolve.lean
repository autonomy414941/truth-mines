module

public import TruthMines.Core.Complexity.SubexponentialSAT.InterpInverse

/-! Solve the finite triangular Hasse system in the actual bounded
register machine, using the verified constant-term inverse. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial
open scoped Polynomial

def interpZero : Scalar := 120

def solveCompute : Stmt Scalar Buffer :=
  .seq (.set interpZero (.constant 0)) (.seq (constantFill interpSolution interpZero)
    (.seq (setMany (ProductUpdate.setup productRoles)) (.primitive (Triangular.loop mulRoles interpDivisor interpTarget interpSolution interpInverse))))

def solveCost (J : ℕ) : ℕ :=
  2+constantCost interpZero J+setManyCost (ProductUpdate.setup (A:=Buffer) productRoles)+(12*J+15)*J+1

structure SolveFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠interpZero→s≠constIndex→s≠constRem→(∀ j : Fin 12,mulRoles j≠s)→N.scalar s=M.scalar s
  array : ∀ a,a≠interpSolution→N.array a=M.array a

theorem solveCompute_run {p J B : ℕ} [Fact p.Prime] (P D : Polynomial (ZMod p)) (M : Registers Scalar Buffer)
    (h : InterpBase p J B M) (hDiv : Coeffs J P (M.array interpDivisor)) (hT : Coeffs J D (M.array interpTarget))
    (hDst : (M.array interpSolution).length=J) (hInv : M.scalar interpInverse=((P.coeff 0)⁻¹).val) :
    ∃ N u,u≤solveCost J ∧ Run B solveCompute M N u ∧ InterpBase p J B N ∧ SolveFrame M N ∧
      Coeffs J (Triangular.partialPoly P D J J) (N.array interpSolution) := by
  let V := M.setScalar interpZero 0
  have hV : Run B (.set interpZero (.constant 0)) M V 2 := Run.set M _ _ (Nat.zero_le _)
  have hVB := h.reframe (hV.bounded h.bounded) (InterpFrame.set _ (by decide) (by decide) (by decide))
  obtain ⟨W,u,hu,hW,hWb,hWF,hWOut⟩ := constantFill_run interpSolution interpZero (0 : ZMod p) V hVB.bounded
    hVB.length hVB.one' (by simp [V]) hDst (by decide) (by decide)
  have hWB := hVB.reframe hWb (InterpFrame.ofFill hWF)
  let U := (W.setScalar (mulRoles 0) 0).setScalar (mulRoles 11) J
  have hG : setManyGood B (ProductUpdate.setup (A:=Buffer) productRoles) W := by
    change 0≤B ∧ (W.setScalar (mulRoles 0) 0).scalar polyLength≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : polyLength≠mulRoles 0)]
    exact ⟨Nat.zero_le _,hWb.scalar _,trivial⟩
  have hX : Run B (setMany (ProductUpdate.setup productRoles)) W U (setManyCost (ProductUpdate.setup (A:=Buffer) productRoles)) := by
    simpa only [U,ProductUpdate.setup,productRoles,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : polyLength≠mulRoles 0),hWB.length] using
      setMany_run (ProductUpdate.setup productRoles) W B hG
  have hXB := hWB.reframe (hX.bounded hWb)
    ((InterpFrame.set 0 (by decide : modulus≠mulRoles 0) (by decide) (by decide)).trans
      (InterpFrame.set J (by decide : modulus≠mulRoles 11) (by decide) (by decide)))
  have hXF (s : Scalar) (h1 : s≠mulRoles 0) (h2 : s≠mulRoles 11) : U.scalar s=W.scalar s := by
    simp [U,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
  have hXI : U.scalar (mulRoles 0)=0 := by simp [U,Registers.scalar_set_ne _ (by decide : mulRoles 0≠mulRoles 11)]
  have hXR : U.scalar (mulRoles 11)=J := by simp [U]
  have hXInv : U.scalar interpInverse=((P.coeff 0)⁻¹).val := by
    rw [hXF _ (by decide) (by decide),hWF.scalar _ (by decide) (by decide)]
    simpa [V,Registers.scalar_set_ne _ (by decide : interpInverse≠interpZero)] using hInv
  have hXDiv : Coeffs J P (U.array interpDivisor) := by
    change Coeffs J P (W.array interpDivisor)
    rw [hWF.array _ (by decide)]
    exact hDiv
  have hXT : Coeffs J D (U.array interpTarget) := by
    change Coeffs J D (W.array interpTarget)
    rw [hWF.array _ (by decide)]
    exact hT
  have hXOut : Coeffs J (Triangular.partialPoly P D J 0) (U.array interpSolution) := by
    change Coeffs J (Triangular.partialPoly P D J 0) (W.array interpSolution)
    simpa [Triangular.partialPoly_zero] using hWOut
  have hJB : J≤B := hXB.length ▸ hXB.bounded.scalar polyLength
  obtain ⟨N,v,hv,hN,hND⟩ := Triangular.loop_exec mulRoles interpDivisor interpTarget interpSolution interpInverse
    (by decide) (by decide) (by decide) B J hXB.boundSquare hJB P D U hXI hXR
    ⟨hXB.bounded,hXDiv,hXT,hXOut,hXB.prime,hXB.one',hXInv⟩
  have hSc (s : Scalar) (hs : ∀ j : Fin 12,mulRoles j≠s) : N.scalar s=U.scalar s := by
    apply hN.scalar_preserved
    have hS := Triangular.row_writesScalar mulRoles interpDivisor interpTarget interpSolution interpInverse s
      (hs 1) (hs 2) (hs 5) (hs 6) (hs 7) (hs 8) (hs 9) (hs 10)
    simp [Triangular.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,hS,hs 0,hs 11]
  have hNB := hXB.reframe hND.bounded ⟨hND.modulus.trans hXB.prime.symm,hSc polyLength mul_length,hND.one.trans hXB.one'.symm⟩
  refine ⟨N,2+(u+(setManyCost (ProductUpdate.setup (A:=Buffer) productRoles)+v)),?_,
    Run.seq hV (Run.seq hW (Run.seq hX (Run.primitive hN hND.bounded))),hNB,?_,hND.outCoeffs⟩
  · unfold solveCost; omega
  · refine ⟨?_,?_⟩
    · intro s h1 h2 h3 h4
      rw [hSc s h4,hXF s (h4 0).symm (h4 11).symm,hWF.scalar s h2 h3]
      exact Registers.scalar_set_ne _ h1 _
    · intro a ha
      have hA := Triangular.row_writesArray mulRoles interpDivisor interpTarget interpSolution a interpInverse ha.symm
      rw [hN.array_preserved a (by simp [Triangular.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesArray,hA])]
      exact hWF.array a ha

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
