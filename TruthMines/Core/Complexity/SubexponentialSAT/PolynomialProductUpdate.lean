module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomialCopy
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomialMul
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomialPointwise
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionSetup

/-! In-place polynomial accumulator update via one scratch array.
The genuine Cauchy multiplication and coefficient-wise addition
are executed in the bounded register language and copied back. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary Polynomial

variable {S A : Type} [DecidableEq S] [DecidableEq A]

namespace ProductUpdate

structure Roles (S : Type) where
  mul : Convolution.Roles S
  length : S

def setup (r : Roles S) : List (S×Expr S A) :=
  [(r.mul 0,.constant 0),(r.mul 11,.reg r.length)]
def update (r : Roles S) (acc factor tmp : A) : Stmt S A :=
  .seq (setMany (setup r)) (.seq (.primitive (Convolution.mulLoop r.mul acc factor tmp))
    (.seq (setMany (setup r)) (copyLoop (r.mul 0) (r.mul 11) (r.mul 3) tmp acc)))

omit [DecidableEq S] [DecidableEq A] in
theorem mulLoop_writesScalar (r : Convolution.Roles S) (left right dst : A) (s : S)
    (hs : ∀ j : Fin 12,r j≠s) :
    ¬(Convolution.mulLoop r left right dst).writesScalar s := by
  have hStep := Convolution.mulStep_writesScalar r left right dst s (hs 1) (hs 2) (hs 5)
    (hs 6) (hs 7) (hs 8) (hs 9) (hs 10)
  simp [Convolution.mulLoop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,hStep,hs 0,hs 11]

omit [DecidableEq S] [DecidableEq A] in
theorem mulLoop_writesArray (r : Convolution.Roles S) (left right dst a : A) (ha : dst≠a) :
    ¬(Convolution.mulLoop r left right dst).writesArray a := by
  simp [Convolution.mulLoop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesArray,
    Convolution.mulStep_writesArray r left right dst a ha]

structure Frame (r : Roles S) (acc tmp : A) (M N : Registers S A) : Prop where
  scalar : ∀ s : S,(∀ j : Fin 12,r.mul j≠s)→N.scalar s=M.scalar s
  array : ∀ a : A,a≠acc→a≠tmp→N.array a=M.array a

theorem update_run {p J : ℕ} [Fact p.Prime] (r : Roles S) (acc factor tmp : A) (P Q : Polynomial (ZMod p))
    (M : Registers S A) (B : ℕ) (hM : BoundedLanguage.Bounded B M)
    (hB : (p+1)^2≤B) (hLen : M.scalar r.length=J) (hOne : M.scalar (r.mul 3)=1) (hMod : M.scalar (r.mul 4)=p)
    (hAcc : Coeffs J P (M.array acc)) (hFactor : Coeffs J Q (M.array factor))
    (hTmp : Prefix J 0 (P*Q) (M.array tmp)) (hta : tmp≠acc) (htf : tmp≠factor) (_haf : acc≠factor)
    (hL : ∀ j : Fin 12,r.mul j≠r.length) :
    ∃ N u,u≤2*setManyCost (setup (A:=A) r)+(12*J+8)*J+1+13*J+1 ∧
      Run B (update r acc factor tmp) M N u ∧ BoundedLanguage.Bounded B N ∧
      Frame r acc tmp M N ∧ Coeffs J (P*Q) (N.array acc) ∧ Coeffs J (P*Q) (N.array tmp) := by
  have hJB : J≤B := hLen ▸ hM.scalar r.length
  let V := (M.setScalar (r.mul 0) 0).setScalar (r.mul 11) J
  have hSetup (K : Registers S A) (hK : BoundedLanguage.Bounded B K) (hLenK : K.scalar r.length=J) :
      Run B (setMany (setup r)) K ((K.setScalar (r.mul 0) 0).setScalar (r.mul 11) J) (setManyCost (setup (A:=A) r)) := by
    have hGood : setManyGood B (setup (A:=A) r) K := by
      change 0≤B ∧ (K.setScalar (r.mul 0) 0).scalar r.length≤B ∧ True
      rw [Registers.scalar_set_ne _ (hL 0).symm]; exact ⟨Nat.zero_le _,hK.scalar _,trivial⟩
    simpa only [setup,setManyState,Expr.eval,Registers.scalar_set_ne _ (hL 0).symm,hLenK] using
      setMany_run (setup r) K B hGood
  have hV1 := hSetup M hM hLen
  have hV := hV1.bounded hM
  have hrefl (s : S) (hs : ∀ j : Fin 12,r.mul j≠s) : V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ (hs 0).symm,Registers.scalar_set_ne _ (hs 11).symm]
  have hVI : V.scalar (r.mul 0)=0 := by simp [V,Registers.scalar_set_ne _ (Convolution.ne r.mul (by decide : (0:Fin 12)≠11))]
  have hVR : V.scalar (r.mul 11)=J := by simp [V]
  have hVOne : V.scalar (r.mul 3)=1 := by
    simp [V,Registers.scalar_set_ne _ (Convolution.ne r.mul (by decide : (3:Fin 12)≠11)),
      Registers.scalar_set_ne _ (Convolution.ne r.mul (by decide : (3:Fin 12)≠0)),hOne]
  have hVMod : V.scalar (r.mul 4)=p := by
    simp [V,Registers.scalar_set_ne _ (Convolution.ne r.mul (by decide : (4:Fin 12)≠11)),
      Registers.scalar_set_ne _ (Convolution.ne r.mul (by decide : (4:Fin 12)≠0)),hMod]
  obtain ⟨W,t,ht,hW,hWD⟩ := Convolution.mulLoop_exec r.mul acc factor tmp hta htf B J hB hJB P Q V hVI hVR
    ⟨hV,hAcc,hFactor,hTmp,hVMod,hVOne⟩
  have hWLen : W.scalar r.length=J := by rw [hW.scalar_preserved _ (mulLoop_writesScalar r.mul acc factor tmp _ hL),hrefl _ hL,hLen]
  let Pcopy := (W.setScalar (r.mul 0) 0).setScalar (r.mul 11) J
  have hX1 := hSetup W hWD.bounded hWLen
  have hX := hX1.bounded hWD.bounded
  have hXI : Pcopy.scalar (r.mul 0)=0 := by simp [Pcopy,Registers.scalar_set_ne _ (Convolution.ne r.mul (by decide : (0:Fin 12)≠11))]
  have hXR : Pcopy.scalar (r.mul 11)=J := by simp [Pcopy]
  have hXOne : Pcopy.scalar (r.mul 3)=1 := by
    simp [Pcopy,Registers.scalar_set_ne _ (Convolution.ne r.mul (by decide : (3:Fin 12)≠11)),
      Registers.scalar_set_ne _ (Convolution.ne r.mul (by decide : (3:Fin 12)≠0)),hWD.one]
  obtain ⟨N,u,hu,hN,hNb,hF,hResult⟩ := copyLoop_run (r.mul 0) (r.mul 11) (r.mul 3) tmp acc (P*Q) Pcopy B hX
    hXI hXR hXOne hWD.outPrefix hWD.leftCoeffs.length hta (Convolution.ne r.mul (by decide))
    (Convolution.ne r.mul (by decide)) (Convolution.ne r.mul (by decide))
  refine ⟨N,setManyCost (setup (A:=A) r)+(t+(setManyCost (setup (A:=A) r)+u)),?_,
    Run.seq hV1 (Run.seq (Run.primitive hW hWD.bounded) (Run.seq hX1 hN)),hNb,⟨?_,?_⟩,hResult,?_⟩
  · omega
  · intro s hs
    rw [hF.scalar s (hs 0).symm (hs 11).symm]
    rw [show Pcopy.scalar s=W.scalar s by simp [Pcopy,Registers.scalar_set_ne _ (hs 0).symm,Registers.scalar_set_ne _ (hs 11).symm]]
    rw [hW.scalar_preserved _ (mulLoop_writesScalar r.mul acc factor tmp _ hs)]
    exact hrefl _ hs
  · intro a haa hat
    rw [hF.array a haa]
    change W.array a=M.array a
    exact hW.array_preserved a (mulLoop_writesArray r.mul acc factor tmp a hat.symm)
  · rw [hF.array tmp hta]
    exact hWD.outPrefix

end ProductUpdate

end TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial
