module

public import TruthMines.Core.Complexity.SubexponentialSAT.InterpSolve

/-! Direct evaluation of the solved truncated coefficient vector at
the negative interpolation node, by genuine modular running powers. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial
open scoped Polynomial BigOperators Classical

def evalAcc : Scalar := 121
def evalPower : Scalar := 122
def evalIndex : Scalar := 123
def evalRem : Scalar := 124

def evalSetup (t : ℕ) : List (Scalar×Expr Scalar Buffer) :=
  [(interpNeg,nodeNegExpr t),(evalIndex,.constant 0),(evalRem,.reg polyLength),(evalAcc,.constant 0),(evalPower,.reg one)]

def evalTerm : Expr Scalar Buffer := modMul modulus (.lookup interpSolution (.reg evalIndex)) (.reg evalPower)
def evalStep : Stmt Scalar Buffer :=
  .seq (.set evalAcc (modAdd modulus (.reg evalAcc) evalTerm))
    (.set evalPower (modMul modulus (.reg evalPower) (.reg interpNeg)))
def evalLoop : Stmt Scalar Buffer := BoundedLanguage.Expression.forRange evalIndex evalRem one evalStep
def interpEvaluate (t : ℕ) : Stmt Scalar Buffer := .seq (setMany (evalSetup t)) evalLoop

def evalStepCost : ℕ :=
  (modAdd modulus (.reg evalAcc) evalTerm : Expr Scalar Buffer).slots+1+
    (modMul modulus (.reg evalPower) (.reg interpNeg) : Expr Scalar Buffer).slots+1
def interpEvaluateCost (t J : ℕ) : ℕ := setManyCost (evalSetup t)+(evalStepCost+9)*J+1

noncomputable def evalPrefix {p : ℕ} (P : Polynomial (ZMod p)) (x : ZMod p) (i : ℕ) : ZMod p :=
  ∑ j∈range i,P.coeff j*x^j

structure EvalState (p J B : ℕ) [Fact p.Prime] (P : Polynomial (ZMod p)) (x : ZMod p) (i : ℕ) (M : Registers Scalar Buffer) : Prop where
  base : InterpBase p J B M
  coef : Coeffs J P (M.array interpSolution)
  node : M.scalar interpNeg=x.val
  accum : M.scalar evalAcc=(evalPrefix P x i).val
  power : M.scalar evalPower=(x^i).val

structure EvalFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠interpNeg→s≠evalIndex→s≠evalRem→s≠evalAcc→s≠evalPower→N.scalar s=M.scalar s
  array : N.array=M.array

theorem evalStep_run {p J B i : ℕ} [Fact p.Prime] (P : Polynomial (ZMod p)) (x : ZMod p) (M : Registers Scalar Buffer)
    (h : EvalState p J B P x i M) (hi : i<J) (hI : M.scalar evalIndex=i) :
    ∃ N u,u≤evalStepCost ∧ Run B evalStep M N u ∧ EvalState p J B P x (i+1) N ∧
      (∀ s,s≠evalAcc→s≠evalPower→N.scalar s=M.scalar s) ∧ N.array=M.array := by
  obtain ⟨hCG,hCV⟩ := lookup_index M B interpSolution evalIndex h.base.bounded h.coef.arraySpec ⟨i,hi⟩ hI
  have hpB : p*p≤B := by have := h.base.boundSquare; nlinarith
  obtain ⟨hTG,hTV⟩ := modMul_correct modulus (.lookup interpSolution (.reg evalIndex)) (.reg evalPower)
    (P.coeff i) (x^i) M B h.base.bounded h.base.prime hpB hCG (h.base.bounded.scalar _) hCV h.power
  obtain ⟨hAG,hAV⟩ := modAdd_correct modulus (.reg evalAcc) evalTerm (evalPrefix P x i) (P.coeff i*x^i) M B
    h.base.bounded h.base.prime h.base.boundTwice (h.base.bounded.scalar _) hTG h.accum hTV
  have hVal : (modAdd modulus (.reg evalAcc) evalTerm : Expr Scalar Buffer).eval M=(evalPrefix P x (i+1)).val := by
    rw [hAV]
    unfold evalPrefix
    rw [Finset.sum_range_succ]
  let V := M.setScalar evalAcc (evalPrefix P x (i+1)).val
  have hV : Run B (.set evalAcc (modAdd modulus (.reg evalAcc) evalTerm)) M V
      ((modAdd modulus (.reg evalAcc) evalTerm : Expr Scalar Buffer).slots+1) := by simpa only [V,hVal] using Run.set M evalAcc _ hAG
  have hVB := h.base.reframe (hV.bounded h.base.bounded) (InterpFrame.set _ (by decide) (by decide) (by decide))
  obtain ⟨hPG,hPV⟩ := modMul_correct modulus (.reg evalPower) (.reg interpNeg) (x^i) x V B hVB.bounded hVB.prime hpB
    (hVB.bounded.scalar _) (hVB.bounded.scalar _)
    ((Registers.scalar_set_ne _ (by decide : evalPower≠evalAcc) _).trans h.power)
    ((Registers.scalar_set_ne _ (by decide : interpNeg≠evalAcc) _).trans h.node)
  let N := V.setScalar evalPower (x^(i+1)).val
  have hN : Run B (.set evalPower (modMul modulus (.reg evalPower) (.reg interpNeg))) V N
      ((modMul modulus (.reg evalPower) (.reg interpNeg) : Expr Scalar Buffer).slots+1) := by
    simpa only [N,pow_succ,hPV] using Run.set V evalPower _ hPG
  have hNB := hVB.reframe (hN.bounded hVB.bounded) (InterpFrame.set _ (by decide) (by decide) (by decide))
  have hNF (s : Scalar) (h1 : s≠evalAcc) (h2 : s≠evalPower) : N.scalar s=M.scalar s := by
    simp [N,V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
  exact ⟨N,((modAdd modulus (.reg evalAcc) evalTerm : Expr Scalar Buffer).slots+1)+
    ((modMul modulus (.reg evalPower) (.reg interpNeg) : Expr Scalar Buffer).slots+1),by unfold evalStepCost; omega,Run.seq hV hN,⟨hNB,h.coef,(hNF _ (by decide) (by decide)).trans h.node,
    by simp [N,V,Registers.scalar_set_ne _ (by decide : evalAcc≠evalPower)],by simp [N]⟩,hNF,rfl⟩

theorem interpEvaluate_run {p Q J B : ℕ} [Fact p.Prime] (hQ : Q<p) (t : Fin Q) (P : Polynomial (ZMod p))
    (M : Registers Scalar Buffer) (h : InterpBase p J B M) (hC : Coeffs J P (M.array interpSolution)) :
    ∃ N u,u ≤ interpEvaluateCost t.val J ∧ Run B (interpEvaluate t.val) M N u ∧ InterpBase p J B N ∧ EvalFrame M N ∧
      N.scalar evalAcc=(∑ j : Fin J,P.coeff j.val*(-modularNode p Q t)^j.val).val := by
  let x := -modularNode p Q t
  let V := ((((M.setScalar interpNeg x.val).setScalar evalIndex 0).setScalar evalRem J).setScalar evalAcc 0).setScalar evalPower 1
  obtain ⟨hNG,hNV⟩ := nodeNeg_eval hQ t M h
  have hG : setManyGood B (evalSetup t.val) M := by
    change (nodeNegExpr t.val).Good B M ∧ 0≤B ∧
      ((M.setScalar interpNeg ((nodeNegExpr t.val).eval M)).setScalar evalIndex 0).scalar polyLength≤B ∧ 0≤B ∧
      ((((M.setScalar interpNeg ((nodeNegExpr t.val).eval M)).setScalar evalIndex 0).setScalar evalRem
        ((M.setScalar interpNeg ((nodeNegExpr t.val).eval M)).setScalar evalIndex 0 |>.scalar polyLength)).setScalar evalAcc 0).scalar one≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : polyLength≠evalIndex),Registers.scalar_set_ne _ (by decide : polyLength≠interpNeg),
      Registers.scalar_set_ne _ (by decide : one≠evalAcc),Registers.scalar_set_ne _ (by decide : one≠evalRem),
      Registers.scalar_set_ne _ (by decide : one≠evalIndex),Registers.scalar_set_ne _ (by decide : one≠interpNeg)]
    exact ⟨hNG,Nat.zero_le _,h.bounded.scalar _,Nat.zero_le _,h.bounded.scalar _,trivial⟩
  have hV : Run B (setMany (evalSetup t.val)) M V (setManyCost (evalSetup t.val)) := by
    simpa only [V,x,evalSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : polyLength≠evalIndex),
      Registers.scalar_set_ne _ (by decide : polyLength≠interpNeg),Registers.scalar_set_ne _ (by decide : one≠evalAcc),
      Registers.scalar_set_ne _ (by decide : one≠evalRem),Registers.scalar_set_ne _ (by decide : one≠evalIndex),
      Registers.scalar_set_ne _ (by decide : one≠interpNeg),h.length,h.one',hNV] using setMany_run (evalSetup t.val) M B hG
  have hVb := hV.bounded h.bounded
  have hVF (s : Scalar) (h1 : s≠interpNeg) (h2 : s≠evalIndex) (h3 : s≠evalRem) (h4 : s≠evalAcc) (h5 : s≠evalPower) :
      V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2,Registers.scalar_set_ne _ h3,Registers.scalar_set_ne _ h4,Registers.scalar_set_ne _ h5]
  have hVB := h.reframe hVb ⟨hVF modulus (by decide) (by decide) (by decide) (by decide) (by decide),
    hVF polyLength (by decide) (by decide) (by decide) (by decide) (by decide),hVF one (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have hVI : V.scalar evalIndex=0 := by simp [V,Registers.scalar_set_ne _ (by decide : evalIndex≠evalRem),
    Registers.scalar_set_ne _ (by decide : evalIndex≠evalAcc),Registers.scalar_set_ne _ (by decide : evalIndex≠evalPower)]
  have hVR : V.scalar evalRem=J := by simp [V,Registers.scalar_set_ne _ (by decide : evalRem≠evalAcc),Registers.scalar_set_ne _ (by decide : evalRem≠evalPower)]
  have hVN : V.scalar interpNeg=x.val := by simp [V,Registers.scalar_set_ne _ (by decide : interpNeg≠evalIndex),
    Registers.scalar_set_ne _ (by decide : interpNeg≠evalRem),Registers.scalar_set_ne _ (by decide : interpNeg≠evalAcc),
    Registers.scalar_set_ne _ (by decide : interpNeg≠evalPower)]
  let I (i : ℕ) (N : Registers Scalar Buffer) : Prop := EvalState p J B P x i N ∧ EvalFrame M N
  have hStart : I 0 V := ⟨⟨hVB,hC,hVN,by simp [V,evalPrefix,Registers.scalar_set_ne _ (by decide : evalAcc≠evalPower)],
    by simp [V,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]⟩,⟨hVF,rfl⟩⟩
  have hJB : J≤B := h.length ▸ h.bounded.scalar polyLength
  have hStep : ∀ i<J,∀ W : Registers Scalar Buffer,
      W.scalar evalIndex=i→W.scalar evalRem=J-i→W.scalar one=1→BoundedLanguage.Bounded B W→I i W→
      ∃ N u,u≤evalStepCost ∧ Run B evalStep W N u ∧ N.scalar evalIndex=i ∧ N.scalar evalRem=J-i ∧ N.scalar one=1 ∧
        I (i+1) ((N.setScalar evalIndex (i+1)).setScalar evalRem (J-(i+1))) := by
    intro i hi W hWi hWr _ _ hWI
    obtain ⟨N,u,hu,hN,hND,hNF,hNA⟩ := evalStep_run P x W hWI.1 hi hWi
    let X := (N.setScalar evalIndex (i+1)).setScalar evalRem (J-(i+1))
    have hXb : BoundedLanguage.Bounded B X := (hND.base.bounded.setScalar evalIndex (i+1) (by omega)).setScalar evalRem (J-(i+1)) (by omega)
    have hXF (s : Scalar) (h1 : s≠evalIndex) (h2 : s≠evalRem) : X.scalar s=N.scalar s := by
      simp [X,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
    refine ⟨N,u,hu,hN,(hNF evalIndex (by decide) (by decide)).trans hWi,(hNF evalRem (by decide) (by decide)).trans hWr,
      hND.base.one',⟨?_,?_⟩⟩
    · exact ⟨hND.base.reframe hXb ((InterpFrame.set (i+1) (by decide : modulus≠evalIndex) (by decide) (by decide)).trans
        (InterpFrame.set (J-(i+1)) (by decide : modulus≠evalRem) (by decide) (by decide))),hND.coef,
        (hXF _ (by decide) (by decide)).trans hND.node,(hXF _ (by decide) (by decide)).trans hND.accum,
        (hXF _ (by decide) (by decide)).trans hND.power⟩
    · exact ⟨fun s h1 h2 h3 h4 h5 => (hXF s h2 h3).trans ((hNF s h4 h5).trans (hWI.2.scalar s h1 h2 h3 h4 h5)),
        hNA.trans hWI.2.array⟩
  obtain ⟨N,u,hu,hN,_,_,_,hNI⟩ := forRange_run evalIndex evalRem one (by decide) (by decide) (by decide)
    evalStep B J evalStepCost hJB I hStep V 0 (Nat.zero_le _) hVI (by simpa using hVR) hVB.one' hVb hStart
  refine ⟨N,setManyCost (evalSetup t.val)+u,?_,Run.seq hV hN,hNI.1.base,hNI.2,?_⟩
  · unfold interpEvaluateCost
    simp only [Nat.sub_zero] at hu
    omega
  · rw [hNI.1.accum,evalPrefix]
    change (∑ j∈range J,P.coeff j*x^j).val=(∑ j : Fin J,P.coeff j.val*x^j.val).val
    exact congrArg ZMod.val (Fin.sum_univ_eq_sum_range (fun n : ℕ => P.coeff n*x^n) J).symm

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
