module

public import TruthMines.Core.Complexity.SubexponentialSAT.InterpBase

/-! Multiply an accumulated truncated polynomial by one linear factor
exactly J times, while multiplying the value at zero of the associated
unshifted vanishing factor. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial

def repeatStep : Stmt Scalar Buffer :=
  .seq (ProductUpdate.update productRoles interpDivisor interpLinear interpScratch)
    (.set interpOutside (modMul modulus (.reg interpOutside) (.reg interpNeg)))

def repeatSetup : List (Scalar×Expr Scalar Buffer) := [(interpRepeat,.constant 0),(interpRem,.reg polyLength)]
def repeatLoop : Stmt Scalar Buffer := BoundedLanguage.Expression.forRange interpRepeat interpRem one repeatStep
def repeatCompute : Stmt Scalar Buffer := .seq (setMany repeatSetup) repeatLoop

def repeatStepCost (J : ℕ) : ℕ :=
  productCost J+(modMul modulus (.reg interpOutside) (.reg interpNeg) : Expr Scalar Buffer).slots+1
def repeatCost (J : ℕ) : ℕ := setManyCost repeatSetup+(repeatStepCost J+9)*J+1

structure RepeatFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠interpOutside→s≠interpRepeat→s≠interpRem→(∀ j : Fin 12,mulRoles j≠s)→N.scalar s=M.scalar s
  array : ∀ a,a≠interpDivisor→a≠interpScratch→N.array a=M.array a

theorem repeatStep_run {p J B : ℕ} [Fact p.Prime] (P L : Polynomial (ZMod p)) (z x : ZMod p)
    (M : Registers Scalar Buffer) (h : DivisorState p J B P z M)
    (hL : Coeffs J L (M.array interpLinear)) (hx : M.scalar interpNeg=x.val) :
    ∃ N u,u≤repeatStepCost J ∧ Run B repeatStep M N u ∧ DivisorState p J B (P*L) (z*x) N ∧
      Coeffs J L (N.array interpLinear) ∧ N.scalar interpNeg=x.val ∧
      (∀ s,s≠interpOutside→(∀ j : Fin 12,mulRoles j≠s)→N.scalar s=M.scalar s) ∧
      (∀ a,a≠interpDivisor→a≠interpScratch→N.array a=M.array a) := by
  obtain ⟨V,u,hu,hV,hVb,hVF,hVP,hVT⟩ := ProductUpdate.update_run productRoles interpDivisor interpLinear interpScratch P L M B
    h.base.bounded h.base.boundSquare h.base.length h.base.one' h.base.prime h.acc hL (h.scratch.prefix _)
    (by decide) (by decide) (by decide) mul_length
  have hVB := h.base.reframe hVb (InterpFrame.ofProduct hV hVF)
  have hVZ := (hVF.scalar interpOutside (by decide)).trans h.outside
  have hVx := (hVF.scalar interpNeg (by decide)).trans hx
  obtain ⟨hG,hVal⟩ := modMul_correct modulus (.reg interpOutside) (.reg interpNeg) z x V B hVb hVB.prime
    (by have := hVB.boundSquare; nlinarith) (hVb.scalar _) (hVb.scalar _) hVZ hVx
  let N := V.setScalar interpOutside (z*x).val
  have hN : Run B (.set interpOutside (modMul modulus (.reg interpOutside) (.reg interpNeg))) V N
      ((modMul modulus (.reg interpOutside) (.reg interpNeg) : Expr Scalar Buffer).slots+1) := by
    simpa only [N,hVal] using Run.set V interpOutside _ hG
  have hNB := hVB.reframe (hN.bounded hVb) (InterpFrame.set _ (by decide) (by decide) (by decide))
  refine ⟨N,u+((modMul modulus (.reg interpOutside) (.reg interpNeg) : Expr Scalar Buffer).slots+1),?_,Run.seq hV hN,
    ⟨hNB,hVP,by simp [N],ReadyBuffer.ofCoeffs hVT,h.linear.reframe (hVF.array _ (by decide) (by decide))⟩,?_,?_,?_,?_⟩
  · unfold repeatStepCost productCost; omega
  · change Coeffs J L (V.array interpLinear)
    rw [hVF.array interpLinear (by decide) (by decide)]
    exact hL
  · exact (Registers.scalar_set_ne _ (by decide : interpNeg≠interpOutside) _).trans hVx
  · intro s h1 h2
    exact (Registers.scalar_set_ne _ h1 _).trans (hVF.scalar s h2)
  · exact fun a h1 h2 => hVF.array a h1 h2

theorem repeatCompute_run {p J B : ℕ} [Fact p.Prime] (P L : Polynomial (ZMod p)) (z x : ZMod p)
    (M : Registers Scalar Buffer) (h : DivisorState p J B P z M)
    (hL : Coeffs J L (M.array interpLinear)) (hx : M.scalar interpNeg=x.val) :
    ∃ N u,u≤repeatCost J ∧ Run B repeatCompute M N u ∧ DivisorState p J B (P*L^J) (z*x^J) N ∧ RepeatFrame M N := by
  let V := (M.setScalar interpRepeat 0).setScalar interpRem J
  have hG : setManyGood B repeatSetup M := by
    change 0≤B ∧ (M.setScalar interpRepeat 0).scalar polyLength≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : polyLength≠interpRepeat)]
    exact ⟨Nat.zero_le _,h.base.bounded.scalar _,trivial⟩
  have hV : Run B (setMany repeatSetup) M V (setManyCost repeatSetup) := by
    simpa only [V,repeatSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : polyLength≠interpRepeat),h.base.length] using
      setMany_run repeatSetup M B hG
  have hVF (s : Scalar) (h1 : s≠interpRepeat) (h2 : s≠interpRem) : V.scalar s=M.scalar s := by
    simp [V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
  have hVI := h.afterScalars (hV.bounded h.base.bounded)
    ((InterpFrame.set 0 (by decide : modulus≠interpRepeat) (by decide) (by decide)).trans
      (InterpFrame.set J (by decide : modulus≠interpRem) (by decide) (by decide))) rfl (hVF _ (by decide) (by decide))
  have hVD : V.scalar interpRepeat=0 := by simp [V,Registers.scalar_set_ne _ (by decide : interpRepeat≠interpRem)]
  have hVR : V.scalar interpRem=J := by simp [V]
  let I (i : ℕ) (N : Registers Scalar Buffer) : Prop :=
    DivisorState p J B (P*L^i) (z*x^i) N ∧ Coeffs J L (N.array interpLinear) ∧ N.scalar interpNeg=x.val ∧ RepeatFrame M N
  have hStart : I 0 V := ⟨by simpa using hVI,hL,(hVF interpNeg (by decide) (by decide)).trans hx,
    ⟨fun s _ h1 h2 _ => hVF s h1 h2,fun _ _ _ => rfl⟩⟩
  have hJB : J≤B := h.base.length ▸ h.base.bounded.scalar polyLength
  have hStep : ∀ i<J,∀ W : Registers Scalar Buffer,
      W.scalar interpRepeat=i → W.scalar interpRem=J-i → W.scalar one=1 →
      BoundedLanguage.Bounded B W → I i W →
      ∃ N u,u≤repeatStepCost J ∧ Run B repeatStep W N u ∧ N.scalar interpRepeat=i ∧ N.scalar interpRem=J-i ∧
        N.scalar one=1 ∧ I (i+1) ((N.setScalar interpRepeat (i+1)).setScalar interpRem (J-(i+1))) := by
    intro i hi W hWi hWr _ _ hWI
    obtain ⟨N,u,hu,hN,hND,hNL,hNx,hNF,hNA⟩ := repeatStep_run _ _ _ _ W hWI.1 hWI.2.1 hWI.2.2.1
    let X := (N.setScalar interpRepeat (i+1)).setScalar interpRem (J-(i+1))
    have hXb : BoundedLanguage.Bounded B X := (hND.base.bounded.setScalar interpRepeat (i+1) (by omega)).setScalar interpRem (J-(i+1)) (by omega)
    have hXF (s : Scalar) (h1 : s≠interpRepeat) (h2 : s≠interpRem) : X.scalar s=N.scalar s := by
      simp [X,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
    have hXI := hND.afterScalars hXb ((InterpFrame.set (i+1) (by decide : modulus≠interpRepeat) (by decide) (by decide)).trans
      (InterpFrame.set (J-(i+1)) (by decide : modulus≠interpRem) (by decide) (by decide))) rfl (hXF _ (by decide) (by decide))
    refine ⟨N,u,hu,hN,(hNF interpRepeat (by decide) (by decide)).trans hWi,(hNF interpRem (by decide) (by decide)).trans hWr,
      hND.base.one',⟨?_,hNL,(hXF interpNeg (by decide) (by decide)).trans hNx,?_⟩⟩
    · simpa only [pow_succ,mul_assoc] using hXI
    · refine ⟨?_,fun a h1 h2 => (hNA a h1 h2).trans (hWI.2.2.2.array a h1 h2)⟩
      intro s h0 h1 h2 h3
      exact (hXF s h1 h2).trans ((hNF s h0 h3).trans (hWI.2.2.2.scalar s h0 h1 h2 h3))
  obtain ⟨N,u,hu,hN,_,_,_,hNI⟩ := forRange_run interpRepeat interpRem one (by decide) (by decide) (by decide)
    repeatStep B J (repeatStepCost J) hJB I hStep V 0 (Nat.zero_le _) hVD (by simpa using hVR) hVI.base.one' hVI.base.bounded hStart
  exact ⟨N,setManyCost repeatSetup+u,by unfold repeatCost; simp only [Nat.sub_zero] at hu; omega,Run.seq hV hN,hNI.1,hNI.2.2.2⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
