module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafComplement

/-! Complete scaled clause-factor evaluation over every coefficient
of the actual truncated polynomial. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial
open scoped Polynomial BigOperators Classical

def clauseSetup : List (Scalar×Expr Scalar Buffer) :=
  [(slot,.constant 0),(slotRem,.reg slotCount),(scalePower,.reg one)]

def clauseCompute (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (constantFill clauseProduct one) (.seq (setMany clauseSetup)
    (.seq (clauseLoop Q g R t E) (complement scalePower clauseProduct clauseValue)))

def clauseCost (Q g R t E K J : ℕ) : ℕ :=
  constantCost one J+setManyCost clauseSetup+((clauseStepCost Q g R t E K J+9)*K+1)+
    complementCost scalePower clauseProduct J

structure FullClauseFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠constIndex→s≠constRem→s≠slot→s≠slotRem→s≠selected→s≠scalePower→
    s∉LiteralPolynomialMachine.changed literalRoles→
    (∀ j : Fin 12,mulRoles j≠s)→s≠affineIndex→s≠affineRem→s≠affineFlag→N.scalar s=M.scalar s
  array : ∀ a,a≠shifted→a≠literal→a≠clauseProduct→a≠polyScratch→a≠clauseValue→N.array a=M.array a

theorem clauseCompute_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b)
    (G : GroupContext C R) (c : ClauseIndex C.G) (M : Registers Scalar Buffer)
    (h : InputData C G p J B M) (hc : M.scalar clause=(factorCode C.G C.hw c).val)
    (hScratch : ∀ a∈scratchBuffers,ReadyBuffer p J M a)
    (hAcc : (M.array clauseProduct).length=J) (hDst : (M.array clauseValue).length=J) :
    let K := (clauseBase (2*d))^k*(2*d)
    let E := (exceptionalModes (Fin g) Q R).card
    ∃ N u,u≤clauseCost Q g R G.t.val E K J ∧
      Run B (clauseCompute Q g R G.t.val E) M N u ∧
      InputData C G p J B N ∧ FullClauseFrame M N ∧
      (∀ a∈scratchBuffers,ReadyBuffer p J N a) ∧ ReadyBuffer p J N clauseProduct ∧
      Coeffs J (scaledClauseFactor (familyIncidences C.G) ((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p)
        (G.shift p) c) (N.array clauseValue) := by
  dsimp only
  let K := (clauseBase (2*d))^k*(2*d)
  let E := (exceptionalModes (Fin g) Q R).card
  let S : ZMod p := (localScale (α:=Fin g) (Q:=Q) R : ℕ)
  let c' := factorCode C.G C.hw c
  have hOneVal : (1 : ZMod p).val=1 := by
    have hp := (Fact.out : p.Prime).one_lt
    simp [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp]
  obtain ⟨V,u,hu,hV,hVb,hVF,hVP⟩ := constantFill_run clauseProduct one (1 : ZMod p) M h.bounded h.length h.one'
    (h.one'.trans hOneVal.symm) hAcc (by decide) (by decide)
  have hVI := h.reframe hVb (constant_source hVF (sourceArray_ne (by decide)))
  let W := ((V.setScalar slot 0).setScalar slotRem K).setScalar scalePower 1
  have hSetup : setManyGood B clauseSetup V := by
    change 0≤B ∧ (V.setScalar slot 0).scalar slotCount≤B ∧
      ((V.setScalar slot 0).setScalar slotRem ((V.setScalar slot 0).scalar slotCount)).scalar one≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : slotCount≠slot),Registers.scalar_set_ne _ (by decide : one≠slotRem),
      Registers.scalar_set_ne _ (by decide : one≠slot)]
    exact ⟨Nat.zero_le _,hVb.scalar _,hVb.scalar _,trivial⟩
  have hW : Run B (setMany clauseSetup) V W (setManyCost clauseSetup) := by
    simpa only [W,clauseSetup,setManyState,Expr.eval,Registers.scalar_set_ne _ (by decide : slotCount≠slot),
      Registers.scalar_set_ne _ (by decide : one≠slotRem),Registers.scalar_set_ne _ (by decide : one≠slot),hVI.span,hVI.one',K] using
      setMany_run clauseSetup V B hSetup
  have hWI := hVI.reframe (hW.bounded hVb) ((static_set 0 (by decide : slot∉sourceScalars)).trans
    ((static_set K (by decide : slotRem∉sourceScalars)).trans (static_set 1 (by decide : scalePower∉sourceScalars))))
  have hWF (s : Scalar) (h1 : s≠slot) (h2 : s≠slotRem) (h3 : s≠scalePower) : W.scalar s=V.scalar s := by
    simp [W,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2,Registers.scalar_set_ne _ h3]
  have hWC : W.scalar clause=c'.val := (hWF clause (by decide) (by decide) (by decide)).trans
    ((hVF.scalar clause (by decide) (by decide)).trans hc)
  have hWS : W.scalar slot=0 := by simp [W,Registers.scalar_set_ne _ (by decide : slot≠slotRem),
    Registers.scalar_set_ne _ (by decide : slot≠scalePower)]
  have hWR : W.scalar slotRem=K := by simp [W,Registers.scalar_set_ne _ (by decide : slotRem≠scalePower)]
  have hWPower : W.scalar scalePower=(1 : ZMod p).val := by simp [W,hOneVal]
  have hStart : ClauseState C G p J B c' 1 1 W := by
    refine ⟨hWI,hWC,?_,hWPower,?_⟩
    · change Coeffs J (1 : Polynomial (ZMod p)) (V.array clauseProduct)
      simpa using hVP
    · intro a ha
      have hne : a≠clauseProduct := by
        simp only [scratchBuffers,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl <;> decide
      exact (hScratch a ha).reframe (hVF.array a hne)
  obtain ⟨X,t,ht,hX,hXC,hXF⟩ := clauseLoop_run C G c' W hStart hWS hWR
  have hXDst : (X.array clauseValue).length=J := by
    rw [hXF.array _ (by decide) (by decide) (by decide) (by decide)]
    change (V.array clauseValue).length=J
    rw [hVF.array _ (by decide)]
    exact hDst
  obtain ⟨N,v,hv,hN,hNb,hNF,hNA,hOut⟩ := complement_run scalePower clauseProduct clauseValue (clausePower G p c' K)
    (clausePrefix G p c' K) X hXC.input.bounded hXC.input.length hXC.input.one' hXC.input.prime hXC.power
    hXC.input.boundP hXC.acc hXDst (by decide) (by decide) (by decide) (by decide)
  have hNI := hXC.input.reframe hNb (complement_source hNF hNA (sourceArray_ne (by decide)))
  refine ⟨N,u+(setManyCost clauseSetup+(t+v)),?_,Run.seq hV (Run.seq hW (Run.seq hX hN)),hNI,?_,?_,?_,?_⟩
  · unfold clauseCost; omega
  · refine ⟨?_,?_⟩
    · intro s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      rw [hNF s h9 h10 h11,hXF.scalar s h3 h4 h5 h6 h7 h8,hWF s h3 h4 h6,hVF.scalar s h1 h2]
    · intro a h1 h2 h3 h4 h5
      rw [hNA a h5,hXF.array a h1 h2 h3 h4]
      exact hVF.array a h3
  · intro a ha
    have hn : a≠clauseValue := by
      simp only [scratchBuffers,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl <;> decide
    exact (hXC.scratch a ha).reframe (hNA a hn)
  · exact (ReadyBuffer.ofCoeffs hXC.acc).reframe (hNA _ (by decide))
  · rw [scaledClauseFactor_rect C.hd C.G C.hw]
    simpa only [clausePower,clausePrefix,K,prefixSlots_full,c'] using hOut

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
