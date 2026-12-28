module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafGroupGuard

/-! A selected actual clause contributes its complete scaled factor;
inactive or off-group clauses are ignored. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial BigOperators Classical

def groupScratch : List Buffer := scratchBuffers++[clauseProduct,clauseValue]

structure GroupProductState {d k Q g b R : ℕ} (C : Context d k Q g b) (G : GroupContext C R)
    (p J B : ℕ) [Fact p.Prime] (P : Polynomial (ZMod p)) (M : Registers Scalar Buffer) : Prop where
  input : InputData C G p J B M
  family' : FamilyBits k (indexedFamily C.G) (M.array family)
  acc : Coeffs J P (M.array groupProduct)
  scratch : ∀ a∈groupScratch,ReadyBuffer p J M a

structure GroupStepFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠groupSelected→s≠constIndex→s≠constRem→s≠slot→s≠slotRem→s≠selected→s≠scalePower→
    s∉LiteralPolynomialMachine.changed literalRoles→(∀ j : Fin 12,mulRoles j≠s)→
    s≠affineIndex→s≠affineRem→s≠affineFlag→N.scalar s=M.scalar s
  array : ∀ a,a≠shifted→a≠literal→a≠clauseProduct→a≠polyScratch→a≠clauseValue→a≠groupProduct→N.array a=M.array a

def groupActive (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (clauseCompute Q g R t E) (ProductUpdate.update productRoles groupProduct clauseValue polyScratch)

def groupStep (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (.set groupSelected (groupFactorGuard t)) (.ifNonzero groupSelected (groupActive Q g R t E) .skip)

def groupStepCost (Q g R t E K J : ℕ) : ℕ :=
  (groupFactorGuard t).slots+2+clauseCost Q g R t E K J+productCost J+1

theorem groupStep_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b)
    (G : GroupContext C R) (P : Polynomial (ZMod p)) (M : Registers Scalar Buffer)
    (c : Fin ((clauseBase (2*d))^k)) (h : GroupProductState C G p J B P M)
    (hc : M.scalar clause=c.val) :
    let K := (clauseBase (2*d))^k*(2*d)
    let E := (exceptionalModes (Fin g) Q R).card
    ∃ N u,u≤groupStepCost Q g R G.t.val E K J ∧
      Run B (groupStep Q g R G.t.val E) M N u ∧ GroupProductState C G p J B (P*groupFactor G p c) N ∧
      GroupStepFrame M N := by
  dsimp only
  let K := (clauseBase (2*d))^k*(2*d)
  let E := (exceptionalModes (Fin g) Q R).card
  obtain ⟨hg,hv⟩ := groupFactorGuard_eval h.input h.family' c hc
  let V := M.setScalar groupSelected ((groupFactorGuard G.t.val).eval M)
  have hV : Run B (.set groupSelected (groupFactorGuard G.t.val)) M V ((groupFactorGuard G.t.val).slots+1) :=
    Run.set M _ _ hg
  have hVI := h.input.reframe (hV.bounded h.input.bounded) (static_set _ (by decide))
  have hSelect : V.scalar groupSelected=(decide (activeGroupFactor G c)).toNat := by simp [V,hv]
  by_cases ha : activeGroupFactor G c
  · let c' := (factorSlotEquiv C.G C.hw).symm ⟨c,ha.1⟩
    have he : factorCode C.G C.hw c'=c :=
      congrArg Subtype.val ((factorSlotEquiv C.G C.hw).apply_symm_apply ⟨c,ha.1⟩)
    have hVC : V.scalar clause=(factorCode C.G C.hw c').val := by
      dsimp only [V]
      rw [he,Registers.scalar_set_ne _ (by decide : clause≠groupSelected),hc]
    have hS : ∀ a∈scratchBuffers,ReadyBuffer p J V a := fun a hA => (h.scratch a (List.mem_append_left _ hA)).reframe rfl
    have hCP := h.scratch clauseProduct (by decide)
    have hCV := h.scratch clauseValue (by decide)
    obtain ⟨W,t,ht,hW,hWI,hWF,hWS,hWA,hWV⟩ := clauseCompute_run C G c' V hVI hVC hS hCP.length hCV.length
    have hWV' : Coeffs J (groupFactor G p c) (W.array clauseValue) := by
      rw [groupFactor_active G c ha]
      exact hWV
    have hWAcc : Coeffs J P (W.array groupProduct) := by
      rw [hWF.array _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.acc
    obtain ⟨N,u,hu,hN,hNb,hNF,hNA,hNT⟩ := ProductUpdate.update_run productRoles groupProduct clauseValue polyScratch P
      (groupFactor G p c) W B hWI.bounded hWI.boundSquare hWI.length hWI.one' hWI.prime hWAcc hWV'
      ((hWS polyScratch (by decide)).prefix _) (by decide) (by decide) (by decide) mul_length
    have hNI := hWI.reframe hNb (product_preserves_source hN (sourceArray_ne (by decide)) (sourceArray_ne (by decide)) hNF)
    refine ⟨N,(groupFactorGuard G.t.val).slots+1+(1+(t+u)),?_,Run.seq hV (Run.ifTrue (by simp [hSelect,ha]) (Run.seq hW hN)),?_,?_⟩
    · unfold groupStepCost productCost; omega
    · refine ⟨hNI,?_,hNA,?_⟩
      · rw [hNF.array family (by decide) (by decide),hWF.array family (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact h.family'
      · intro a hA
        simp only [groupScratch,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hA
        rcases hA with hA|rfl|rfl
        · simp only [scratchBuffers,List.mem_cons,List.not_mem_nil,or_false] at hA
          rcases hA with rfl|rfl|rfl
          · exact (hWS shifted (by decide)).reframe (hNF.array _ (by decide) (by decide))
          · exact (hWS literal (by decide)).reframe (hNF.array _ (by decide) (by decide))
          · exact ReadyBuffer.ofCoeffs hNT
        · exact hWA.reframe (hNF.array _ (by decide) (by decide))
        · exact (ReadyBuffer.ofCoeffs hWV').reframe (hNF.array _ (by decide) (by decide))
    · refine ⟨?_,?_⟩
      · intro s h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        rw [hNF.scalar s h8,hWF.scalar s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11]
        exact Registers.scalar_set_ne _ h0 _
      · intro a h1 h2 h3 h4 h5 h6
        rw [hNF.array a h6 h4,hWF.array a h1 h2 h3 h4 h5]
        rfl
  · refine ⟨V,(groupFactorGuard G.t.val).slots+1+2,?_,Run.seq hV (Run.ifFalse (by simp [hSelect,ha]) (Run.skip V)),?_,?_⟩
    · unfold groupStepCost; omega
    · rw [groupFactor_inactive G c ha,mul_one]
      exact ⟨hVI,h.family',h.acc,fun a h' => (h.scratch a h').reframe rfl⟩
    · exact ⟨fun s h0 _ _ _ _ _ _ _ _ _ _ _ => Registers.scalar_set_ne _ h0 _,fun _ _ _ _ _ _ _ => rfl⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
