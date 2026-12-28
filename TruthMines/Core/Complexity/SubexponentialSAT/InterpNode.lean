module

public import TruthMines.Core.Complexity.SubexponentialSAT.InterpRepeat

/-! Native construction of the shifted factor of a distinct interpolation
node and its unshifted value at the origin. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial ModularRegister
open scoped Polynomial BigOperators

theorem modularNode_val {p Q : ℕ} (hQ : Q<p) (t : Fin Q) : (modularNode p Q t).val=t.val+1 := by
  have he : modularNode p Q t=((t.val+1 : ℕ) : ZMod p) := by simp [modularNode,Nat.cast_add]
  rw [he,ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (by have := t.isLt; omega)

def nodeDiffExpr (t k : ℕ) : Expr Scalar Buffer :=
  .binary .mod (.binary .sub (.binary .add (.constant (t+1)) (.reg modulus)) (.constant (k+1))) (.reg modulus)
def nodeNegExpr (k : ℕ) : Expr Scalar Buffer :=
  .binary .mod (.binary .sub (.reg modulus) (.constant (k+1))) (.reg modulus)

theorem nodeDiff_eval {p Q J B : ℕ} [Fact p.Prime] (hQ : Q<p) (t k : Fin Q)
    (M : Registers Scalar Buffer) (h : InterpBase p J B M) :
    (nodeDiffExpr t.val k.val).Good B M ∧ (nodeDiffExpr t.val k.val).eval M=(modularNode p Q t-modularNode p Q k).val := by
  have ht : t.val+1≤p := by have := t.isLt; omega
  have hk : k.val+1≤p := by have := k.isLt; omega
  have hB := h.boundTwice
  have hA : t.val+1+M.scalar modulus≤B := by rw [h.prime]; omega
  have hS : t.val+1+M.scalar modulus-(k.val+1)≤B := (Nat.sub_le _ _).trans hA
  refine ⟨⟨⟨⟨by change t.val+1≤B; omega,h.bounded.scalar _,hA⟩,by change k.val+1≤B; omega,hS⟩,h.bounded.scalar _,(Nat.mod_le _ _).trans hS⟩,?_⟩
  change (t.val+1+M.scalar modulus-(k.val+1))%M.scalar modulus=_
  rw [h.prime,←modularNode_val hQ t,←modularNode_val hQ k,val_sub_mod]

theorem nodeNeg_eval {p Q J B : ℕ} [Fact p.Prime] (hQ : Q<p) (k : Fin Q)
    (M : Registers Scalar Buffer) (h : InterpBase p J B M) :
    (nodeNegExpr k.val).Good B M ∧ (nodeNegExpr k.val).eval M=(-modularNode p Q k).val := by
  have hk : k.val+1≤p := by have := k.isLt; omega
  have hB := h.boundTwice
  have hS : M.scalar modulus-(k.val+1)≤B := (Nat.sub_le _ _).trans (h.bounded.scalar _)
  refine ⟨⟨⟨h.bounded.scalar _,by change k.val+1≤B; omega,hS⟩,h.bounded.scalar _,(Nat.mod_le _ _).trans hS⟩,?_⟩
  have hv := val_sub_mod (0 : ZMod p) (modularNode p Q k)
  simpa [nodeNegExpr,Expr.eval,Op.eval,h.prime,modularNode_val hQ k] using hv

def nodePrepare (t k : ℕ) : Stmt Scalar Buffer :=
  .seq (.set interpShift (nodeDiffExpr t k)) (.seq (.set interpNeg (nodeNegExpr k))
    (linearFill interpLinear interpShift))

def nodePrepareCost (t k J : ℕ) : ℕ :=
  (nodeDiffExpr t k).slots+1+((nodeNegExpr k).slots+1+linearCost interpShift J)

structure NodePrepareFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠interpShift→s≠interpNeg→s≠constIndex→s≠constRem→N.scalar s=M.scalar s
  array : ∀ a,a≠interpLinear→N.array a=M.array a

theorem nodePrepare_run {p Q J B : ℕ} [Fact p.Prime] (hQ : Q<p) (t k : Fin Q)
    (P : Polynomial (ZMod p)) (z : ZMod p) (M : Registers Scalar Buffer) (h : DivisorState p J B P z M) :
    ∃ N u,u≤nodePrepareCost t.val k.val J ∧ Run B (nodePrepare t.val k.val) M N u ∧
      DivisorState p J B P z N ∧ Coeffs J (Polynomial.X+Polynomial.C (modularNode p Q t-modularNode p Q k)) (N.array interpLinear) ∧
      N.scalar interpNeg=(-modularNode p Q k).val ∧ NodePrepareFrame M N := by
  let diff := modularNode p Q t-modularNode p Q k
  let neg := -modularNode p Q k
  obtain ⟨hG,hVal⟩ := nodeDiff_eval hQ t k M h.base
  let V := M.setScalar interpShift diff.val
  have hV : Run B (.set interpShift (nodeDiffExpr t.val k.val)) M V ((nodeDiffExpr t.val k.val).slots+1) := by
    simpa only [V,diff,hVal] using Run.set M interpShift _ hG
  have hVB := h.base.reframe (hV.bounded h.base.bounded) (InterpFrame.set _ (by decide) (by decide) (by decide))
  obtain ⟨hNG,hNV⟩ := nodeNeg_eval hQ k V hVB
  let W := V.setScalar interpNeg neg.val
  have hW : Run B (.set interpNeg (nodeNegExpr k.val)) V W ((nodeNegExpr k.val).slots+1) := by
    simpa only [W,neg,hNV] using Run.set V interpNeg _ hNG
  have hWB := hVB.reframe (hW.bounded hVB.bounded) (InterpFrame.set _ (by decide) (by decide) (by decide))
  have hWShift : W.scalar interpShift=diff.val := by simp [W,V,Registers.scalar_set_ne _ (by decide : interpShift≠interpNeg)]
  have hWNeg : W.scalar interpNeg=neg.val := by simp [W]
  obtain ⟨N,u,hu,hN,hNb,hNF,hNL⟩ := linearFill_run interpLinear interpShift diff W hWB.bounded hWB.length hWB.one' hWShift
    h.linear.length (by decide) (by decide) hWB.boundTwice
  have hNB := hWB.reframe hNb (InterpFrame.ofFill hNF)
  have hWF (s : Scalar) (h1 : s≠interpShift) (h2 : s≠interpNeg) : W.scalar s=M.scalar s := by
    simp [W,V,Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2]
  have hNOut := (hNF.scalar interpOutside (by decide) (by decide)).trans ((hWF interpOutside (by decide) (by decide)).trans h.outside)
  refine ⟨N,(nodeDiffExpr t.val k.val).slots+1+((nodeNegExpr k.val).slots+1+u),?_,Run.seq hV (Run.seq hW hN),
    ⟨hNB,?_,hNOut,?_,ReadyBuffer.ofCoeffs hNL⟩,hNL,(hNF.scalar interpNeg (by decide) (by decide)).trans hWNeg,?_⟩
  · unfold nodePrepareCost; omega
  · rw [hNF.array interpDivisor (by decide)]; exact h.acc
  · exact h.scratch.reframe (hNF.array interpScratch (by decide))
  · exact ⟨fun s h1 h2 h3 h4 => (hNF.scalar s h3 h4).trans (hWF s h1 h2),fun a ha => hNF.array a ha⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
