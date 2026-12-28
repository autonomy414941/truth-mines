module

public import TruthMines.Core.Complexity.SubexponentialSAT.InterpNodeValue

/-! Complete finite Hasse interpolation of the actual computed jet
table, directly evaluating at zero. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial BigOperators Classical

noncomputable def nodeValuePrefix {d k Q g b : ℕ} (C : Context d k Q g b) (R p J i : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ t∈prefixSlots Q i,finiteNodeValue (modularNode p Q) J t
    (fun j => ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j.val)

def nodeValueLoop (Q : ℕ) : Stmt Scalar Buffer := unroll Q (fun t => nodeValueCompute Q t.val)
def interpolate (Q : ℕ) : Stmt Scalar Buffer := .seq (.set interpAcc (.constant 0)) (nodeValueLoop Q)

noncomputable def interpolateCost (p Q J : ℕ) : ℕ :=
  2+((univ : Finset (Fin Q)).sup fun t => nodeValueCost p Q J t.val)*Q+1

theorem interpolate_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b)
    (hQ : Q<p) (hJ : 0<J) (M : Registers Scalar Buffer) (h : InterpBase p J B M)
    (hTable : ArraySpec (jetTableValue C R p J) (M.array jets)) (hWork : ∀ a∈interpWork,ReadyBuffer p J M a) :
    ∃ N u,u ≤ interpolateCost p Q J ∧ Run B (interpolate Q) M N u ∧
      InterpRunning C R p J B (finiteResidueCount (familyIncidences C.G) C.L p R J) N ∧ NodeValueFrame M N := by
  let V := M.setScalar interpAcc 0
  have hV : Run B (.set interpAcc (.constant 0)) M V 2 := Run.set M _ _ (Nat.zero_le _)
  have hVB := h.reframe (hV.bounded h.bounded) (InterpFrame.set _ (by decide) (by decide) (by decide))
  let cost := (univ : Finset (Fin Q)).sup (fun t => nodeValueCost p Q J t.val)
  let I (i : ℕ) (N : Registers Scalar Buffer) : Prop :=
    InterpRunning C R p J B (nodeValuePrefix C R p J i) N ∧ NodeValueFrame M N
  have hStart : I 0 V := ⟨⟨hVB,hTable,fun a ha => (hWork a ha).reframe rfl,by simp [V,nodeValuePrefix,prefixSlots_zero]⟩,
    ⟨fun s hs => by
      have hn : s≠interpAcc := fun he => (show ¬ (interpAcc.val<16 ∨ 125 < interpAcc.val) by decide) (he ▸ hs)
      exact Registers.scalar_set_ne _ hn _,fun _ _ => rfl⟩⟩
  have hStep (t : Fin Q) (W : Registers Scalar Buffer) (_hW : BoundedLanguage.Bounded B W) (hWI : I t.val W) :
      ∃ N u,u≤cost ∧ Run B (nodeValueCompute Q t.val) W N u ∧ BoundedLanguage.Bounded B N ∧ I (t.val+1) N := by
    obtain ⟨N,u,hu,hN,hND,hNF⟩ := nodeValueCompute_run C t hQ hJ _ W hWI.1
    refine ⟨N,u,hu.trans (le_sup (f:=fun t => nodeValueCost p Q J t.val) (mem_univ t)),hN,hND.base.bounded,?_⟩
    refine ⟨?_,⟨fun s hs => (hNF.scalar s hs).trans (hWI.2.scalar s hs),
      fun a ha => (hNF.array a ha).trans (hWI.2.array a ha)⟩⟩
    have he : nodeValuePrefix C R p J (t.val+1)=nodeValuePrefix C R p J t.val+
        finiteNodeValue (modularNode p Q) J t (fun j => ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j.val) := by
      unfold nodeValuePrefix
      rw [prefixSlots_succ t.isLt,sum_insert (by simp [prefixSlots]),add_comm]
    rw [he]
    exact hND
  obtain ⟨N,u,hu,hN,_,hNI⟩ := unroll_run Q (fun t => nodeValueCompute Q t.val) B cost I hStep V hVB.bounded hStart
  refine ⟨N,2+u,by unfold interpolateCost; dsimp only [cost] at hu; omega,Run.seq hV hN,?_,hNI.2⟩
  simpa only [nodeValuePrefix,prefixSlots_full,finiteResidueCount,finiteHasseValue] using hNI.1

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
