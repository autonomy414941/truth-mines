module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafMeasurementProduct

/-! The complete product over all group contributions for one actual
measurement assignment. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial GroupLabel
open scoped BigOperators Polynomial Classical

noncomputable def measurementContribution {d k Q g b R : ℕ} {C : Context d k Q g b} (F : MeasurementSpec C R)
    (p : ℕ) : Polynomial (ZMod p) :=
  ∏ a,groupContribution (F.groupSpec a) p

def measurementCompute (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (constantFill measurementProduct one) (measurementLoop Q g R t E)

noncomputable def measurementComputeCost {d k Q g b R : ℕ} {C : Context d k Q g b} (F : MeasurementSpec C R) (J : ℕ) : ℕ :=
  constantCost one J+measurementLoopCost F J

theorem measurementCompute_run {d k Q g b R p J B : ℕ} [Fact p.Prime] {C : Context d k Q g b}
    (F : MeasurementSpec C R) (M : Registers Scalar Buffer) (h : GroupSumInput (F.groupSpec ⟨0,C.hg⟩) p J B M)
    (hAcc : (M.array measurementProduct).length=J) :
    ∃ N u,u≤measurementComputeCost F J ∧ Run B (measurementCompute Q g R F.t.val (exceptionalModes (Fin g) Q R).card) M N u ∧
      MeasurementRunning F p J B (measurementContribution F p) N ∧ MeasurementGroupFrame M N := by
  have hOneVal : (1 : ZMod p).val=1 := by
    have hp := (Fact.out : p.Prime).one_lt
    simp [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp]
  obtain ⟨V,t,ht,hV,hVb,hVF,hVP⟩ := constantFill_run measurementProduct one (1 : ZMod p) M h.base.bounded h.base.length h.base.one'
    (h.base.one'.trans hOneVal.symm) hAcc (by decide) (by decide)
  have hVB := h.base.reframe hVb (BaseFrame.ofConstant hVF (by decide))
  have hStart : MeasurementRunning F p J B 1 V := by
    refine ⟨hVB,?_,?_,?_,?_,?_,by simpa using hVP,?_⟩
    · simpa [hVF.array groupCountTable (by decide)] using h.counts
    · exact (hVF.array support (by decide)).trans h.support'
    · simpa [MeasurementSpec.groupSpec,hVF.array measurements (by decide)] using h.measure'
    · simpa [hVF.array assignment (by decide)] using h.assignmentLength
    · simpa [hVF.array assignment (by decide)] using h.assignmentBits
    · intro a ha
      have hn : a≠measurementProduct := by
        simp only [groupWork,assignmentScratch,groupScratch,scratchBuffers,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|((rfl|rfl|rfl)|(rfl|rfl))|rfl <;> decide
      exact (h.work a ha).reframe (hVF.array a hn)
  obtain ⟨N,u,hu,hN,hND,hNF⟩ := measurementLoop_run F V hStart
  refine ⟨N,t+u,by unfold measurementComputeCost; omega,Run.seq hV hN,?_,?_⟩
  · simpa only [measurementPrefix,prefixSlots_full,measurementContribution] using hND
  · refine ⟨?_,fun a h1 h2 h3 => (hNF.array a h1 h2 h3).trans (hVF.array a h3)⟩
    intro s hs
    have h1 : s≠constIndex := fun he => (show ¬82<constIndex.val from by decide) (he ▸ hs)
    have h2 : s≠constRem := fun he => (show ¬82<constRem.val from by decide) (he ▸ hs)
    exact (hNF.scalar s hs).trans (hVF.scalar s h1 h2)

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
