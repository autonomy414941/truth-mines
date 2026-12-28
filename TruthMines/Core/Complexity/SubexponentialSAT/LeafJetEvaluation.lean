module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafJetEnumeration

/-! Compute one full separated Hasse jet with actual initialization
of the bounded ternary word and its runtime weight cap. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial GroupLabel
open scoped Polynomial Classical

structure JetInput {d k Q g b : ℕ} (C : Context d k Q g b) (R p J B : ℕ) (M : Registers Scalar Buffer) : Prop where
  base : BaseData C R p J B M
  counts : ArraySpec (bucketPrefix (fun _ : Fin (Q*d) => true) (groupCode C.hd C.vs) (Q*d)) (M.array groupCountTable)
  assignmentLength : (M.array assignment).length=d
  assignmentBits : ∀ x∈M.array assignment,x≤1
  work : ∀ a∈supportWork,ReadyBuffer p J M a
  boundCopies : g*b≤B
  boundModes : (exceptionalModes (Fin g) Q R).card≤B
  boundWord : measureWordSize g Q b R≤B

def jetEvaluate (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (.set jetAccumulator (.constant 0)) (.seq (RadixMachine.init supportEnumRoles support variableCount jetDegree 3)
    (jetEnum Q g R t E))

noncomputable def jetEvaluateCost {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) (t : Fin Q) (J j : ℕ) : ℕ :=
  2+RadixMachine.initCost (A:=Buffer) supportEnumRoles variableCount jetDegree 3 d+jetEnumCost C R t J j

theorem jetEvaluate_run {d k Q g b R p J B j : ℕ} [Fact p.Prime] (C : Context d k Q g b) (t : Fin Q)
    (M : Registers Scalar Buffer) (h : JetInput C R p J B M) (hDeg : M.scalar jetDegree=j) (hj : j<J) :
    ∃ N u,u≤jetEvaluateCost C R t J j ∧ Run B (jetEvaluate Q g R t.val (exceptionalModes (Fin g) Q R).card) M N u ∧
      JetRunning C R p J B j (ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j) N ∧ JetEnumFrame M N := by
  let V := M.setScalar jetAccumulator 0
  have hV : Run B (.set jetAccumulator (.constant 0)) M V 2 := Run.set M _ _ (Nat.zero_le _)
  have hVb := hV.bounded h.base.bounded
  have hVB := h.base.reframe hVb (baseSet 0 (by decide : jetAccumulator∉baseScalars))
  have hVj : V.scalar jetDegree=j := by simpa [V,Registers.scalar_set_ne _ (by decide : jetDegree≠jetAccumulator)] using hDeg
  have h3 : 3≤B := by
    have := h.base.boundMeasurement
    have hD : 0<(g*g)^Q := by have := C.hg; positivity
    omega
  obtain ⟨W,u,hu,hW,hWR,hWF⟩ := RadixMachine.init_run supportEnumRoles support variableCount jetDegree B 3 d j
    (by decide) h3 (by decide) (by decide) V hVb hVB.variables' hVj
  have hWB := hVB.reframe hWR.data.bounded (base_support_frame hWF)
  have hStart : JetRunning C R p J B j 0 W := by
    refine ⟨hWB,?_,?_,?_,?_,h.boundCopies,h.boundModes,h.boundWord,(hWF.1 jetDegree (by decide)).trans hVj,?_⟩
    · simpa [hWF.2 groupCountTable (by decide),V] using h.counts
    · simpa [hWF.2 assignment (by decide),V] using h.assignmentLength
    · simpa [hWF.2 assignment (by decide),V] using h.assignmentBits
    · intro a ha
      have hn : support≠a := by
        simp only [supportWork,measurementWork,groupWork,assignmentScratch,groupScratch,scratchBuffers,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl|((rfl|rfl|rfl)|(rfl|rfl))|rfl <;> decide
      exact (h.work a ha).reframe (hWF.2 a hn)
    · rw [hWF.1 jetAccumulator (by decide)]
      simp [V]
  obtain ⟨N,t',ht,hN,hND,hNF⟩ := jetEnum_run C t W hj hStart hWR
  refine ⟨N,2+(u+t'),by unfold jetEvaluateCost; omega,Run.seq hV (Run.seq hW hN),hND,?_⟩
  refine ⟨?_,fun a h1 h2 => (hNF.array a h1 h2).trans (hWF.2 a h1.symm)⟩
  intro s hs
  rw [hNF.scalar s hs,hWF.1 s (support_enum_ne hs)]
  have hne : s≠jetAccumulator := fun he => (show ¬108<jetAccumulator.val by decide) (he ▸ hs)
  exact Registers.scalar_set_ne _ hne _

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
