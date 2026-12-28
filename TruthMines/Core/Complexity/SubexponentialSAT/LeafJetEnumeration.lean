module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafJetStep

/-! Traverse exactly the support pairs with cardinality at most the
requested Hasse degree. This is the small-support enumeration, not
an unrestricted ternary traversal. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial BigOperators Classical

theorem support_enum_ne {s : Scalar} (hs : 108<s.val) : ∀ j : Fin 9,supportEnumRoles j≠s := by
  intro j he
  have hj : (supportEnumRoles j).val≤108 := by fin_cases j <;> decide
  rw [he] at hj
  omega

theorem base_support_frame {M N : Registers Scalar Buffer}
    (h : RadixMachine.SamePayload supportEnumRoles support M N) : BaseFrame M N := by
  refine ⟨?_,?_⟩
  · intro s hs
    apply h.1
    simp only [baseScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro a ha
    exact h.2 a ((baseArray_ne (by decide : support∉baseArrays) a ha).symm)

theorem JetRunning.afterSupport {d k Q g b R p J B j : ℕ} {C : Context d k Q g b} {z : ZMod p}
    {M N : Registers Scalar Buffer} (h : JetRunning C R p J B j z M)
    (hN : BoundedLanguage.Bounded B N) (hf : RadixMachine.SamePayload supportEnumRoles support M N) :
    JetRunning C R p J B j z N := by
  refine ⟨h.base.reframe hN (base_support_frame hf),?_,?_,?_,?_,h.boundCopies,h.boundModes,h.boundWord,
    (hf.1 jetDegree (by decide)).trans h.degree,(hf.1 jetAccumulator (by decide)).trans h.accu⟩
  · simpa [hf.2 groupCountTable (by decide)] using h.counts
  · simpa [hf.2 assignment (by decide)] using h.assignmentLength
  · simpa [hf.2 assignment (by decide)] using h.assignmentBits
  · intro a ha
    have hn : support≠a := by
      simp only [supportWork,measurementWork,groupWork,assignmentScratch,groupScratch,scratchBuffers,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|((rfl|rfl|rfl)|(rfl|rfl))|rfl <;> decide
    exact (h.work a ha).reframe (hf.2 a hn)

structure JetEnumFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,108<s.val→N.scalar s=M.scalar s
  array : ∀ a,a≠support→a∉jetWritten→N.array a=M.array a

def jetEnum (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  RadixMachine.visitExpr supportEnumRoles support variableCount (by decide) (jetStep Q g R t E)

noncomputable def jetEnumCost {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) (t : Fin Q) (J j : ℕ) : ℕ :=
  (jetStepCost C R t J+13*d+5)*smallSupportPairs (Fin d) j+1

theorem jetEnum_run {d k Q g b R p J B j : ℕ} [Fact p.Prime] (C : Context d k Q g b) (t : Fin Q)
    (M : Registers Scalar Buffer) (hj : j<J) (h : JetRunning C R p J B j 0 M)
    (hReady : RadixMachine.Ready supportEnumRoles support variableCount B 3 d j (List.replicate d 0) M) :
    ∃ N u,u≤jetEnumCost C R t J j ∧ Run B (jetEnum Q g R t.val (exceptionalModes (Fin g) Q R).card) M N u ∧
      JetRunning C R p J B j (ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j) N ∧ JetEnumFrame M N := by
  let E := (exceptionalModes (Fin g) Q R).card
  let P (hist : List (List ℕ)) (N : Registers Scalar Buffer) : Prop :=
    JetRunning C R p J B j ((hist.map (supportWordJet C R t p j)).sum) N ∧ JetEnumFrame M N
  have hStable (hist : List (List ℕ)) (V W : Registers Scalar Buffer)
      (hf : RadixMachine.SamePayload supportEnumRoles support V W) (hW : BoundedLanguage.Bounded B W) (hV : P hist V) : P hist W :=
    ⟨hV.1.afterSupport hW hf,⟨fun s hs => (hf.1 s (support_enum_ne hs)).trans (hV.2.scalar s hs),
      fun a h1 h2 => (hf.2 a h1.symm).trans (hV.2.array a h1 h2)⟩⟩
  have hStep (hist : List (List ℕ)) (xs : List ℕ) (V : Registers Scalar Buffer)
      (hr : RadixMachine.Ready supportEnumRoles support variableCount B 3 d j xs V) (hV : P hist V) :
      ∃ N u,u≤jetStepCost C R t J ∧ Run B (jetStep Q g R t.val E) V N u ∧
        RadixMachine.Ready supportEnumRoles support variableCount B 3 d j xs N ∧ P (xs::hist) N := by
    obtain ⟨N,u,hu,hN,hND,hF⟩ := jetStep_run C t _ V xs hj hV.1 hr
    refine ⟨N,u,hu,hN,supportReady_frame hr hND.base.bounded hF hND.base.variables',?_⟩
    refine ⟨?_,⟨fun s hs => (hF.scalar s (by omega) (fun he => (show ¬108<jetAccumulator.val by decide) (he ▸ hs))).trans (hV.2.scalar s hs),
      fun a h1 h2 => (hF.array a h2).trans (hV.2.array a h1 h2)⟩⟩
    simpa [List.map_cons,List.sum_cons,add_comm] using hND
  have hdB : d≤B := h.base.variables' ▸ h.base.bounded.scalar variableCount
  have hStart : P [] M := ⟨h,⟨fun _ _ => rfl,fun _ _ _ => rfl⟩⟩
  obtain ⟨N,l,u,hnd,hset,hu,hN,hNb,hNP⟩ := RadixMachine.visitExpr_all_framed supportEnumRoles support variableCount
    (by decide) B 3 d j (jetStepCost C R t J) (by decide) hdB (jetStep Q g R t.val E) P hStable hStep M hReady hStart
  have hu' := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (validRadixWords_ternary_card_le d j)) 1)
  have he : (l.reverse.map (supportWordJet C R t p j)).sum=
      ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j := by
    have hn : l.reverse.Nodup := List.nodup_reverse.mpr hnd
    rw [←List.sum_toFinset _ hn,List.toFinset_reverse,hset,supportWordJet_sum]
  have hPN := hNP.1
  change JetRunning C R p J B j ((l.reverse.map (supportWordJet C R t p j)).sum) N at hPN
  rw [he] at hPN
  exact ⟨N,u,hu',hN,hPN,hNP.2⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
