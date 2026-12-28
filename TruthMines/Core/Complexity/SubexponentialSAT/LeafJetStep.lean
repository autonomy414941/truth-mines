module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafJetAdd

/-! One support-word payload for a separated Hasse jet. The current
word controls the complete grouped polynomial evaluation and its
actual inclusion-exclusion sign. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial GroupLabel
open scoped Polynomial BigOperators Classical

def supportEnumRoles : RadixMachine.Roles Scalar := offsetEmb 100 (by decide)

structure JetRunning {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ)
    (p J B j : ℕ) (z : ZMod p) (M : Registers Scalar Buffer) : Prop where
  base : BaseData C R p J B M
  counts : ArraySpec (bucketPrefix (fun _ : Fin (Q*d) => true) (groupCode C.hd C.vs) (Q*d)) (M.array groupCountTable)
  assignmentLength : (M.array assignment).length=d
  assignmentBits : ∀ x∈M.array assignment,x≤1
  work : ∀ a∈supportWork,ReadyBuffer p J M a
  boundCopies : g*b≤B
  boundModes : (exceptionalModes (Fin g) Q R).card≤B
  boundWord : measureWordSize g Q b R≤B
  degree : M.scalar jetDegree=j
  accu : M.scalar jetAccumulator=z.val

def jetStep (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (supportEvaluate Q g R t E) (.seq parityCompute jetAdd)

noncomputable def jetStepCost {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) (t : Fin Q) (J : ℕ) : ℕ :=
  supportEvaluateCost (supportSpecOfWord C R t []) J+parityCost d+jetAddCost

def jetWritten : List Buffer := measurements::measurementWritten

structure JetStepFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,97<s.val→s≠jetAccumulator→N.scalar s=M.scalar s
  array : ∀ a,a∉jetWritten→N.array a=M.array a

theorem supportReady_frame {M N : Registers Scalar Buffer} {B d j : ℕ} {xs : List ℕ}
    (h : RadixMachine.Ready supportEnumRoles support variableCount B 3 d j xs M)
    (hNb : BoundedLanguage.Bounded B N) (hf : JetStepFrame M N) (hN : N.scalar variableCount=d) :
    RadixMachine.Ready supportEnumRoles support variableCount B 3 d j xs N := by
  have hs (i : Fin 9) : 97<(supportEnumRoles i).val ∧ supportEnumRoles i≠jetAccumulator := by fin_cases i <;> decide
  refine ⟨⟨hNb,(hf.array support (by decide)).trans h.data.digits,?_,?_,?_,?_,h.data.valid,h.data.capacity⟩,h.length,hN,h.weight⟩
  · exact (hf.scalar _ (hs 2).1 (hs 2).2).trans h.data.free
  · exact (hf.scalar _ (hs 4).1 (hs 4).2).trans h.data.done
  · exact (hf.scalar _ (hs 5).1 (hs 5).2).trans h.data.radix
  · exact (hf.scalar _ (hs 6).1 (hs 6).2).trans h.data.one

theorem jetStep_run {d k Q g b R p J B j : ℕ} [Fact p.Prime] (C : Context d k Q g b) (t : Fin Q)
    (z : ZMod p) (M : Registers Scalar Buffer) (xs : List ℕ) (hj : j<J)
    (h : JetRunning C R p J B j z M)
    (hr : RadixMachine.Ready supportEnumRoles support variableCount B 3 d j xs M) :
    ∃ N u,u≤jetStepCost C R t J ∧ Run B (jetStep Q g R t.val (exceptionalModes (Fin g) Q R).card) M N u ∧
      JetRunning C R p J B j (z+supportWordJet C R t p j xs) N ∧ JetStepFrame M N := by
  let F := supportSpecOfWord C R t xs
  have hS : M.array support=supportPairWord F.H F.U := hr.data.digits.trans (support_decode xs hr.length hr.data.valid).symm
  have hInput : SupportInput F p J B M := ⟨h.base,h.counts,hS,h.assignmentLength,h.assignmentBits,h.work,
    h.boundCopies,h.boundModes,h.boundWord⟩
  obtain ⟨V,u,hu,hV,hVD,hVF⟩ := supportEvaluate_run F M hInput
  obtain ⟨W,v,hv,hW,hWb,hWF,hWP⟩ := parityCompute_run F V hVD.base hVD.support'
  have hWB := hVD.base.reframe hWb (BaseFrame.ofParity hWF)
  have hWj := (hWF.scalar jetDegree (by decide) (by decide) (by decide) (by decide)).trans ((hVF.scalar jetDegree (by decide)).trans h.degree)
  have hWz := (hWF.scalar jetAccumulator (by decide) (by decide) (by decide) (by decide)).trans ((hVF.scalar jetAccumulator (by decide)).trans h.accu)
  have hWC : Coeffs J (ringGroupedSum (S:=ZMod p) (familyIncidences C.G) C.L R F.t F.H F.U) (W.array measurementSum) := by
    rw [hWF.array]; exact hVD.sum
  obtain ⟨N,s,hs,hN,hNb,hNA,hNF,hNArr⟩ := jetAdd_run z _ W hWb hWB.prime hWB.boundP hj hWj hWz hWP hWC
  have hNB := hWB.reframe hNb ⟨fun s hs => hNF s (by
      simp only [baseScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),fun a _ => congrFun hNArr a⟩
  have hPres (a : Buffer) (ha : a∉jetWritten) : N.array a=M.array a := by
    rw [hNArr,hWF.array]
    exact hVF.array a (fun he => ha (he.symm ▸ (by decide : measurements∈jetWritten)))
      (fun hb => ha (List.mem_cons_of_mem _ hb))
  refine ⟨N,u+(v+s),?_,Run.seq hV (Run.seq hW hN),?_,?_⟩
  · unfold jetStepCost
    have he : supportEvaluateCost F J=supportEvaluateCost (supportSpecOfWord C R t []) J := rfl
    rw [he] at hu
    omega
  · refine ⟨hNB,?_,?_,?_,?_,h.boundCopies,h.boundModes,h.boundWord,(hNF jetDegree (by decide)).trans hWj,?_⟩
    · simpa [hPres groupCountTable (by decide)] using h.counts
    · simpa [hNArr,hWF.array] using hVD.assignmentLength
    · simpa [hNArr,hWF.array] using hVD.assignmentBits
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact (ReadyBuffer.ofCoeffs hVD.sum).reframe (congrFun (hNArr.trans hWF.array) _)
      · exact (hVD.work a ha).reframe (congrFun (hNArr.trans hWF.array) _)
    · exact hNA
  · refine ⟨?_,hPres⟩
    intro x hx hx'
    have h1 : x≠parityIndex := fun he => (show ¬97<parityIndex.val by decide) (he ▸ hx)
    have h2 : x≠parityRem := fun he => (show ¬97<parityRem.val by decide) (he ▸ hx)
    have h3 : x≠parityAcc := fun he => (show ¬97<parityAcc.val by decide) (he ▸ hx)
    have h4 : x≠parityMod := fun he => (show ¬97<parityMod.val by decide) (he ▸ hx)
    rw [hNF x hx',hWF.scalar x h1 h2 h3 h4,hVF.scalar x (by omega)]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
