module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafMeasurementWord

/-! One measurement-word payload: multiply all actual group sums,
then accumulate the result into the support-pair polynomial. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial GroupLabel
open scoped Polynomial BigOperators Classical

def measurementEnumLen : Scalar := 83
def measurementEnumRoles : RadixMachine.Roles Scalar := offsetEmb 84 (by decide)
def measurementZero : Scalar := 93

def measurementWork : List Buffer := measurementProduct::groupWork
def measurementWritten : List Buffer := measurementSum::measurementProduct::groupDigits::assignmentWritten

structure SupportRunning {d k Q g b R : ℕ} {C : Context d k Q g b} (F : SupportSpec C R)
    (p J B : ℕ) [Fact p.Prime] (P : Polynomial (ZMod p)) (M : Registers Scalar Buffer) : Prop where
  base : BaseData C R p J B M
  counts : ArraySpec (bucketPrefix (fun _ : Fin (Q*d) => true) (groupCode C.hd C.vs) (Q*d)) (M.array groupCountTable)
  support' : M.array support=supportPairWord F.H F.U
  assignmentLength : (M.array assignment).length=d
  assignmentBits : ∀ z∈M.array assignment,z≤1
  sum : Coeffs J P (M.array measurementSum)
  work : ∀ a∈measurementWork,ReadyBuffer p J M a

def measurementStep (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (measurementCompute Q g R t E) (sumUpdate measurementSum measurementProduct polyScratch)

noncomputable def measurementStepCost {d k Q g b R : ℕ} {C : Context d k Q g b} (F : SupportSpec C R) (J : ℕ) : ℕ :=
  measurementComputeCost (F.measureSpec []) J+sumCost measurementSum measurementProduct J

structure MeasurementStepFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,82<s.val→N.scalar s=M.scalar s
  array : ∀ a,a∉measurementWritten→N.array a=M.array a

theorem sum_outer_high {M N : Registers Scalar Buffer} {acc tmp : Buffer} (h : SumUpdateFrame acc tmp M N)
    (s : Scalar) (hs : 82<s.val) : N.scalar s=M.scalar s := sum_outer h s (Or.inr hs)

theorem measurementReady_frame {M N : Registers Scalar Buffer} {B q m : ℕ} {xs : List ℕ}
    (h : RadixMachine.Ready measurementEnumRoles measurements measurementEnumLen B q m m xs M)
    (hNb : BoundedLanguage.Bounded B N) (hf : MeasurementStepFrame M N) :
    RadixMachine.Ready measurementEnumRoles measurements measurementEnumLen B q m m xs N := by
  have hs (j : Fin 9) : 82<(measurementEnumRoles j).val := by fin_cases j <;> decide
  refine ⟨⟨hNb,(hf.array measurements (by decide)).trans h.data.digits,?_,?_,?_,?_,h.data.valid,h.data.capacity⟩,
    h.length,(hf.scalar measurementEnumLen (by decide)).trans h.length_reg,h.weight⟩
  · exact (hf.scalar _ (hs 2)).trans h.data.free
  · exact (hf.scalar _ (hs 4)).trans h.data.done
  · exact (hf.scalar _ (hs 5)).trans h.data.radix
  · exact (hf.scalar _ (hs 6)).trans h.data.one

theorem measurementStep_run {d k Q g b R p J B : ℕ} [Fact p.Prime] {C : Context d k Q g b}
    (F : SupportSpec C R) (P : Polynomial (ZMod p)) (M : Registers Scalar Buffer) (xs : List ℕ)
    (h : SupportRunning F p J B P M)
    (hr : RadixMachine.Ready measurementEnumRoles measurements measurementEnumLen B (measureRadix g Q)
      (measureWordSize g Q b R) (measureWordSize g Q b R) xs M) :
    ∃ N u,u≤measurementStepCost F J ∧ Run B (measurementStep Q g R F.t.val (exceptionalModes (Fin g) Q R).card) M N u ∧
      SupportRunning F p J B (P+measurementWordContribution F p xs) N ∧ MeasurementStepFrame M N := by
  let G := F.measureSpec xs
  have hWord : MeasurementTable.word R G.y=xs := word_decodeMeasurement R xs hr.length hr.data.valid
  have hMeas : ArraySpec (MeasurementTable.value R G.y) (M.array measurements) := by
    rw [hr.data.digits,←hWord]
    exact ArraySpec.ofFn _
  have hInput : GroupSumInput (G.groupSpec ⟨0,C.hg⟩) p J B M :=
    ⟨h.base,h.counts,h.support',hMeas,h.assignmentLength,h.assignmentBits,fun a ha => h.work a (List.mem_cons_of_mem _ ha)⟩
  obtain ⟨V,u,hu,hV,hVD,hVF⟩ := measurementCompute_run G M hInput (h.work measurementProduct (by decide)).length
  have hVSum : Coeffs J P (V.array measurementSum) := by rw [hVF.array _ (by decide) (by decide) (by decide)]; exact h.sum
  obtain ⟨N,t,ht,hN,hNb,hNF,hNS,hNT⟩ := sumUpdate_run measurementSum measurementProduct polyScratch P
    (measurementContribution G p) V hVD.base.bounded hVD.base.length hVD.base.one' hVD.base.prime hVD.base.boundP hVSum hVD.acc
    (hVD.work polyScratch (by decide)).length (by decide) (by decide)
  have hNB := hVD.base.reframe hNb (BaseFrame.ofSum hNF (by decide) (by decide))
  have hPres (a : Buffer) (h1 : a≠measurementSum) (h2 : a≠polyScratch) (h3 : a≠groupDigits)
      (h4 : a∉assignmentWritten) (h5 : a≠measurementProduct) : N.array a=M.array a :=
    (hNF.array a h1 h2).trans (hVF.array a h3 h4 h5)
  have hWork (a : Buffer) (ha : a∈measurementWork) : ReadyBuffer p J N a := by
    have h1 : a≠measurementSum := by
      simp only [measurementWork,groupWork,assignmentScratch,groupScratch,scratchBuffers,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|((rfl|rfl|rfl)|(rfl|rfl))|rfl <;> decide
    by_cases he : a=polyScratch
    · subst a; exact ReadyBuffer.ofCoeffs hNT
    · rcases List.mem_cons.mp ha with rfl|ha
      · exact (ReadyBuffer.ofCoeffs hVD.acc).reframe (hNF.array _ h1 he)
      · exact (hVD.work a ha).reframe (hNF.array _ h1 he)
  refine ⟨N,u+t,?_,Run.seq hV hN,?_,?_⟩
  · unfold measurementStepCost
    have hEq : measurementComputeCost G J=measurementComputeCost (F.measureSpec []) J := rfl
    rw [hEq] at hu
    omega
  · refine ⟨hNB,?_,?_,?_,?_,hNS,hWork⟩
    · simpa [hPres groupCountTable (by decide) (by decide) (by decide) (by decide) (by decide)] using h.counts
    · exact (hPres support (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.support'
    · rw [hNF.array assignment (by decide) (by decide)]; exact hVD.assignmentLength
    · simpa [hNF.array assignment (by decide) (by decide)] using hVD.assignmentBits
  · refine ⟨fun s hs => (sum_outer_high hNF s hs).trans (hVF.scalar s hs),?_⟩
    intro a ha
    have neq (b : Buffer) (hb : b∈measurementWritten) : a≠b := fun he => ha (he.symm ▸ hb)
    exact hPres a (neq _ (by decide)) (neq _ (by decide)) (neq _ (by decide))
      (fun h' => ha (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')))) (neq _ (by decide))

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
