module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafGroupSum

/-! Multiply the complete group sums for one actual measurement word.
Every group is processed, including empty groups; the group count
controls only the binary assignment traversal within that group. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial GroupLabel
open scoped Polynomial BigOperators Classical

structure MeasurementSpec {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) where
  t : Fin Q
  H : Finset (Fin d)
  U : Finset (Fin d)
  sub : U⊆H
  y : Fin g→GroupMeasurements (Fin g) Q b R

def MeasurementSpec.groupSpec {d k Q g b R : ℕ} {C : Context d k Q g b} (F : MeasurementSpec C R) (a : Fin g) : GroupSpec C R :=
  ⟨F.t,a,F.H,F.U,F.sub,F.y⟩

noncomputable def measurementPrefix {d k Q g b R : ℕ} {C : Context d k Q g b} (F : MeasurementSpec C R)
    (p i : ℕ) : Polynomial (ZMod p) :=
  ∏ a∈prefixSlots g i,groupContribution (F.groupSpec a) p

structure MeasurementRunning {d k Q g b R : ℕ} {C : Context d k Q g b} (F : MeasurementSpec C R)
    (p J B : ℕ) [Fact p.Prime] (P : Polynomial (ZMod p)) (M : Registers Scalar Buffer) : Prop where
  base : BaseData C R p J B M
  counts : ArraySpec (bucketPrefix (fun _ : Fin (Q*d) => true) (groupCode C.hd C.vs) (Q*d)) (M.array groupCountTable)
  support' : M.array support=supportPairWord F.H F.U
  measure' : ArraySpec (MeasurementTable.value R F.y) (M.array measurements)
  assignmentLength : (M.array assignment).length=d
  assignmentBits : ∀ z∈M.array assignment,z≤1
  acc : Coeffs J P (M.array measurementProduct)
  work : ∀ a∈groupWork,ReadyBuffer p J M a

def measurementGroup (Q g R t E a : ℕ) : Stmt Scalar Buffer :=
  .seq (groupSumCompute Q g R t E a) (ProductUpdate.update productRoles measurementProduct groupSum polyScratch)

def measurementGroupCost (Q g R t E K FC d b m J a : ℕ) : ℕ :=
  groupSumCost Q g R t E K FC d b m J a+productCost J

structure MeasurementGroupFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,82<s.val→N.scalar s=M.scalar s
  array : ∀ a,a≠groupDigits→a∉assignmentWritten→a≠measurementProduct→N.array a=M.array a

theorem BaseFrame.ofProduct {M N : Registers Scalar Buffer} {B u : ℕ} {acc arg tmp : Buffer}
    (h : Run B (ProductUpdate.update productRoles acc arg tmp) M N u)
    (hf : ProductUpdate.Frame productRoles acc tmp M N) (hA : acc∉baseArrays) (hT : tmp∉baseArrays) : BaseFrame M N := by
  refine ⟨?_,fun a ha => hf.array a (baseArray_ne hA a ha) (baseArray_ne hT a ha)⟩
  intro s hs
  apply h.scalar_preserved s
  apply product_readonly <;>
    (simp only [baseScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
     rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)

theorem product_outer {M N : Registers Scalar Buffer} {acc tmp : Buffer} (hf : ProductUpdate.Frame productRoles acc tmp M N)
    (s : Scalar) (hs : 82<s.val) : N.scalar s=M.scalar s := by
  apply hf.scalar
  intro j he
  have hj : (mulRoles j).val≤43 := by fin_cases j <;> decide
  change mulRoles j=s at he
  rw [he] at hj
  omega

theorem measurementGroup_run {d k Q g b R p J B : ℕ} [Fact p.Prime] {C : Context d k Q g b}
    (F : MeasurementSpec C R) (a : Fin g) (P : Polynomial (ZMod p)) (M : Registers Scalar Buffer)
    (h : MeasurementRunning F p J B P M) :
    let K := (clauseBase (2*d))^k*(2*d)
    let FC := (clauseBase (2*d))^k
    let E := (exceptionalModes (Fin g) Q R).card
    let m := groupSize C F.t a
    ∃ N u,u≤measurementGroupCost Q g R F.t.val E K FC d b m J a.val ∧
      Run B (measurementGroup Q g R F.t.val E a.val) M N u ∧
      MeasurementRunning F p J B (P*groupContribution (F.groupSpec a) p) N ∧ MeasurementGroupFrame M N := by
  dsimp only
  let K := (clauseBase (2*d))^k*(2*d)
  let FC := (clauseBase (2*d))^k
  let E := (exceptionalModes (Fin g) Q R).card
  let G := F.groupSpec a
  let A := groupContribution G p
  have hInput : GroupSumInput G p J B M :=
    ⟨h.base,h.counts,h.support',h.measure',h.assignmentLength,h.assignmentBits,h.work⟩
  obtain ⟨V,u,hu,hV,hVD,hVF⟩ := groupSumCompute_run G M hInput
  have hVA : Coeffs J P (V.array measurementProduct) := by rw [hVF.array _ (by decide) (by decide)]; exact h.acc
  obtain ⟨N,t,ht,hN,hNb,hNF,hNP,hNT⟩ := ProductUpdate.update_run productRoles measurementProduct groupSum polyScratch P A V
    B hVD.base.bounded hVD.base.boundSquare hVD.base.length hVD.base.one' hVD.base.prime hVA hVD.sum
    ((hVD.scratch polyScratch (by decide)).prefix _) (by decide) (by decide) (by decide) mul_length
  have hNB := hVD.base.reframe hNb (BaseFrame.ofProduct hN hNF (by decide) (by decide))
  have hPres (a : Buffer) (h1 : a≠groupDigits) (h2 : a∉assignmentWritten) (h3 : a≠measurementProduct)
      (h4 : a≠polyScratch) : N.array a=M.array a :=
    (hNF.array a h3 h4).trans (hVF.array a h1 h2)
  have hWork (z : Buffer) (hz : z∈groupWork) : ReadyBuffer p J N z := by
    have h1 : z≠measurementProduct := by
      simp only [groupWork,assignmentScratch,groupScratch,scratchBuffers,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|((rfl|rfl|rfl)|(rfl|rfl))|rfl <;> decide
    by_cases he : z=polyScratch
    · subst z; exact ReadyBuffer.ofCoeffs hNT
    · rcases List.mem_cons.mp hz with rfl|hz
      · exact (ReadyBuffer.ofCoeffs hVD.sum).reframe (hNF.array _ h1 he)
      · exact (hVD.scratch z hz).reframe (hNF.array _ h1 he)
  refine ⟨N,u+t,?_,Run.seq hV hN,?_,?_⟩
  · unfold measurementGroupCost
    dsimp only [G,MeasurementSpec.groupSpec] at hu
    unfold productCost
    omega
  · refine ⟨hNB,?_,?_,?_,?_,?_,hNP,hWork⟩
    · simpa [hPres groupCountTable (by decide) (by decide) (by decide) (by decide)] using h.counts
    · exact (hPres support (by decide) (by decide) (by decide) (by decide)).trans h.support'
    · simpa [hPres measurements (by decide) (by decide) (by decide) (by decide)] using h.measure'
    · rw [hNF.array assignment (by decide) (by decide)]; exact hVD.assignmentLength
    · simpa [hNF.array assignment (by decide) (by decide)] using hVD.assignmentBits
  · refine ⟨fun s hs => (product_outer hNF s hs).trans (hVF.scalar s hs),?_⟩
    intro a h1 h2 h3
    exact hPres a h1 h2 h3 (fun he => h2 (he.symm ▸ (by decide : polyScratch∈assignmentWritten)))

def measurementLoop (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  unroll g (fun a => measurementGroup Q g R t E a.val)

noncomputable def measurementLoopCost {d k Q g b R : ℕ} {C : Context d k Q g b} (F : MeasurementSpec C R) (J : ℕ) : ℕ :=
  (univ : Finset (Fin g)).sup (fun a => measurementGroupCost Q g R F.t.val (exceptionalModes (Fin g) Q R).card
    ((clauseBase (2*d))^k*(2*d)) ((clauseBase (2*d))^k) d b (groupSize C F.t a) J a.val)*g+1

theorem measurementLoop_run {d k Q g b R p J B : ℕ} [Fact p.Prime] {C : Context d k Q g b}
    (F : MeasurementSpec C R) (M : Registers Scalar Buffer) (h : MeasurementRunning F p J B 1 M) :
    ∃ N u,u≤measurementLoopCost F J ∧ Run B (measurementLoop Q g R F.t.val (exceptionalModes (Fin g) Q R).card) M N u ∧
      MeasurementRunning F p J B (measurementPrefix F p g) N ∧ MeasurementGroupFrame M N := by
  let E := (exceptionalModes (Fin g) Q R).card
  let cost := (univ : Finset (Fin g)).sup (fun a => measurementGroupCost Q g R F.t.val E
    ((clauseBase (2*d))^k*(2*d)) ((clauseBase (2*d))^k) d b (groupSize C F.t a) J a.val)
  let I (i : ℕ) (N : Registers Scalar Buffer) : Prop :=
    MeasurementRunning F p J B (measurementPrefix F p i) N ∧ MeasurementGroupFrame M N
  have hI : I 0 M := ⟨by simpa [measurementPrefix,prefixSlots_zero] using h,
    ⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩⟩
  have hStep (a : Fin g) (V : Registers Scalar Buffer) (_hV : BoundedLanguage.Bounded B V) (hVI : I a.val V) :
      ∃ N u,u≤cost ∧ Run B (measurementGroup Q g R F.t.val E a.val) V N u ∧
        BoundedLanguage.Bounded B N ∧ I (a.val+1) N := by
    obtain ⟨N,u,hu,hN,hND,hNF⟩ := measurementGroup_run F a _ V hVI.1
    have hu' : u≤cost := hu.trans (le_sup (f:=fun a => measurementGroupCost Q g R F.t.val E
      ((clauseBase (2*d))^k*(2*d)) ((clauseBase (2*d))^k) d b (groupSize C F.t a) J a.val) (mem_univ a))
    refine ⟨N,u,hu',hN,hND.base.bounded,?_⟩
    refine ⟨?_,⟨fun s hs => (hNF.scalar s hs).trans (hVI.2.scalar s hs),
      fun a h1 h2 h3 => (hNF.array a h1 h2 h3).trans (hVI.2.array a h1 h2 h3)⟩⟩
    unfold measurementPrefix
    rw [prefixProduct_succ a.isLt]
    exact hND
  obtain ⟨N,u,hu,hN,_,hNI⟩ := unroll_run g (fun a => measurementGroup Q g R F.t.val E a.val) B cost I hStep M h.base.bounded hI
  exact ⟨N,u,hu,hN,hNI⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
