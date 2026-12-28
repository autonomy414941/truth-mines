module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafPrefix

/-! One actual binary assignment payload: load the bits, test both
constraints, and add the complete group polynomial on acceptance. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial BigOperators Classical

structure GroupSpec {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) where
  t : Fin Q
  a : Fin g
  H : Finset (Fin d)
  U : Finset (Fin d)
  sub : U⊆H
  y : Fin g→GroupMeasurements (Fin g) Q b R

noncomputable def GroupSpec.context {d k Q g b R : ℕ} {C : Context d k Q g b} (F : GroupSpec C R)
    (xs ys : List ℕ) : GroupContext C R :=
  ⟨F.t,F.a,wordAssignment (groupWordEquiv C F.t F.a) xs,wordSuffix ys,F.H,F.U,F.sub,F.y⟩

noncomputable def assignmentFactor {d k Q g b R : ℕ} {C : Context d k Q g b} (F : GroupSpec C R)
    (p : ℕ) (xs : List ℕ) : Polynomial (ZMod p) :=
  let x := wordAssignment (groupWordEquiv C F.t F.a) xs
  if groupAdmissible C.L F.t F.H F.a x ∧ groupMeasurements C.L R F.t F.a x=F.y F.a then
    ringGroupProduct (S:=ZMod p) (familyIncidences C.G) C.L R F.t F.U F.a x F.y
  else 0

def assignmentScratch : List Buffer := groupScratch++[groupProduct]
def assignmentWritten : List Buffer := assignment::groupSum::assignmentScratch

structure GroupRunning {d k Q g b R : ℕ} {C : Context d k Q g b} (F : GroupSpec C R)
    (p J B : ℕ) [Fact p.Prime] (P : Polynomial (ZMod p)) (M : Registers Scalar Buffer) : Prop where
  base : BaseData C R p J B M
  group' : M.scalar group=F.a.val
  support' : M.array support=supportPairWord F.H F.U
  measure' : ArraySpec (MeasurementTable.value R F.y) (M.array measurements)
  assignmentLength : (M.array assignment).length=d
  assignmentBits : ∀ z∈M.array assignment,z≤1
  sum : Coeffs J P (M.array groupSum)
  scratch : ∀ a∈assignmentScratch,ReadyBuffer p J M a

def assignmentStep (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq prefixCompute (.seq (flagsCompute ((g*g)^Q) E t) (.ifNonzero accepted
    (.seq (groupCompute Q g R t E) (sumUpdate groupSum groupProduct polyScratch)) .skip))

def assignmentStepCost (Q g R t E K FC d b m J : ℕ) : ℕ :=
  prefixCost m+flagCost ((g*g)^Q) E t d K b+groupCost Q g R t E K FC J+sumCost groupSum groupProduct J+2

def outerScalar (s : Scalar) : Prop := 61≤s.val ∧ s.val<80 ∨ 82<s.val
instance (s : Scalar) : Decidable (outerScalar s) := by unfold outerScalar; infer_instance

structure AssignmentFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,outerScalar s→N.scalar s=M.scalar s
  array : ∀ a,a∉assignmentWritten→N.array a=M.array a

theorem outer_ne {s r : Scalar} (hs : outerScalar s) (hr : ¬outerScalar r) : s≠r :=
  fun he => hr (he ▸ hs)

theorem outer_not_mem {s : Scalar} {L : List Scalar} (hs : outerScalar s)
    (hL : L.all (fun r => !decide (outerScalar r))=true) : s∉L := by
  intro h
  have he := List.all_eq_true.mp hL s h
  simp [hs] at he

theorem prefix_outer {M N : Registers Scalar Buffer} (h : PrefixFrame M N) (s : Scalar) (hs : outerScalar s) :
    N.scalar s=M.scalar s := h.scalar s (outer_ne hs (by decide)) (outer_ne hs (by decide)) (outer_ne hs (by decide))

theorem flag_outer {M N : Registers Scalar Buffer} (h : FlagFrame M N) (s : Scalar) (hs : outerScalar s) :
    N.scalar s=M.scalar s := h.scalar s (outer_not_mem hs (by decide))

theorem group_outer {M N : Registers Scalar Buffer} (h : GroupLoopFrame M N) (s : Scalar) (hs : outerScalar s) :
    N.scalar s=M.scalar s := by
  refine h.scalar s (outer_ne hs (by decide)) (outer_ne hs (by decide)) (outer_ne hs (by decide))
    (outer_ne hs (by decide)) (outer_ne hs (by decide)) (outer_ne hs (by decide)) (outer_ne hs (by decide))
    (outer_ne hs (by decide)) (outer_ne hs (by decide)) (outer_not_mem hs (by decide)) ?_
    (outer_ne hs (by decide)) (outer_ne hs (by decide)) (outer_ne hs (by decide))
  intro j
  fin_cases j <;> exact (outer_ne hs (by decide)).symm

theorem sum_outer {M N : Registers Scalar Buffer} {acc tmp : Buffer} (h : SumUpdateFrame acc tmp M N) (s : Scalar)
    (hs : outerScalar s) : N.scalar s=M.scalar s := h.scalar s (outer_ne hs (by decide)) (outer_ne hs (by decide))

theorem assignment_frame_ready {M N : Registers Scalar Buffer} {B m : ℕ} {xs : List ℕ}
    (h : RadixMachine.Ready groupEnumRoles groupDigits groupEnumLen B 2 m m xs M)
    (hNb : BoundedLanguage.Bounded B N) (hf : AssignmentFrame M N) :
    RadixMachine.Ready groupEnumRoles groupDigits groupEnumLen B 2 m m xs N := by
  have hs : ∀ i : Fin 9,outerScalar (groupEnumRoles i) := by decide
  refine ⟨⟨hNb,(hf.array groupDigits (by decide)).trans h.data.digits,?_,?_,?_,?_,h.data.valid,h.data.capacity⟩,
    h.length,(hf.scalar groupEnumLen (by decide)).trans h.length_reg,h.weight⟩
  · exact (hf.scalar _ (hs 2)).trans h.data.free
  · exact (hf.scalar _ (hs 4)).trans h.data.done
  · exact (hf.scalar _ (hs 5)).trans h.data.radix
  · exact (hf.scalar _ (hs 6)).trans h.data.one

theorem assignmentStep_run {d k Q g b R p J B : ℕ} [Fact p.Prime] {C : Context d k Q g b}
    (F : GroupSpec C R) (P : Polynomial (ZMod p)) (M : Registers Scalar Buffer) (xs : List ℕ)
    (h : GroupRunning F p J B P M)
    (hReady : RadixMachine.Ready groupEnumRoles groupDigits groupEnumLen B 2 (groupSize C F.t F.a) (groupSize C F.t F.a) xs M) :
    let K := (clauseBase (2*d))^k*(2*d)
    let FC := (clauseBase (2*d))^k
    let E := (exceptionalModes (Fin g) Q R).card
    ∃ N u,u≤assignmentStepCost Q g R F.t.val E K FC d b (groupSize C F.t F.a) J ∧
      Run B (assignmentStep Q g R F.t.val E) M N u ∧
      GroupRunning F p J B (P+assignmentFactor F p xs) N ∧ AssignmentFrame M N := by
  dsimp only
  let K := (clauseBase (2*d))^k*(2*d)
  let FC := (clauseBase (2*d))^k
  let E := (exceptionalModes (Fin g) Q R).card
  let m := groupSize C F.t F.a
  obtain ⟨V,u,hu,hV,hVb,hVF,hVL,hVB,hVPrefix⟩ := prefixCompute_run d m B M xs h.base.bounded hReady.length_reg
    h.base.one' hReady.data.digits hReady.length (groupSize_le C F.t F.a) h.assignmentLength hReady.data.valid h.assignmentBits
  let G := F.context xs (V.array assignment)
  have hVBase := h.base.reframe hVb (BaseFrame.ofPrefix hVF)
  have hVGrp : V.scalar group=G.a.val := (hVF.scalar group (by decide) (by decide) (by decide)).trans h.group'
  have hVDig : ArraySpec (paddedGroupBit C.hd C.hg C.vs G.t G.a G.x G.suffix) (V.array assignment) :=
    paddedGroupBit_of_prefix C F.t F.a xs _ hReady.length hVL hVB hVPrefix
  have hVSupp : V.array support=supportPairWord G.H G.U := (hVF.array _ (by decide)).trans h.support'
  have hVMeas : ArraySpec (MeasurementTable.value R G.y) (V.array measurements) := by
    rw [hVF.array _ (by decide)]; exact h.measure'
  obtain ⟨W,v,hv,hW,hWb,hWF,hWFlag⟩ := flagsCompute_run C G V hVBase hVGrp hVDig hVSupp hVMeas
  have hWB := hVBase.reframe hWb (BaseFrame.ofFlags hWF)
  have hWGrp : W.scalar group=G.a.val := (hWF.scalar group (by decide)).trans hVGrp
  have hWSupp : W.array support=supportPairWord G.H G.U := by rw [hWF.array]; exact hVSupp
  have hWMeas : ArraySpec (MeasurementTable.value R G.y) (W.array measurements) := by rw [hWF.array]; exact hVMeas
  have hWDig : ArraySpec (paddedGroupBit C.hd C.hg C.vs G.t G.a G.x G.suffix) (W.array assignment) := by rw [hWF.array]; exact hVDig
  have hWA (a : Buffer) (ha : a≠assignment) : W.array a=M.array a := by rw [hWF.array,hVF.array a ha]
  have hWAcc : Coeffs J P (W.array groupSum) := by rw [hWA _ (by decide)]; exact h.sum
  have hWS (a : Buffer) (ha : a∈assignmentScratch) : ReadyBuffer p J W a := by
    have hn : a≠assignment := by
      simp only [assignmentScratch,groupScratch,scratchBuffers,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with ((rfl|rfl|rfl)|(rfl|rfl))|rfl <;> decide
    exact (h.scratch a ha).reframe (hWA a hn)
  by_cases hHit : groupAdmissible C.L G.t G.H G.a G.x ∧ groupMeasurements C.L R G.t G.a G.x=G.y G.a
  · let A := ringGroupProduct (S:=ZMod p) (familyIncidences C.G) C.L R G.t G.U G.a G.x G.y
    have hF : assignmentFactor F p xs=A := by
      have hHit' : groupAdmissible C.L F.t F.H F.a (wordAssignment (groupWordEquiv C F.t F.a) xs) ∧
          groupMeasurements C.L R F.t F.a (wordAssignment (groupWordEquiv C F.t F.a) xs)=F.y F.a := hHit
      exact ite_eq_left hHit'
    let hWI := hWB.input G hWGrp hWDig hWSupp hWMeas
    obtain ⟨Y,t,ht,hY,hYD,hYF⟩ := groupCompute_run C G W hWI hWB.family'
      (fun a ha => hWS a (List.mem_append_left _ ha)) (hWS groupProduct (by decide)).length
    have hYB := hWB.reframe hYD.input.bounded (BaseFrame.ofGroup hYF hWI hYD.input)
    have hYSum : Coeffs J P (Y.array groupSum) := by
      rw [hYF.array _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hWAcc
    obtain ⟨N,z,hz,hN,hNb,hNF,hNS,hNT⟩ := sumUpdate_run groupSum groupProduct polyScratch P A Y
      hYB.bounded hYB.length hYB.one' hYB.prime hYB.boundP hYSum hYD.acc (hYD.scratch polyScratch (by decide)).length
      (by decide) (by decide)
    have hNB := hYB.reframe hNb (BaseFrame.ofSum hNF (by decide) (by decide))
    have hNA (a : Buffer) (h1 : a≠groupSum) (h2 : a≠polyScratch) (h3 : a≠shifted) (h4 : a≠literal)
        (h5 : a≠clauseProduct) (h6 : a≠clauseValue) (h7 : a≠groupProduct) :
        N.array a=V.array a := by rw [hNF.array a h1 h2,hYF.array a h3 h4 h5 h2 h6 h7,hWF.array]
    have hNGroup : N.scalar group=F.a.val := (hNF.scalar group (by decide) (by decide)).trans hYD.input.group'
    have hNAss : N.array assignment=V.array assignment := hNA assignment (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    refine ⟨N,u+(v+(1+(t+z))),?_,Run.seq hV (Run.seq hW (Run.ifTrue (by simp [hWFlag,hHit]) (Run.seq hY hN))),?_,?_⟩
    · unfold assignmentStepCost
      dsimp only [m] at hu
      dsimp only [G,GroupSpec.context] at hv
      try dsimp only [G,GroupSpec.context] at ht
      omega
    · rw [hF]
      refine ⟨hNB,hNGroup,?_,?_,by rwa [hNAss],by simpa [hNAss] using hVB,hNS,?_⟩
      · rw [hNA _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hVSupp
      · rw [hNA _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hVMeas
      · intro a ha
        simp only [assignmentScratch,groupScratch,scratchBuffers,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with ((rfl|rfl|rfl)|(rfl|rfl))|rfl
        · exact (hYD.scratch shifted (by decide)).reframe (hNF.array _ (by decide) (by decide))
        · exact (hYD.scratch literal (by decide)).reframe (hNF.array _ (by decide) (by decide))
        · exact ReadyBuffer.ofCoeffs hNT
        · exact (hYD.scratch clauseProduct (by decide)).reframe (hNF.array _ (by decide) (by decide))
        · exact (hYD.scratch clauseValue (by decide)).reframe (hNF.array _ (by decide) (by decide))
        · exact (ReadyBuffer.ofCoeffs hYD.acc).reframe (hNF.array _ (by decide) (by decide))
    · refine ⟨fun s hs => (sum_outer hNF s hs).trans ((group_outer hYF s hs).trans ((flag_outer hWF s hs).trans (prefix_outer hVF s hs))),?_⟩
      intro a ha
      have neq (b : Buffer) (hb : b∈assignmentWritten) : a≠b := fun he => ha (he.symm ▸ hb)
      rw [hNA a (neq _ (by decide)) (neq _ (by decide)) (neq _ (by decide)) (neq _ (by decide)) (neq _ (by decide))
        (neq _ (by decide)) (neq _ (by decide))]
      exact hVF.array a (neq _ (by decide))
  · have hF : assignmentFactor F p xs=0 := by
      have hHit' : ¬(groupAdmissible C.L F.t F.H F.a (wordAssignment (groupWordEquiv C F.t F.a) xs) ∧
          groupMeasurements C.L R F.t F.a (wordAssignment (groupWordEquiv C F.t F.a) xs)=F.y F.a) := hHit
      exact ite_eq_right hHit'
    refine ⟨W,u+(v+2),?_,Run.seq hV (Run.seq hW (Run.ifFalse (by simp [hWFlag,hHit]) (Run.skip W))),?_,?_⟩
    · unfold assignmentStepCost
      dsimp only [m] at hu
      dsimp only [G,GroupSpec.context] at hv
      omega
    · rw [hF,add_zero]
      exact ⟨hWB,hWGrp,hWSupp,hWMeas,by rwa [hWF.array],by simpa [hWF.array] using hVB,hWAcc,hWS⟩
    · refine ⟨fun s hs => (flag_outer hWF s hs).trans (prefix_outer hVF s hs),?_⟩
      intro a ha
      exact hWA a (fun he => ha (by simp [assignmentWritten,he]))

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
