module

public import TruthMines.Core.Complexity.SubexponentialSAT.ReplayBank

/-! A single sparse mask now executes the actual tree replay and, only
on reaching a leaf, the actual compiled separated evaluator. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ReplayMachine

open Finset Sparsification FiniteStackTM2.Structured
open BoundedLanguage.Expression LeafRegisters
open scoped Classical

variable {U V : Type} [DecidableEq U] [DecidableEq V]

def replayCommand (p : Stmt Scalar Buffer) (k a : ℕ) : RegCmd (ScalarBank p U) (ArrayBank V) :=
  RegisterReplay.fromRoot (replayRoles p) root current scratch mask (maskLength p)
    (Ne.symm (replay_ne_len p _)) k (thresholdFor a)

omit [DecidableEq U] [DecidableEq V] in
theorem ready_reframe {p : Stmt Scalar Buffer} {D R : ℕ} {xs : List Bool}
    {M N : Registers (ScalarBank p U) (ArrayBank V)}
    (h : RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p) D R xs M)
    (hs : ∀ i,N.scalar (enumRoles p i)=M.scalar (enumRoles p i))
    (hl : N.scalar (maskLength p)=M.scalar (maskLength p)) (ha : N.array mask=M.array mask) :
    RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p) D R xs N :=
  ⟨h.length_word,h.bounded_weight,ha.trans h.array_bits,hl.trans h.length_reg,
    (hs 0).symm ▸ h.index_bound,(hs 1).trans h.remaining_zero,(hs 2).trans h.free_capacity,
    (hs 3).symm ▸ h.cell_bound,(hs 4).trans h.running⟩

theorem replay_exec {p : Stmt Scalar Buffer} {a d k B R D : ℕ} {F : ClauseFamily (Fin (2*d))}
    {T : Tree (thresholdFor a) F} (ha : 1<a) (hT : canonicalTree (k:=k) T)
    (hw : ∀ c∈F,c.card≤k) (hTBound : ∀ j≤k,thresholdFor a j≤B)
    (hk : k≤B) (hCap : (clauseBase (2*d))^k≤B) (hm : 2*d+2≤B) (hD : D≤B)
    {xs : List Bool} {hist : List (List Bool)} {M : Registers (ScalarBank p U) (ArrayBank V)}
    (hB : BoundedLanguage.Bounded B M)
    (hReady : RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p) D R xs M)
    (hM : ReplayData p k B T hist M) :
    ∃ N t,t≤RegisterReplay.fromRootCost B (2*d) k D ∧ RegExec (replayCommand p k a) M N t ∧
      BoundedLanguage.Bounded B N ∧ RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p) D R xs N ∧
      ReplayData p k B T hist N ∧ RegisterReplay.Output (replayRoles p) N current scratch B (2*d) k
        (treeReplay T (RegisterReplay.wordOfBits xs)) := by
  obtain ⟨N,t,ht,hN,hOut⟩ := RegisterReplay.fromRoot_exec (replayRoles p) root current scratch mask (maskLength p)
    (replay_ne_len p) (by simp [root,current]) (by simp [current,scratch]) (by simp [current,mask])
    (by simp [scratch,mask]) k B (2*d) (thresholdFor a) (thresholdFor_pos (by omega)) hTBound hk F T hT hw M xs
    hCap hm hM.reduction hM.control hM.original hM.currentBuffer hM.scratchBuffer
    (hReady.length_reg.trans hReady.length_word.symm) (hReady.length_word.symm ▸ hD) hReady.array_bits
  have hSC (x : ScalarBank p U) (hx : ∀ i,replayRoles p i≠x) : N.scalar x=M.scalar x :=
    hN.scalar_preserved _ (RegisterReplay.fromRoot_writesScalar (replayRoles p) root current scratch mask (maskLength p) x (Ne.symm (replay_ne_len p _)) k (thresholdFor a) hx)
  have hAR (x : ArrayBank V) (hc : current≠x) (hs : scratch≠x) : N.array x=M.array x :=
    hN.array_preserved _ (RegisterReplay.fromRoot_writesArray (replayRoles p) root current scratch mask x (maskLength p) (Ne.symm (replay_ne_len p _)) k (thresholdFor a) hc hs)
  have hCur : RegisterReduction.Buffer (2*d) k (N.array current) := by
    have h := hOut.result
    cases he : treeReplay T (RegisterReplay.wordOfBits xs) with
    | none =>
      rw [he] at h
      exact RegisterReduction.buffer_of_family h.2.choose_spec
    | some F =>
      rw [he] at h
      exact RegisterReduction.buffer_of_family h.2
  have hNB : BoundedLanguage.Bounded B N := by
    refine ⟨?_,?_,?_⟩
    · intro x
      by_cases he : ∃ i,replayRoles p i=x
      · obtain ⟨i,rfl⟩ := he
        cases i with
        | reduce j => exact hOut.reduction.bound j
        | control j => exact hOut.controlBound j
      · rw [hSC x (fun i hi => he ⟨i,hi⟩)]
        exact hB.scalar x
    · intro x
      by_cases hc : current=x
      · subst x; rw [hCur.length]; exact hCap
      by_cases hs : scratch=x
      · subst x; rw [hOut.buffer.length]; exact hCap
      rw [hAR x hc hs]; exact hB.length x
    · intro x n hn
      by_cases hc : current=x
      · subst x; exact (hCur.bound n hn).trans (by omega)
      by_cases hs : scratch=x
      · subst x; exact (hOut.buffer.bound n hn).trans (by omega)
      rw [hAR x hc hs] at hn; exact hB.cell x n hn
  refine ⟨N,t,?_,hN,hNB,ready_reframe hReady (fun i => hSC _ (fun j => replay_ne_enum p j i))
    (hSC _ (replay_ne_len p)) (hAR _ (by simp [current,mask]) (by simp [scratch,mask])),?_,hOut⟩
  · rwa [← hReady.length_word]
  · refine ⟨PayloadBound.of_bounded hNB,hM.dimensions.reframe (fun x => hSC _ (leafScalar_ne_replay p x)),
      hOut.reduction,hOut.controlBound,?_,hCur,hOut.buffer,(hSC _ (replay_ne_found p)).trans hM.result⟩
    rw [hAR _ (by simp [current,root]) (by simp [scratch,root])]
    exact hM.original

def updateFound (p : Stmt Scalar Buffer) : MixedMachine.Program (ScalarBank p U) (ArrayBank V) :=
  .ifNonzero (leafScalar p leafFound) (.register (setConstant (found p) 1)) (.register .skip)

theorem updateFound_exec {p : Stmt Scalar Buffer} {B : ℕ} (M : Registers (ScalarBank p U) (ArrayBank V))
    (hB : BoundedLanguage.Bounded B M) (hb : 1≤B) :
    ∃ N t,t≤2*B+4 ∧ MixedMachine.Run B (updateFound p) M N t ∧ BoundedLanguage.Bounded B N ∧
      (∀ x,x≠found p→N.scalar x=M.scalar x) ∧ N.array=M.array ∧
      N.scalar (found p)=(if 0<M.scalar (leafScalar p leafFound) then 1 else M.scalar (found p)) := by
  by_cases he : 0<M.scalar (leafScalar p leafFound)
  · refine ⟨M.setScalar (found p) 1,_,?_,MixedMachine.Run.ifTrue he (MixedMachine.Run.register (setConstant_exec M (found p) 1)),
      hB.setScalar _ _ hb,fun x hx => Registers.scalar_set_ne _ hx _,rfl,by simp [he]⟩
    have := hB.scalar (found p)
    omega
  · have hz : M.scalar (leafScalar p leafFound)=0 := by omega
    exact ⟨M,2,by omega,MixedMachine.Run.ifFalse hz (MixedMachine.Run.register (RegExec.skip M)),
      hB,fun _ _ => rfl,rfl,by simp [he]⟩

def body (p : Stmt Scalar Buffer) (k a : ℕ) : MixedMachine.Program (ScalarBank p U) (ArrayBank V) :=
  .seq (.register (replayCommand p k a))
    (.ifNonzero (replayRoles p (.control 3)) (.seq (embeddedProgram p) (updateFound p)) (.register .skip))

def LeafLaw (p : Stmt Scalar Buffer) (d k C B W : ℕ) : Prop :=
  ∀ (G : ClauseFamily (Fin d×Bool)),(∀ c∈G,c.card≤k) →
    (∀ l : Fin d×Bool,(G.filter fun c => l∈c).card≤C) →
    ∀ M,LeafSource (k:=k) G B M →
      ∃ N t,t≤W ∧ Run B p M N t ∧ LeafSource (k:=k) G B N ∧
        N.scalar leafFound=(if ∃ x : Fin d→Bool,Covers G (trueLiterals x) then 1 else 0)

theorem body_exec {p : Stmt Scalar Buffer} {a d k B R D W : ℕ}
    {G : ClauseFamily (Fin d×Bool)} {T : Tree (thresholdFor a) (prune (indexedFamily G))}
    (ha : 1<a) (hT : canonicalTree (k:=k) T) (hw : ∀ c∈G,c.card≤k) (hn : ∀ c∈G,c.Nonempty)
    (hTBound : ∀ j≤k,thresholdFor a j≤B) (hk : k≤B) (hCap : (clauseBase (2*d))^k≤B)
    (hm : 2*d+2≤B) (hD : D≤B) (hR : R≤B)
    (hLaw : LeafLaw p d k (∑ j∈Icc 1 k,thresholdFor a (j-1)) B W)
    {xs : List Bool} {hist : List (List Bool)} {M : Registers (ScalarBank p U) (ArrayBank V)}
    (hReady : RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p) D R xs M)
    (hM : ReplayData p k B T hist M) :
    ∃ N t,t≤RegisterReplay.fromRootCost B (2*d) k D+BoundedLanguage.stepCost B*W+2*B+5 ∧
      MixedMachine.Run B (body p k a) M N t ∧
      RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p) D R xs N ∧ ReplayData p k B T (xs::hist) N := by
  have hB := hM.bound.bounded hReady hD hR (by omega)
  have hw' : ∀ c∈prune (indexedFamily G),c.card≤k :=
    fun c hc => indexedFamily_width hw c (prune_subset _ hc)
  obtain ⟨V₀,t,ht,hV,hVB,hVR,hVD,hOut⟩ := replay_exec ha hT hw' hTBound hk hCap hm hD hB hReady hM
  cases he : treeReplay T (RegisterReplay.wordOfBits xs) with
  | none =>
    have hz := hOut.result
    rw [he] at hz
    have hNot : ¬wordSat T xs := by simp [wordSat,he]
    refine ⟨V₀,t+2,by omega,MixedMachine.Run.seq (MixedMachine.Run.register hV)
      (MixedMachine.Run.ifFalse hz.1 (MixedMachine.Run.register (RegExec.skip _))),hVR,?_⟩
    exact ⟨hVD.bound,hVD.dimensions,hVD.reduction,hVD.control,hVD.original,hVD.currentBuffer,
      hVD.scratchBuffer,by simpa [seenSat_cons,hNot] using hVD.result⟩
  | some F =>
    have hOut' := hOut.result
    rw [he] at hOut'
    have hTrue : 0<V₀.scalar (replayRoles p (.control 3)) := by rw [hOut'.1]; decide
    obtain ⟨hW,hO⟩ := replayWords_leaf ha G hw hn T xs F he
    obtain ⟨L,u,hu,hL,hLeaf,hFound⟩ := hLaw (unindexedFamily F) hW hO _
      (hVD.dimensions.source hVB hOut'.2)
    obtain ⟨Q,hQ,hQB,hQv,hQS,hQA⟩ := run_embedded p V₀ hVB hL
    have hLeaf' : LeafSource (k:=k) (unindexedFamily F) B (embeddedView p Q) := hQv.symm ▸ hLeaf
    have hFound' : Q.scalar (leafScalar p leafFound)=(if ∃ x : Fin d→Bool,Covers (unindexedFamily F) (trueLiterals x) then 1 else 0) := by
      change (embeddedView p Q).scalar leafFound=_
      rwa [hQv]
    obtain ⟨N,w,hw',hN,hNB,hNS,hNA,hNF⟩ := updateFound_exec Q hQB (by omega)
    have hs (r : Outer U) (hr : (Sum.inr r : ScalarBank p U)≠found p) :
        N.scalar (.inr r)=V₀.scalar (.inr r) := (hNS _ hr).trans (hQS r)
    have har (r : OuterArray V) : N.array (.inr r)=V₀.array (.inr r) :=
      (congrFun hNA _).trans (hQA r)
    have hRed (i : RegisterReduction.Reg) :
        N.scalar (RegisterReplay.reduceRoles (replayRoles p) i)=V₀.scalar (RegisterReplay.reduceRoles (replayRoles p) i) :=
      hs (.inl (.reduce i)) (replay_ne_found p _)
    have hNFam : FamilyBits k F (N.array current) := by
      rw [congrFun hNA current]
      simpa only [indexed_unindexed,embeddedView_array,current] using hLeaf'.family'
    have hDim : Dimensions p d k N :=
      (Dimensions.of_source hLeaf').reframe (fun x => hNS _ (by simp [leafScalar,found,outerControl]))
    have hWord : wordSat T xs ↔ ∃ x : Fin d→Bool,Covers (unindexedFamily F) (trueLiterals x) := by
      simp [wordSat,he]
    have hQFound : Q.scalar (found p)=V₀.scalar (found p) := hQS (.inr (.inr (.inl 1)))
    have hFoundFinal : N.scalar (found p)=(if seenSat T (xs::hist) then 1 else 0) := by
      rw [hNF,hFound',hQFound,hVD.result,seenSat_cons,hWord]
      by_cases hS : ∃ x : Fin d→Bool,Covers (unindexedFamily F) (trueLiterals x)
      · simp [hS]
      · simp [hS]
    refine ⟨N,t+(1+(BoundedLanguage.stepCost B*u+w)),?_,
      MixedMachine.Run.seq (MixedMachine.Run.register hV) (MixedMachine.Run.ifTrue hTrue (MixedMachine.Run.seq hQ hN)),
      ready_reframe hVR (fun i => hs (.inr (.inl i)) (enum_ne_found p i))
        (hs (.inr (.inr (.inl 0))) (by simp [found,outerControl])) (har (.inl 2)),?_⟩
    · have hh := Nat.mul_le_mul_left (BoundedLanguage.stepCost B) hu
      omega
    · refine ⟨PayloadBound.of_bounded hNB,hDim,
        ⟨fun i => (hRed i).symm ▸ hVD.reduction.bound i,fun i v hv => (hRed i).trans (hVD.reduction.fixed i v hv)⟩,
        fun i => (hs (.inl (.control i)) (replay_ne_found p _)).symm ▸ hVD.control i,
        ?_,RegisterReduction.buffer_of_family hNFam,?_,hFoundFinal⟩
      · change FamilyBits k (prune (indexedFamily G)) (N.array (Sum.inr (.inl 0)))
        rw [har]; exact hVD.original
      · change RegisterReduction.Buffer (2*d) k (N.array (Sum.inr (.inl 1)))
        rw [har]; exact hVD.scratchBuffer

end TruthMines.Core.Complexity.SubexponentialSAT.ReplayMachine
