module

public import TruthMines.Core.Complexity.SubexponentialSAT.FrontCapacity

/-! Composition of the dense front-end with the verified sparse
decision program on every well-formed width-restricted formula. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine

open Finset Sparsification CookLevin FiniteStackTM2.Structured BoundedLanguage
open BoundedLanguage.Expression LeafRegisters ReplayMachine
open scoped Classical

def ReplayLaw (p : Stmt Scalar Buffer) (a k q e E : ℕ) (C ε : ℝ) : Prop :=
  ∀ {d n B : ℕ} (G : ClauseFamily (Fin d×Bool)),(∀ c∈G,c.card≤k) → (∀ c∈G,c.Nonempty) →
    ∀ T : Tree (thresholdFor a) (prune (indexedFamily G)),canonicalTree (k:=k) T →
    CapacityBounds a k q e n B → d≤n →
    ∀ M : Registers (S p) A, RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p)
      (introBudget a k*(2*d)) (k*(2*d)/a) (List.replicate (introBudget a k*(2*d)) false) M →
      ReplayData p k B T [] M →
      ∃ N t,MixedMachine.Run B (replayAll p k a) M N t ∧ PayloadBound p B N ∧
        N.scalar (found p)=(if ∃ x : Fin d→Bool,Covers G (trueLiterals x) then 1 else 0) ∧
        (t:ℝ)≤C*((B:ℝ)+1)^E*Real.exp (ε*d)

theorem exists_replayLaw (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ (p : Stmt Scalar Buffer) (a q e E : ℕ) (C : ℝ),1<a ∧ 0<C ∧ ReplayLaw p a k q e E C ε := by
  obtain ⟨a,s,v,c,E,C,ha,hv,hc,hC,hRate⟩ := exists_replayAll_rate (U:=ExtraReg) (V:=Fin 9) k ε hε
  let K := ∑ j∈Icc 1 k,thresholdFor a (j-1)
  let p := leafDecide k K (v^4) s (v^3) c
  obtain ⟨q,e,hLeaf⟩ := leafCapacity_poly k K (v^4) s (v^3) c
  refine ⟨p,a,q,e,E,C,ha,hC,?_⟩
  intro d n B G hw hn T hT hCap hd M hReady hM
  have hB := hCap.sizes d hd
  exact hRate G hw hn T hT hCap.thresholds hB.width hB.capacity hB.base hB.depth
    ((Nat.div_le_self _ _).trans hB.rareNumerator) ((hLeaf d).trans (hCap.leaf' d hd)) M hReady hM

noncomputable def validProgram (p : Stmt Scalar Buffer) (a k : ℕ) : MixedMachine.Program (S p) A :=
  .seq (.register (denseCommand p)) (.seq (familyPrepare p a k) (.seq (familyCompute p k)
    (.ifNonzero (emptyMarker p) (.register .skip) (replayAll p k a))))

noncomputable def validCost (p : Stmt Scalar Buffer) (a k n B : ℕ) : ℕ :=
  denseTime n k+familyPrepareCost p a k B+familyComputeEnvelope B k+2

def OutputBound (p : Stmt Scalar Buffer) (B : ℕ) (M : Registers (S p) A) : Prop :=
  (M.array output).length≤B ∧ ∀ z∈M.array output,z≤B

theorem OutputBound.of_bounded {p : Stmt Scalar Buffer} {B : ℕ} {M : Registers (S p) A}
    (h : Bounded B M) : OutputBound p B M := ⟨h.length _,h.cell _⟩

theorem OutputBound.of_payload {p : Stmt Scalar Buffer} {B : ℕ} {M : Registers (S p) A}
    (h : PayloadBound p B M) : OutputBound p B M :=
  ⟨h.length output (by simp [mask,output,frontArray]),h.cell output (by simp [mask,output,frontArray])⟩

theorem validProgram_exec {p : Stmt Scalar Buffer} {a k q e E n B : ℕ} {C ε : ℝ}
    (ha : 1<a) (hC : 0<C) (hLaw : ReplayLaw p a k q e E C ε) (hCap : CapacityBounds a k q e n B)
    (xs : List Bool) (φ : CNF) (hN : xs.length=n) (hEnc : encodeCNFBits φ=xs) (hw : ∀ c∈φ,c.length≤k)
    (M : Registers (S p) A) (hM : Bounded (packMemory n k) M) (hP : ParserOutput parserArrays M φ)
    (hCount : M.scalar (parserRoles p 9)=(occurrenceRecords φ).length)
    (hClauses : M.scalar (parserRoles p 7)=φ.length) :
    ∃ N t,MixedMachine.Run B (validProgram p a k) M N t ∧ OutputBound p B N ∧
      N.scalar (found p)=(if φ.Satisfiable then 1 else 0) ∧
      (t:ℝ)≤(validCost p a k n B:ℝ)+C*((B:ℝ)+1)^E*Real.exp (ε*(usedVariables φ).card) := by
  obtain ⟨V,t,d,L,ht,hV,hVB,hd,hDn,hVd,hVclauses,hVcount,hVP,hVR⟩ :=
    denseCommand_exec p k n xs φ hN hEnc M hM hP hCount hClauses
  have hB := hCap.sizes d hDn
  obtain ⟨W,u,hu,hW,hWP⟩ := familyPrepare_exec p a d k (denseMemory n k) B φ L V hVB hCap.denseMemory' hVP hVR
    hVd hVclauses hVcount hB
  obtain ⟨Q,w,hw',hQ,hQR⟩ := familyCompute_exec p a d k B φ L hw W hWP hB
  have hφ : φ.length≤B := hWP.small.clauses' ▸ hWP.bounded.scalar (initRoles p 20)
  have hWCost := hw'.trans (familyCompute_le (show 2*d≤B by have := hB.base; omega) hφ)
  have hPrep : t+u+w+2≤validCost p a k n B := by unfold validCost; omega
  by_cases hEmpty : (∅ : Finset (Fin d×Bool))∈L.family
  · have hNot : ¬φ.Satisfiable := by
      intro h
      obtain ⟨x,hx⟩ := L.satisfiable_iff.mp h
      obtain ⟨v,hv,_⟩ := hx ∅ hEmpty
      exact notMem_empty _ hv
    have hTrue : 0<Q.scalar (emptyMarker p) := by simp [hQR.empty',hEmpty]
    refine ⟨Q,t+(u+(w+2)),.seq (.register hV) (.seq hW (.seq hQ (.ifTrue hTrue (.register (.skip _))))),
      OutputBound.of_bounded hQR.bounded,by simp [hQR.answer,hNot],?_⟩
    have hPrep' : (t:ℝ)+(u:ℝ)+(w:ℝ)+2≤validCost p a k n B := by exact_mod_cast hPrep
    push_cast
    linarith [show 0≤C*((B:ℝ)+1)^E*Real.exp (ε*(usedVariables φ).card) by positivity]
  · have hNone : Q.scalar (emptyMarker p)=0 := by simp [hQR.empty',hEmpty]
    have hn : ∀ c∈L.family,c.Nonempty := by
      intro c hc
      by_contra! h
      have he : c=∅ := h
      exact hEmpty (he ▸ hc)
    have hWidth := L.family_width (k:=k) hw
    have hIndex : ∀ c∈prune (indexedFamily L.family),c.card≤k :=
      fun c hc => indexedFamily_width hWidth c (prune_subset _ hc)
    obtain ⟨T,hT⟩ := exists_canonical_tree k (thresholdFor a) (thresholdFor_pos (by omega)) (prune (indexedFamily L.family))
      (prune_antichain _) hIndex
    obtain ⟨N,v,hV',hNB,hFound,hTcost⟩ := hLaw L.family hWidth hn T hT hCap hDn Q hQR.ready (hQR.replayData T)
    refine ⟨N,t+(u+(w+(1+v))),.seq (.register hV) (.seq hW (.seq hQ (.ifFalse hNone hV'))),
      OutputBound.of_payload hNB,?_,?_⟩
    · by_cases h : φ.Satisfiable
      · simp [hFound,h,L.satisfiable_iff.mp h]
      · have h' : ¬∃ x : Fin d→Bool,Covers L.family (trueLiterals x) := fun hh => h (L.satisfiable_iff.mpr hh)
        simp [hFound,h,h']
    · have hPrep' : (t:ℝ)+(u:ℝ)+(w:ℝ)+2≤validCost p a k n B := by exact_mod_cast hPrep
      rw [hd] at hTcost
      push_cast
      linarith

end TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine
