module

public import TruthMines.Core.Complexity.SubexponentialSAT.FrontDense
public import TruthMines.Core.Complexity.SubexponentialSAT.FrontAllocate
public import TruthMines.Core.Complexity.SubexponentialSAT.InitSmall

/-! Preparing the actual family bitset scanner from dense occurrence
records, with complete disjoint-register and disjoint-array frames. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine

open Finset Sparsification CookLevin FiniteStackTM2.Structured BoundedLanguage
open BoundedLanguage.Expression LeafRegisters ReplayMachine

abbrev nativeArrays := RegisterFamilyInit.sourceArrays familyArrays

@[simp] theorem nativeArrays_zero : nativeArrays 0=denseArray := rfl
@[simp] theorem nativeArrays_one : nativeArrays 1=parserArrays 3 := rfl
@[simp] theorem nativeArrays_two : nativeArrays 2=parserArrays 4 := rfl

theorem nativeArrays_not_allocated (i : Fin 3) :
    scratch≠nativeArrays i ∧ root≠nativeArrays i ∧ current≠nativeArrays i ∧ mask≠nativeArrays i := by
  fin_cases i <;> simp [nativeArrays,RegisterFamilyInit.sourceArrays,familyArrays,denseArray,parserArrays,frontArray,
    scratch,root,current,mask]

theorem nativeLayout {p : Stmt Scalar Buffer} {B₀ B d : ℕ} {φ : CNF} (L : Labeling φ d)
    {M : Registers (S p) A} (hP : ParserOutput parserArrays M φ) (hR : NativeRecords nativeArrays M φ d L)
    (hM : Bounded B₀ M) (hB : (B₀+1)*B₀≤B) (hm : 2*d+2≤B) :
    RegisterOccurrenceSearch.Layout nativeArrays M B := by
  have hle : B₀≤B := (Nat.le_mul_of_pos_left _ (by omega)).trans hB
  refine ⟨?_,(hM.length _).trans hle,fun j => (hM.encoded_length _).trans hB,
    fun j x hx => (hM.cell _ x hx).trans hle,?_⟩
  · intro j
    fin_cases j
    · rfl
    · change (M.array (parserArrays 3)).length=(M.array (nativeArrays 0)).length
      rw [hP.signs,List.length_map,hR.count]
    · change (M.array (parserArrays 4)).length=(M.array (nativeArrays 0)).length
      rw [hP.clauses,List.length_map,hR.count]
  · intro i hi
    let j : Occurrence φ := ⟨i,by rwa [hR.count] at hi⟩
    change RegisterOccurrenceSearch.signedDigit nativeArrays M j.val≤B
    rw [RegisterOccurrenceSearch.signedDigit,hR.label j,hR.polarity j]
    have hj := (L.label j).isLt
    cases (occurrence φ j).2.pos <;> simp <;> omega

noncomputable def familyPrepare (p : Stmt Scalar Buffer) (a k : ℕ) : MixedMachine.Program (S p) A :=
  .seq (.arithmetic (sizesCommand p a k)) (.seq (.register (allocateBuffers p))
    (.seq (.arithmetic (reductionInit p)) (.arithmetic (smallInit p))))

noncomputable def familyPrepareCost (p : Stmt Scalar Buffer) (a k B : ℕ) : ℕ :=
  BoundedLanguage.stepCost B*((sizesAtoms p a k).length+1+(reductionAtoms p).length+1+(smallAtoms p).length+1)+
    240*(B+3)^2+1

structure PreparedFamily (p : Stmt Scalar Buffer) (a d k B : ℕ)
    {φ : CNF} (L : Labeling φ d) (M : Registers (S p) A) : Prop where
  bounded : Bounded B M
  sizes : PreparedSizes p a d k M
  reduction : RegisterReduction.Data (reduceRole p) M B (2*d) k
  small : SmallRegisters p d (k*(2*d)/a) φ.length (occurrenceRecords φ).length M
  records : RegisterFamilyInit.Data (initRoles p) familyArrays M B φ d L
  scratch' : M.array scratch=List.replicate ((clauseBase (2*d))^k) 0
  root' : M.array root=List.replicate ((clauseBase (2*d))^k) 0
  current' : M.array current=List.replicate ((clauseBase (2*d))^k) 0
  mask' : M.array mask=List.replicate (introBudget a k*(2*d)) 0

theorem familyPrepare_exec (p : Stmt Scalar Buffer) (a d k B₀ B : ℕ) (φ : CNF) (L : Labeling φ d)
    (M : Registers (S p) A) (hM : Bounded B₀ M) (hBig : (B₀+1)*B₀≤B)
    (hP : ParserOutput parserArrays M φ) (hR : NativeRecords nativeArrays M φ d L)
    (hD : M.scalar (denseRoles p 2)=d)
    (hC : M.scalar (parserRoles p 7)=φ.length) (hI : M.scalar (parserRoles p 9)=(occurrenceRecords φ).length)
    (hB : SizesBound a d k B) :
    ∃ N t,t≤familyPrepareCost p a k B ∧ MixedMachine.Run B (familyPrepare p a k) M N t ∧
      PreparedFamily p a d k B L N := by
  have hM' : Bounded B M := hM.weaken ((Nat.le_mul_of_pos_left _ (by omega)).trans hBig)
  have hLayout := nativeLayout L hP hR hM hBig hB.base
  obtain ⟨P,hP₁,hPB,hPS,hPA,hPP⟩ := sizesCommand_exec p a d k B M hM' hD hB
  obtain ⟨Q,t,ht,hQ,hQB,hQS,hQscratch,hQroot,hQcur,hQmask,hQA⟩ := allocateBuffers_exec p a d k B P hPB hPS
  have hQSize : PreparedSizes p a d k Q :=
    hPS.reframe (fun x => hQS _ (by simp [leafScalar]) (by simp [leafScalar]))
      (hQS _ (by simp [baseReg]) (by simp [baseReg])) (hQS _ (by simp [maskLength,outerControl]) (by simp [maskLength,outerControl]))
      (hQS _ (by simp [rareReg]) (by simp [rareReg]))
  obtain ⟨V,hV,hVB,hVR,hVA,hVS⟩ := reductionInit_exec p a d k B Q hQB hQSize hB
  have hVSize : PreparedSizes p a d k V :=
    hQSize.reframe (fun x => hVS _ (by simp [leafScalar]))
      (hVS _ (by simp [baseReg])) (hVS _ (by simp [maskLength,outerControl])) (hVS _ (by simp [rareReg]))
  have hVParse (i : Fin 13) : V.scalar (parserRoles p i)=M.scalar (parserRoles p i) :=
    (hVS _ (by simp)).trans ((hQS _ (by simp) (by simp)).trans (hPP i))
  have hb0 := hB.base
  obtain ⟨N,hN,hNB,hNS,hNA,hNF⟩ := smallInit_exec p a d k B φ.length (occurrenceRecords φ).length V hVB
    (by omega) hVSize ((hVParse 7).trans hC) ((hVParse 9).trans hI)
  have hNSize : PreparedSizes p a d k N :=
    hVSize.reframe (fun x => hNF _ (by simp [leafScalar]) (by simp [leafScalar]) (by simp [leafScalar,found,outerControl]) (by simp [leafScalar,emptyAddress]))
      (hNF _ (by simp [baseReg]) (by simp [baseReg]) (by simp [baseReg,found,outerControl]) (by simp [baseReg,emptyAddress]))
      (hNF _ (by simp [maskLength,outerControl]) (by simp [maskLength,outerControl]) (by simp [maskLength,found,outerControl]) (by simp [maskLength,emptyAddress,outerControl]))
      (hNF _ (by simp [rareReg]) (by simp [rareReg]) (by simp [rareReg,found,outerControl]) (by simp [rareReg,emptyAddress]))
  have hNRed : RegisterReduction.Data (reduceRole p) N B (2*d) k :=
    reductionData_reframe hVR (fun i => hNF _ (by simp) (by simp) (by simp [found,outerControl]) (by simp [emptyAddress]))
  have hAr (i : Fin 3) : N.array (nativeArrays i)=M.array (nativeArrays i) := by
    obtain ⟨hs,hr,hc,hm⟩ := nativeArrays_not_allocated i
    exact (congrFun hNA _).trans ((congrFun hVA _).trans ((hQA _ hs hr hc hm).trans (congrFun hPA _)))
  have hNative := hR.congr_sources hAr
  have hLay := hLayout.congr_sources hAr
  have hScanner : RegisterFamilyInit.Data (initRoles p) familyArrays N B φ d L :=
    ⟨hLay,hNative,fun i => hNB.scalar _,hNS.literals,hNS.incidences'.trans hNative.count.symm⟩
  refine ⟨N,BoundedLanguage.stepCost B*((sizesAtoms p a k).length+1)+(t+
    (BoundedLanguage.stepCost B*((reductionAtoms p).length+1)+BoundedLanguage.stepCost B*((smallAtoms p).length+1))),?_,
    .seq (.arithmetic hP₁) (.seq (.register hQ) (.seq (.arithmetic hV) (.arithmetic hN))),
    ⟨hNB,hNSize,hNRed,hNS,hScanner,?_,?_,?_,?_⟩⟩
  · unfold familyPrepareCost
    calc
      _ = BoundedLanguage.stepCost B*((sizesAtoms p a k).length+1+(reductionAtoms p).length+1+(smallAtoms p).length+1)+t := by ring
      _ ≤ _ := by omega
  · rw [hNA,hVA,hQscratch]
  · rw [hNA,hVA,hQroot]
  · rw [hNA,hVA,hQcur]
  · rw [hNA,hVA,hQmask]

end TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine
