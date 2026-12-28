module

public import TruthMines.Core.Complexity.SubexponentialSAT.FamilyPrepare
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterReductionPhase

/-! Actual initial family construction, deletion of nonminimal clauses,
and the exact empty-clause rejection test before sparse replay. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine

open Finset Sparsification CookLevin FiniteStackTM2.Structured BoundedLanguage
open BoundedLanguage.Expression LeafRegisters ReplayMachine
open scoped Classical

theorem initLoop_not_scalar (p : Stmt Scalar Buffer) (x : S p) (h : ∀ i,initRoles p i≠x) :
    ¬(RegisterFamilyInit.initLoop (initRoles p) familyArrays).writesScalar x := by
  have hStep := RegisterFamilyInit.step_writesScalar (initRoles p) familyArrays x (fun i _ _ => h i) (h 21)
  simp only [RegisterFamilyInit.initLoop,FiniteStackTM2.Structured.forRange,RegCmd.writesScalar,not_or]
  exact ⟨hStep,h 0,h 20⟩

theorem initLoop_not_array (p : Stmt Scalar Buffer) (x : A) (h : scratch≠x) :
    ¬(RegisterFamilyInit.initLoop (initRoles p) familyArrays).writesArray x := by
  have hStep := RegisterFamilyInit.step_writesArray (initRoles p) familyArrays x h
  simpa only [RegisterFamilyInit.initLoop,FiniteStackTM2.Structured.forRange,RegCmd.writesArray,or_false] using hStep

def familyCompute (p : Stmt Scalar Buffer) (k : ℕ) : MixedMachine.Program (S p) A :=
  .seq (.register (RegisterFamilyInit.initLoop (initRoles p) familyArrays))
    (.seq (.register (RegisterPrune.query (RegisterReduction.pruneRoles (reduceRole p)) scratch root k))
      (.arithmetic (.get root (emptyAddress p) (emptyMarker p) (by simp [emptyAddress,emptyMarker]))))

def familyComputeCost (B d k clauses : ℕ) : ℕ :=
  (RegisterFamilyInit.codeCost B d+100*(B+3)+3)*clauses+1+
    RegisterPrune.queryCost B (2*d) k+BoundedLanguage.stepCost B

theorem clauseCode_empty (m k : ℕ) : clauseCode k (∅ : Finset (Fin m))=0 := by
  simp only [clauseCode,clauseDigits,sort_empty,List.map_nil,card_empty,Nat.sub_zero,List.nil_append]
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,positionalValue,ih]; simp

theorem empty_mem_codes {m k : ℕ} (F : ClauseFamily (Fin m)) (hw : ∀ c∈F,c.card≤k) :
    0∈familyCodes k F ↔ (∅ : Finset (Fin m))∈F := by
  constructor
  · intro h
    obtain ⟨c,hc,he⟩ := mem_image.mp h
    have h0 : clauseCode k c=clauseCode k (∅ : Finset (Fin m)) := he.trans (clauseCode_empty m k).symm
    have hh := clauseCode_injective_on (hw c hc) (by simp) h0
    rwa [← hh]
  · intro h
    exact mem_image.mpr ⟨∅,h,clauseCode_empty m k⟩

theorem empty_mem_prune {m : ℕ} (F : ClauseFamily (Fin m)) : (∅ : Finset (Fin m))∈prune F ↔ ∅∈F := by
  refine ⟨fun h => prune_subset _ h,fun h => mem_filter.mpr ⟨h,?_⟩⟩
  rintro ⟨c,_,hc⟩
  exact hc.ne (Finset.Subset.antisymm hc.le (empty_subset _))

theorem empty_mem_indexed {d : ℕ} (G : ClauseFamily (Fin d×Bool)) :
    (∅ : Finset (Fin (2*d)))∈indexedFamily G ↔ ∅∈G := by
  constructor
  · intro h
    obtain ⟨c,hc,he⟩ := mem_image.mp h
    have hCard : c.card=0 := by simpa using congrArg Finset.card he
    rwa [← card_eq_zero.mp hCard]
  · intro h
    exact mem_image.mpr ⟨∅,h,by simp⟩

structure ReadyFamily (p : Stmt Scalar Buffer) (a d k B : ℕ) (G : ClauseFamily (Fin d×Bool))
    (M : Registers (S p) A) : Prop where
  bounded : Bounded B M
  dimensions : Dimensions p d k M
  reduction : RegisterReduction.Data (reduceRole p) M B (2*d) k
  root' : FamilyBits k (prune (indexedFamily G)) (M.array root)
  scratch' : RegisterReduction.Buffer (2*d) k (M.array scratch)
  current' : RegisterReduction.Buffer (2*d) k (M.array current)
  ready : RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p) (introBudget a k*(2*d)) (k*(2*d)/a)
    (List.replicate (introBudget a k*(2*d)) false) M
  answer : M.scalar (found p)=0
  empty' : M.scalar (emptyMarker p)=(if (∅ : Finset (Fin d×Bool))∈G then 1 else 0)

theorem ReadyFamily.replayData {p : Stmt Scalar Buffer} {a d k B : ℕ} {G : ClauseFamily (Fin d×Bool)}
    {M : Registers (S p) A} (h : ReadyFamily p a d k B G M)
    (T : Tree (thresholdFor a) (prune (indexedFamily G))) : ReplayData p k B T [] M :=
  ⟨PayloadBound.of_bounded h.bounded,h.dimensions,h.reduction,
    fun i => h.bounded.scalar _,h.root',h.current',h.scratch',by simpa [seenSat] using h.answer⟩

theorem familyCompute_exec (p : Stmt Scalar Buffer) (a d k B : ℕ) (φ : CNF) (L : Labeling φ d)
    (hw : ∀ c∈φ,c.length≤k) (M : Registers (S p) A) (hM : PreparedFamily p a d k B L M)
    (hB : SizesBound a d k B) :
    ∃ N t,t≤familyComputeCost B d k φ.length ∧ MixedMachine.Run B (familyCompute p k) M N t ∧
      ReadyFamily p a d k B L.family N := by
  let F := indexedFamily L.family
  have hF : ∀ c∈F,c.card≤k := indexedFamily_width (L.family_width hw)
  have hφ : φ.length≤B := hM.small.clauses' ▸ hM.bounded.scalar (initRoles p 20)
  have hEmpty : FamilyBits k (∅ : ClauseFamily (Fin (2*d))) (M.array scratch) := by rw [hM.scratch']; exact FamilyBits.empty _ _
  obtain ⟨V,t,ht,hV,hVD,hVF⟩ := RegisterFamilyInit.initLoop_exec (initRoles p) familyArrays k B φ d L hw hB.capacity hB.base hφ
    M hM.records hEmpty hM.small.first hM.small.clauses'
  have hVFamily : FamilyBits k F (V.array scratch) := hVF
  have hVS (x : S p) (hx : ∀ i,initRoles p i≠x) : V.scalar x=M.scalar x :=
    hV.scalar_preserved _ (initLoop_not_scalar p x hx)
  have hVA (x : A) (hx : scratch≠x) : V.array x=M.array x :=
    hV.array_preserved _ (initLoop_not_array p x hx)
  have hRedV : RegisterReduction.Data (reduceRole p) V B (2*d) k :=
    reductionData_reframe hM.reduction (fun i => hVS _ (by simp))
  have hVB : Bounded B V := by
    refine ⟨?_,?_,?_⟩
    · intro x
      by_cases he : ∃ i,initRoles p i=x
      · obtain ⟨i,rfl⟩ := he; exact hVD.bound i
      · rw [hVS x (fun i hi => he ⟨i,hi⟩)]; exact hM.bounded.scalar _
    · intro x
      by_cases hx : scratch=x
      · subst x; rw [hVFamily.length]; exact hB.capacity
      · rw [hVA _ hx]; exact hM.bounded.length _
    · intro x n hn
      by_cases hx : scratch=x
      · subst x; exact (hVFamily.all_le n hn).trans (by have := hB.base; omega)
      · rw [hVA _ hx] at hn; exact hM.bounded.cell _ _ hn
  have hRoot0 : RegisterReduction.Buffer (2*d) k (V.array root) := by
    rw [hVA _ (by simp [scratch,root]),hM.root']
    exact RegisterReduction.buffer_of_family (FamilyBits.empty _ _)
  obtain ⟨Q,u,hu,hQ,hRedQ,hQsrc,hQroot⟩ := RegisterReduction.pruneFamily_exec (reduceRole p) scratch root
    (by simp [scratch,root]) k B (2*d) F hF V hVFamily (hRoot0.prefix _) hB.capacity hB.base hRedV
  have hQS (x : S p) (hx : ∀ i,reduceRole p i≠x) : Q.scalar x=V.scalar x :=
    hQ.scalar_preserved _ (RegisterPrune.query_writesScalar _ _ _ _ _ (fun i => hx (.prune i)))
  have hQA (x : A) (hx : root≠x) : Q.array x=V.array x :=
    hQ.array_preserved _ (RegisterPrune.query_writesArray _ _ _ _ _ hx)
  have hQB : Bounded B Q := by
    refine ⟨?_,?_,?_⟩
    · intro x
      by_cases he : ∃ i,reduceRole p i=x
      · obtain ⟨i,rfl⟩ := he; exact hRedQ.bound i
      · rw [hQS x (fun i hi => he ⟨i,hi⟩)]; exact hVB.scalar _
    · intro x
      by_cases hx : root=x
      · subst x; rw [hQroot.length]; exact hB.capacity
      · rw [hQA _ hx]; exact hVB.length _
    · intro x n hn
      by_cases hx : root=x
      · subst x; exact (hQroot.all_le n hn).trans (by have := hB.base; omega)
      · rw [hQA _ hx] at hn; exact hVB.cell _ _ hn
  have hAddr : Q.scalar (emptyAddress p)=0 := (hQS _ (by simp [emptyAddress])).trans
    ((hVS _ (by simp [emptyAddress])).trans hM.small.address)
  have hAddrLt : Q.scalar (emptyAddress p)<(Q.array root).length := by
    rw [hAddr,hQroot.length]
    unfold clauseBase
    positivity
  let v := if (∅ : Finset (Fin d×Bool))∈L.family then 1 else 0
  have hRead : (Q.array root)[Q.scalar (emptyAddress p)]'hAddrLt=v := by
    have hv := hQroot.value _ hAddrLt
    have hw' : ∀ c∈prune F,c.card≤k := fun c hc => hF c (prune_subset _ hc)
    have hIff : Q.scalar (emptyAddress p)∈familyCodes k (prune F) ↔ (∅ : Finset (Fin d×Bool))∈L.family := by
      rw [hAddr,empty_mem_codes _ hw',empty_mem_prune]
      exact empty_mem_indexed L.family
    have hRHS : (if Q.scalar (emptyAddress p)∈familyCodes k (prune F) then 1 else 0)=v := by
      by_cases h : (∅ : Finset (Fin d×Bool))∈L.family
      · simp [v,h,hIff.mpr h]
      · simp [v,h,show ¬Q.scalar (emptyAddress p)∈familyCodes k (prune F) from fun hh => h (hIff.mp hh)]
    exact (by simpa only [List.getElem?_eq_getElem hAddrLt,Option.getD_some] using hv.trans hRHS)
  let N := Q.setScalar (emptyMarker p) v
  have hNv : Bounded B N := hQB.setScalar _ _ (by unfold v; split <;> have := hB.base <;> omega)
  have hN : Exec B (.get root (emptyAddress p) (emptyMarker p) (by simp [emptyAddress,emptyMarker])) Q N 1 := by
    simpa only [N,hRead] using Exec.get Q root (emptyAddress p) (emptyMarker p)
      (by simp [emptyAddress,emptyMarker]) hQB hAddrLt
  have hs (x : S p) (hi : ∀ i,initRoles p i≠x) (hr : ∀ i,reduceRole p i≠x) (he : x≠emptyMarker p) :
      N.scalar x=M.scalar x := (Registers.scalar_set_ne _ he _).trans ((hQS _ hr).trans (hVS _ hi))
  have hDims := hM.sizes.dimensions.reframe (fun x => hs _ (by simp [leafScalar]) (by simp [leafScalar]) (by simp [leafScalar,emptyMarker]))
  have hRedN : RegisterReduction.Data (reduceRole p) N B (2*d) k :=
    reductionData_reframe hRedQ (fun i => Registers.scalar_set_ne _ (by simp [emptyMarker]) _)
  have hMask : N.array mask=(List.replicate (introBudget a k*(2*d)) false).map Bool.toNat := by
    change Q.array mask=_
    rw [hQA _ (by simp [root,mask]),hVA _ (by simp [scratch,mask]),hM.mask',List.map_replicate]
    rfl
  have hEnum (i : Fin 5) : N.scalar (enumRoles p i)=M.scalar (enumRoles p i) := hs _ (by simp) (by simp) (by simp [emptyMarker])
  have countF (n : ℕ) : (List.replicate n false).count true=0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  have hReady : RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p) (introBudget a k*(2*d))
      (k*(2*d)/a) (List.replicate (introBudget a k*(2*d)) false) N := by
    refine ⟨by simp,by rw [countF]; exact Nat.zero_le _,hMask,(hs _ (by simp [maskLength,outerControl]) (by simp [maskLength,outerControl])
      (by simp [maskLength,outerControl,emptyMarker])).trans hM.sizes.depth,?_,?_,?_,?_,?_⟩
    · rw [hEnum 0,hM.small.enumFirst]; exact Nat.zero_le _
    · exact (hEnum 1).trans hM.small.enumRemaining
    · rw [countF,Nat.sub_zero]; exact (hEnum 2).trans hM.small.enumRare
    · rw [hEnum 3,hM.small.enumCell]; decide
    · exact (hEnum 4).trans hM.small.enumRunning
  refine ⟨N,t+(u+BoundedLanguage.stepCost B*1),?_,.seq (.register hV) (.seq (.register hQ) (.arithmetic hN)),
    ⟨hNv,hDims,hRedN,hQroot,RegisterReduction.buffer_of_family hQsrc,?_,hReady,
      (hs _ (by simp [found,outerControl]) (by simp [found,outerControl]) (by simp [found,outerControl,emptyMarker])).trans hM.small.answer,
      by simp [N,v]⟩⟩
  · unfold familyComputeCost; omega
  · change RegisterReduction.Buffer (2*d) k (Q.array current)
    rw [hQA _ (by simp [root,current]),hVA _ (by simp [scratch,current]),hM.current']
    exact RegisterReduction.buffer_of_family (FamilyBits.empty _ _)

end TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine
