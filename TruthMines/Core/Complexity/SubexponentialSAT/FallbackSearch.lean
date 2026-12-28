module

public import TruthMines.Core.Complexity.SubexponentialSAT.AssignmentCheck

/-! The small-support fallback uses the actual bounded binary radix
cursor and the complete direct clause evaluator. Its success flag is
the existence of a satisfying assignment among the visited words. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression
open scoped Classical

def fallbackRoles : RadixMachine.Roles Scalar where
  toFun := ![231,232,233,234,235,236,237,238,239]
  inj' := by decide

def fallbackCap : Scalar := 240
def fallbackFound : Scalar := 241

def fallbackStep : Stmt Scalar Buffer :=
  .ifNonzero fallbackFound .skip (.seq assignmentCheck (.set fallbackFound (.reg (acceptRoles 3))))

def fallbackStepCost (d k : ℕ) : ℕ := assignmentCheckCost d k+3

def seenAssignment {d : ℕ} (G : ClauseFamily (Fin d×Bool)) (hist : List (List ℕ)) : Prop :=
  ∃ xs∈hist,Covers G (trueLiterals (decodeAssignment xs))

theorem seenAssignment_cons {d : ℕ} (G : ClauseFamily (Fin d×Bool)) (xs : List ℕ) (hist : List (List ℕ)) :
    seenAssignment G (xs::hist) ↔ Covers G (trueLiterals (decodeAssignment xs)) ∨ seenAssignment G hist := by
  unfold seenAssignment
  constructor
  · rintro ⟨w,hw,hx⟩
    rcases List.mem_cons.mp hw with rfl|hw
    · exact Or.inl hx
    · exact Or.inr ⟨w,hw,hx⟩
  · rintro (hx|⟨w,hw,hx⟩)
    · exact ⟨xs,by simp,hx⟩
    · exact ⟨w,List.mem_cons_of_mem _ hw,hx⟩

structure FallbackState {d k : ℕ} (G : ClauseFamily (Fin d×Bool)) (B : ℕ) (hist : List (List ℕ))
    (M : Registers Scalar Buffer) : Prop where
  source : BitmapSource (k:=k) G B M
  found : M.scalar fallbackFound=(if seenAssignment G hist then 1 else 0)

theorem BitmapSource.reframeFallback {d k B : ℕ} {G : ClauseFamily (Fin d×Bool)} {M N : Registers Scalar Buffer}
    (h : BitmapSource (k:=k) G B M) (hNb : BoundedLanguage.Bounded B N)
    (hf : RadixMachine.SamePayload fallbackRoles assignment M N) : BitmapSource (k:=k) G B N := by
  have hF : LeafFrame M N := by
    refine ⟨?_,hf.2 _ (by decide)⟩
    intro x hx
    simp only [leafScalars,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact hf.1 _ (by decide)
  exact h.reframe hNb hF (hf.1 _ (by decide)) (hf.2 _ (by decide))

theorem BitmapSource.reframeCheck {d k B : ℕ} {G : ClauseFamily (Fin d×Bool)} {M N : Registers Scalar Buffer}
    (h : BitmapSource (k:=k) G B M) (hNb : BoundedLanguage.Bounded B N)
    (hf : AssignmentCheckFrame M N) : BitmapSource (k:=k) G B N := by
  have hF : LeafFrame M N := by
    refine ⟨?_,hf.array _ (by decide)⟩
    intro x hx
    simp only [leafScalars,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact hf.scalar _ (by decide) (by decide) (by decide) (by decide)
  exact h.reframe hNb hF (hf.scalar _ (by decide) (by decide) (by decide) (by decide)) (hf.array _ (by decide))

theorem BitmapSource.setControl {d k B : ℕ} {G : ClauseFamily (Fin d×Bool)} {M : Registers Scalar Buffer}
    (h : BitmapSource (k:=k) G B M) {s : Scalar} (v : ℕ) (hv : v≤B) (hs : s∉leafScalars) (hc : incidenceCount≠s) :
    BitmapSource (k:=k) G B (M.setScalar s v) :=
  h.reframe (h.leaf.bounded.setScalar _ _ hv) (LeafFrame.set _ hs) (Registers.scalar_set_ne _ hc _) rfl

theorem fallbackReady_afterCheck {d R B : ℕ} {xs : List ℕ} {M N : Registers Scalar Buffer}
    (h : RadixMachine.Ready fallbackRoles assignment variableCount B 2 d R xs M)
    (hN : BoundedLanguage.Bounded B N) (hf : AssignmentCheckFrame M N) :
    RadixMachine.Ready fallbackRoles assignment variableCount B 2 d R xs N :=
  ⟨⟨hN,(hf.array _ (by decide)).trans h.data.digits,
    (hf.scalar _ (by decide) (by decide) (by decide) (by decide)).trans h.data.free,
    (hf.scalar _ (by decide) (by decide) (by decide) (by decide)).trans h.data.done,
    (hf.scalar _ (by decide) (by decide) (by decide) (by decide)).trans h.data.radix,
    (hf.scalar _ (by decide) (by decide) (by decide) (by decide)).trans h.data.one,h.data.valid,h.data.capacity⟩,
    h.length,(hf.scalar _ (by decide) (by decide) (by decide) (by decide)).trans h.length_reg,h.weight⟩

theorem fallbackReady_setFound {d R B : ℕ} {xs : List ℕ} {M : Registers Scalar Buffer}
    (h : RadixMachine.Ready fallbackRoles assignment variableCount B 2 d R xs M) (v : ℕ) (hv : v≤B) :
    RadixMachine.Ready fallbackRoles assignment variableCount B 2 d R xs (M.setScalar fallbackFound v) :=
  ⟨⟨h.data.bounded.setScalar _ _ hv,h.data.digits,
    (Registers.scalar_set_ne _ (by decide : fallbackRoles 2≠fallbackFound) _).trans h.data.free,
    (Registers.scalar_set_ne _ (by decide : fallbackRoles 4≠fallbackFound) _).trans h.data.done,
    (Registers.scalar_set_ne _ (by decide : fallbackRoles 5≠fallbackFound) _).trans h.data.radix,
    (Registers.scalar_set_ne _ (by decide : fallbackRoles 6≠fallbackFound) _).trans h.data.one,h.data.valid,h.data.capacity⟩,
    h.length,(Registers.scalar_set_ne _ (by decide : variableCount≠fallbackFound) _).trans h.length_reg,h.weight⟩

theorem assignment_of_cursor {d R B : ℕ} {xs : List ℕ} {M : Registers Scalar Buffer}
    (h : RadixMachine.Ready fallbackRoles assignment variableCount B 2 d R xs M) :
    ArraySpec (fun i : Fin d => (decodeAssignment xs i).toNat) (M.array assignment) := by
  rw [h.data.digits]
  refine ⟨h.length,?_⟩
  intro i
  have hi : i.val<xs.length := by rw [h.length]; exact i.isLt
  rw [decodeAssignment,List.getElem?_eq_getElem hi,Option.getD_some]
  have hBit := h.data.valid _ (List.getElem_mem hi)
  by_cases he : xs[i.val]=1
  · simp [he]
  · have hz : xs[i.val]=0 := by omega
    simp [hz]

theorem fallbackStep_run {d k R B : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (h2 : 2≤B) (hist : List (List ℕ)) (xs : List ℕ) (M : Registers Scalar Buffer)
    (h : FallbackState (k:=k) G B hist M) (hReady : RadixMachine.Ready fallbackRoles assignment variableCount B 2 d R xs M) :
    ∃ N u,u≤fallbackStepCost d k ∧ Run B fallbackStep M N u ∧
      RadixMachine.Ready fallbackRoles assignment variableCount B 2 d R xs N ∧ FallbackState (k:=k) G B (xs::hist) N := by
  by_cases hSeen : seenAssignment G hist
  · have hTrue : 0<M.scalar fallbackFound := by simp [h.found,hSeen]
    have hNew := (seenAssignment_cons G xs hist).mpr (Or.inr hSeen)
    exact ⟨M,2,by unfold fallbackStepCost; omega,Run.ifTrue hTrue (Run.skip M),hReady,⟨h.source,by simp [h.found,hSeen,hNew]⟩⟩
  · have hFalse : M.scalar fallbackFound=0 := by simp [h.found,hSeen]
    obtain ⟨V,t,ht,hV,hVb,hVF,hVA⟩ := assignmentCheck_run hd G hw (decodeAssignment xs) M h.source (assignment_of_cursor hReady) h2
    let z := if Covers G (trueLiterals (decodeAssignment xs)) then 1 else 0
    let N := V.setScalar fallbackFound z
    have hZ : z≤B := by dsimp only [z]; split <;> omega
    have hN : Run B (.set fallbackFound (.reg (acceptRoles 3))) V N 2 := by
      simpa only [N,z,Expr.eval,Expr.slots,hVA] using Run.set V fallbackFound (.reg (acceptRoles 3)) (hVb.scalar _)
    refine ⟨N,1+(t+2),by unfold fallbackStepCost; omega,Run.ifFalse hFalse (Run.seq hV hN),
      fallbackReady_setFound (fallbackReady_afterCheck hReady hVb hVF) z hZ,
      ⟨(h.source.reframeCheck hVb hVF).setControl z hZ (by decide) (by decide),?_⟩⟩
    change z=_
    rw [seenAssignment_cons]
    simp [z,hSeen]

def fallbackSetup (R : ℕ) : List (Scalar×Expr Scalar Buffer) :=
  [(fallbackCap,.constant R),(fallbackFound,.constant 0)]

def fallbackSearch (R : ℕ) : Stmt Scalar Buffer :=
  .seq (setMany (fallbackSetup R)) (.seq (RadixMachine.init fallbackRoles assignment variableCount fallbackCap 2)
    (RadixMachine.visitExpr fallbackRoles assignment variableCount (by decide) fallbackStep))

def fallbackSearchCost (d k R : ℕ) : ℕ :=
  setManyCost (fallbackSetup R)+RadixMachine.initCost (A:=Buffer) fallbackRoles variableCount fallbackCap 2 d+
    (fallbackStepCost d k+13*d+5)*(validRadixWords 2 d R).card+1

theorem fallbackSearch_run {d k R B : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (M : Registers Scalar Buffer) (h : BitmapSource (k:=k) G B M) (h2 : 2≤B) (hR : R≤B)
    (hVars : (familyVars G).card≤R) :
    ∃ N u,u≤fallbackSearchCost d k R ∧ Run B (fallbackSearch R) M N u ∧
      BitmapSource (k:=k) G B N ∧ N.scalar fallbackFound=(if ∃ x : Fin d→Bool,Covers G (trueLiterals x) then 1 else 0) := by
  let V := (M.setScalar fallbackCap R).setScalar fallbackFound 0
  have hV : Run B (setMany (fallbackSetup R)) M V (setManyCost (fallbackSetup R)) := by
    have hG : setManyGood B (fallbackSetup R) M := ⟨hR,Nat.zero_le _,trivial⟩
    simpa only [fallbackSetup,V,setManyState,Expr.eval] using setMany_run (fallbackSetup R) M B hG
  have hVD := (h.setControl R hR (by decide) (by decide : incidenceCount≠fallbackCap)).setControl 0 (Nat.zero_le _) (by decide) (by decide : incidenceCount≠fallbackFound)
  have hVC : V.scalar fallbackCap=R := by simp [V,Registers.scalar_set_ne _ (by decide : fallbackCap≠fallbackFound)]
  obtain ⟨W,t,ht,hW,hWR,hWF⟩ := RadixMachine.init_run fallbackRoles assignment variableCount fallbackCap B 2 d R (by decide) h2
    (by decide) (by decide) V hVD.leaf.bounded hVD.leaf.variables' hVC
  have hWD := hVD.reframeFallback hWR.data.bounded hWF
  let P hist N := FallbackState (k:=k) G B hist N
  have hStart : P [] W := ⟨hWD,by rw [hWF.1 fallbackFound (by decide)]; simp [V,seenAssignment]⟩
  have hStable : ∀ hist M N,RadixMachine.SamePayload fallbackRoles assignment M N → BoundedLanguage.Bounded B N → P hist M → P hist N :=
    fun hist M N hf hb hM => ⟨hM.source.reframeFallback hb hf,(hf.1 _ (by decide)).trans hM.found⟩
  have hBody : ∀ hist xs M,RadixMachine.Ready fallbackRoles assignment variableCount B 2 d R xs M→P hist M→
      ∃ N u,u≤fallbackStepCost d k ∧ Run B fallbackStep M N u ∧ RadixMachine.Ready fallbackRoles assignment variableCount B 2 d R xs N ∧ P (xs::hist) N :=
    fun hist xs M hReady hM => fallbackStep_run hd G hw h2 hist xs M hM hReady
  have hdB : d≤B := h.leaf.variables' ▸ h.leaf.bounded.scalar _
  obtain ⟨N,l,u,_,hList,hu,hN,_,hNP⟩ := RadixMachine.visitExpr_all_framed fallbackRoles assignment variableCount
    (by decide) B 2 d R (fallbackStepCost d k) (by decide) hdB fallbackStep P hStable hBody W hWR hStart
  have hSeen : seenAssignment G l.reverse ↔ ∃ xs∈validRadixWords 2 d R,Covers G (trueLiterals (decodeAssignment xs)) := by
    unfold seenAssignment
    apply exists_congr
    intro xs
    rw [List.mem_reverse,←List.mem_toFinset,hList]
  have hEq := hSeen.trans (boundedWeight_search_correct G R hVars)
  refine ⟨N,setManyCost (fallbackSetup R)+(t+u),by unfold fallbackSearchCost; omega,
    Run.seq hV (Run.seq hW hN),hNP.source,?_⟩
  rw [hNP.found]
  simp [hEq]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
