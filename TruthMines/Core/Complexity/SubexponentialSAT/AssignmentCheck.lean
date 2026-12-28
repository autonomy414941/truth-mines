module

public import TruthMines.Core.Complexity.SubexponentialSAT.GroupedPrepare
public import TruthMines.Core.Complexity.SubexponentialSAT.TruthMarkerLoop
public import TruthMines.Core.Complexity.SubexponentialSAT.ClauseAcceptance
public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedFallback

/-! Direct evaluation of an actual binary assignment on the leaf
clause family: mark every satisfied clause and check all present
clauses, including the empty clause. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression
open scoped Classical

def markerRoles : TruthMarker.Roles Scalar where
  toFun := ![242,243,244,245,246,247]
  inj' := by decide

def acceptRoles : ClauseAcceptance.Roles Scalar where
  toFun := ![248,249,250,251]
  inj' := by decide

def truthFlags : Buffer := 39

def markerSetup : List (Scalar×Expr Scalar Buffer) :=
  [(markerRoles 0,.constant 0),(markerRoles 1,.reg slotCount),(markerRoles 2,.constant 1),
    (markerRoles 3,.reg literalCount),(markerRoles 4,.constant 2)]

def acceptSetup : List (Scalar×Expr Scalar Buffer) :=
  [(acceptRoles 0,.constant 0),(acceptRoles 1,.reg factorCount),(acceptRoles 2,.constant 1),(acceptRoles 3,.constant 1)]

def assignmentCheck : Stmt Scalar Buffer :=
  .seq (allocBuffer truthFlags (.reg factorCount)) (.seq (setMany markerSetup)
    (.seq (TruthMarker.loop markerRoles bitmap assignment truthFlags)
      (.seq (setMany acceptSetup) (ClauseAcceptance.loop acceptRoles family truthFlags))))

def assignmentCheckCost (d k : ℕ) : ℕ :=
  let f := (clauseBase (2*d))^k
  allocCost (.reg factorCount) f+setManyCost markerSetup+39*(f*(2*d))+1+setManyCost acceptSetup+24*f+1

structure AssignmentCheckFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,(∀ j : Fin 6,markerRoles j≠x)→(∀ j : Fin 4,acceptRoles j≠x)→x≠allocRem→x≠allocZero→N.scalar x=M.scalar x
  array : ∀ a,a≠truthFlags→N.array a=M.array a

theorem assignmentCheck_run {d k B : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (x : Fin d→Bool) (M : Registers Scalar Buffer) (h : BitmapSource (k:=k) G B M)
    (hA : ArraySpec (fun i => (x i).toNat) (M.array assignment)) (h2 : 2≤B) :
    ∃ N u,u≤assignmentCheckCost d k ∧ Run B assignmentCheck M N u ∧ BoundedLanguage.Bounded B N ∧
      AssignmentCheckFrame M N ∧ N.scalar (acceptRoles 3)=(if Covers G (trueLiterals x) then 1 else 0) := by
  let f := (clauseBase (2*d))^k
  let n := f*(2*d)
  have h1 : 1≤B := by omega
  obtain ⟨V,t,ht,hV,hVb,hVF,hVA⟩ := allocBuffer_run truthFlags (.reg factorCount) B f M h.leaf.bounded
    (h.leaf.bounded.scalar _) h.leaf.factors h.leaf.one'
  have hVl : V.scalar literalCount=2*d := (hVF.scalar _ (by decide) (by decide)).trans h.leaf.literals
  have hVn : V.scalar slotCount=n := (hVF.scalar _ (by decide) (by decide)).trans h.leaf.span
  have hlB : 2*d≤B := hVl ▸ hVb.scalar literalCount
  have hnB : n≤B := hVn ▸ hVb.scalar slotCount
  let W := setManyState markerSetup V
  have hG : setManyGood B markerSetup V := by
    simp (disch := decide) only [markerSetup,setManyGood,Expr.Good,Expr.eval,Registers.scalar_set_ne,hVl,hVn]
    exact ⟨Nat.zero_le _,hnB,h1,hlB,h2,trivial⟩
  have hW : Run B (setMany markerSetup) V W (setManyCost markerSetup) := setMany_run _ _ _ hG
  have hWb := hW.bounded hVb
  have hWI : W.scalar (markerRoles 0)=0 := by
    simp (disch := decide) only [W,markerSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
  have hWR : W.scalar (markerRoles 1)=n := by
    simp (disch := decide) only [W,markerSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hVn]
  have hWD : TruthMarker.Data (k:=k) hd markerRoles bitmap assignment truthFlags G x W B 0 := by
    refine ⟨hWb,?_,?_,?_,?_,?_,?_⟩
    · change ArraySpec _ (V.array bitmap)
      rw [hVF.array _ (by decide)]; exact h.active
    · change ArraySpec _ (V.array assignment)
      rw [hVF.array _ (by decide)]; exact hA
    · change ArraySpec _ (V.array truthFlags)
      rw [hVA]
      simpa only [truthPrefix_zero,ite_false] using ArraySpec.replicate f 0
    · simp (disch := decide) only [W,markerSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hVl]
    · simp (disch := decide) only [W,markerSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
    · simp (disch := decide) only [W,markerSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
  obtain ⟨X,u,hu,hX,hXD⟩ := TruthMarker.loop_run hd markerRoles bitmap assignment truthFlags (by decide) (by decide) G x W B hWI hWR hWD
  have hXS (s : Scalar) (hs : ∀ j : Fin 6,markerRoles j≠s) (h1 : s≠allocRem) (h2 : s≠allocZero) : X.scalar s=M.scalar s := by
    have hNo : ¬(TruthMarker.loop markerRoles bitmap assignment truthFlags).writesScalar s := by
      simp [TruthMarker.loop,BoundedLanguage.Expression.forRange,rangeBody,TruthMarker.step,Stmt.writesScalar,hs 0,hs 1,hs 5]
    have hSet : ¬(setMany markerSetup).writesScalar s := by
      rw [setMany_writesScalar]
      rintro ⟨e,he⟩
      simp only [markerSetup,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
      rcases he with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
      all_goals first | exact hs 0 he.symm | exact hs 1 he.symm | exact hs 2 he.symm | exact hs 3 he.symm | exact hs 4 he.symm
    exact (hX.scalar_preserved _ hNo).trans ((hW.scalar_preserved _ hSet).trans (hVF.scalar _ h1 h2))
  have hXA (a : Buffer) (ha : a≠truthFlags) : X.array a=M.array a := by
    have hNo : ¬(TruthMarker.loop markerRoles bitmap assignment truthFlags).writesArray a := by
      simp [TruthMarker.loop,BoundedLanguage.Expression.forRange,rangeBody,TruthMarker.step,Stmt.writesArray,ha.symm]
    exact (hX.array_preserved a hNo).trans (hVF.array a ha)
  have hXf : X.scalar factorCount=f := (hXS _ (by decide) (by decide) (by decide)).trans h.leaf.factors
  let Y := setManyState acceptSetup X
  have hYG : setManyGood B acceptSetup X := by
    simp (disch := decide) only [acceptSetup,setManyGood,Expr.Good,Expr.eval,Registers.scalar_set_ne]
    exact ⟨Nat.zero_le _,hXD.bounded.scalar _,h1,h1,trivial⟩
  have hY : Run B (setMany acceptSetup) X Y (setManyCost acceptSetup) := setMany_run _ _ _ hYG
  have hYb := hY.bounded hXD.bounded
  have hYI : Y.scalar (acceptRoles 0)=0 := by
    simp (disch := decide) only [Y,acceptSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
  have hYR : Y.scalar (acceptRoles 1)=f := by
    simp (disch := decide) only [Y,acceptSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hXf]
  have hYD : ClauseAcceptance.Data (k:=k) hd acceptRoles family truthFlags G x Y B 0 := by
    refine ⟨hYb,?_,hXD.flagData,?_,?_⟩
    · change FamilyBits k (indexedFamily G) (X.array family)
      rw [hXA _ (by decide)]; exact h.leaf.family'
    · simp (disch := decide) only [Y,acceptSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
    · have hz : ClauseAcceptance.acceptsPrefix (k:=k) hd G x 0 := by intro c hc; omega
      simp (disch := decide) only [Y,acceptSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hz,ite_true]
  obtain ⟨N,v,hv,hN,hND,hNC⟩ := ClauseAcceptance.loop_run hd acceptRoles family truthFlags G hw x Y B hYI hYR hYD
  refine ⟨N,t+(setManyCost markerSetup+(u+(setManyCost acceptSetup+v))),?_,
    Run.seq hV (Run.seq hW (Run.seq hX (Run.seq hY hN))),hND.bounded,?_,?_⟩
  · unfold assignmentCheckCost
    dsimp only [f,n] at ht hu hv ⊢
    omega
  · refine ⟨?_,?_⟩
    · intro s hs ha h1 h2
      have hNo : ¬(ClauseAcceptance.loop acceptRoles family truthFlags).writesScalar s := by
        simp [ClauseAcceptance.loop,BoundedLanguage.Expression.forRange,rangeBody,ClauseAcceptance.step,Stmt.writesScalar,ha 0,ha 1,ha 3]
      have hSet : ¬(setMany acceptSetup).writesScalar s := by
        rw [setMany_writesScalar]
        rintro ⟨e,he⟩
        simp only [acceptSetup,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
        rcases he with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
        all_goals first | exact ha 0 he.symm | exact ha 1 he.symm | exact ha 2 he.symm | exact ha 3 he.symm
      exact (hN.scalar_preserved _ hNo).trans ((hY.scalar_preserved _ hSet).trans (hXS s hs h1 h2))
    · intro a ha
      exact (hN.array_preserved a (by simp [ClauseAcceptance.loop,BoundedLanguage.Expression.forRange,rangeBody,ClauseAcceptance.step,Stmt.writesArray])).trans (hXA a ha)
  · by_cases hC : Covers G (trueLiterals x)
    · simp [hC,hNC.mpr hC]
    · rw [ite_eq_right hC]
      have hn : N.scalar (acceptRoles 3)≠1 := fun he => hC (hNC.mp he)
      rw [hND.acc] at hn ⊢
      split at hn <;> simp_all

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
