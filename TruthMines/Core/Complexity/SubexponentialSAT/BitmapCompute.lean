module

public import TruthMines.Core.Complexity.SubexponentialSAT.BucketCompute
public import TruthMines.Core.Complexity.SubexponentialSAT.SlotTableLoop

/-! Write the actual rectangular incidence bitmap and count its
occupied addresses. The count is the cardinality of the genuine
literal incidence type, not the rectangular storage size. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary

def bitmapRoles : SlotQuery.Roles Scalar where
  toFun j := ⟨200+j.val,by have := j.isLt; omega⟩
  inj' := by intro i j h; apply Fin.ext; have he := congrArg Fin.val h; change 200+i.val=200+j.val at he; omega

def bitmapRem : Scalar := 212

def bitmapSetup : List (Scalar×Expr Scalar Buffer) :=
  [(bitmapRoles 0,.constant 0),(bitmapRoles 1,.reg literalCount),(bitmapRoles 4,.constant 1),
    (bitmapRoles 7,.binary .add (.reg literalCount) (.constant 2)),(bitmapRem,.reg slotCount),
    (incidenceCount,.constant 0)]

def bitmapCompute (k : ℕ) : Stmt Scalar Buffer :=
  .seq (allocBuffer bitmap (.reg slotCount)) (.seq (setMany bitmapSetup)
    (.primitive (SlotTable.loop bitmapRoles family bitmap incidenceCount bitmapRem k)))

def bitmapComputeCost (k n : ℕ) : ℕ :=
  allocCost (.reg slotCount) n+setManyCost bitmapSetup+(5*k+14)*n+1

structure BitmapFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,(∀ j : Fin 12,bitmapRoles j≠x)→x≠bitmapRem→x≠incidenceCount→x≠allocRem→x≠allocZero→N.scalar x=M.scalar x
  array : ∀ a,a≠bitmap→N.array a=M.array a

theorem bitmapCompute_run {d k B : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (M : Registers Scalar Buffer) (h : BoundedLanguage.Bounded B M) (ho : M.scalar one=1)
    (hl : M.scalar literalCount=2*d) (hspan : M.scalar slotCount=(clauseBase (2*d))^k*(2*d))
    (hbase : 2*d+2≤B) (hF : FamilyBits k (indexedFamily G) (M.array family)) :
    ∃ N u,u≤bitmapComputeCost k ((clauseBase (2*d))^k*(2*d)) ∧ Run B (bitmapCompute k) M N u ∧
      BoundedLanguage.Bounded B N ∧ BitmapFrame M N ∧
      ArraySpec (fun j => (rectActive (k:=k) G j).toNat) (N.array bitmap) ∧
      N.scalar incidenceCount=Fintype.card (LiteralIndex G) := by
  let n := (clauseBase (2*d))^k*(2*d)
  have hnB : n≤B := by dsimp only [n]; rw [← hspan]; exact h.scalar slotCount
  obtain ⟨V,t,ht,hV,hVb,hVF,hVA⟩ := allocBuffer_run bitmap (.reg slotCount) B n M h (h.scalar _) hspan ho
  have hVl : V.scalar literalCount=2*d := (hVF.scalar _ (by decide) (by decide)).trans hl
  have hVn : V.scalar slotCount=n := (hVF.scalar _ (by decide) (by decide)).trans hspan
  have hlB : 2*d≤B := by omega
  let W := setManyState bitmapSetup V
  have hG : setManyGood B bitmapSetup V := by
    simp (disch := decide) only [bitmapSetup,setManyGood,Expr.Good,Expr.eval,Op.eval,Registers.scalar_set_ne,hVl,hVn]
    exact ⟨Nat.zero_le _,hlB,by omega,⟨hlB,by omega,hbase⟩,hnB,Nat.zero_le _,trivial⟩
  have hW : Run B (setMany bitmapSetup) V W (setManyCost bitmapSetup) := setMany_run _ _ _ hG
  have hWb := hW.bounded hVb
  have hWI : W.scalar (bitmapRoles 0)=0 := by
    simp (disch := decide) only [W,bitmapSetup,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
  have hWR : W.scalar bitmapRem=n := by
    simp (disch := decide) only [W,bitmapSetup,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hVn]
  have hWD : SlotTable.Data bitmapRoles family bitmap incidenceCount W B (2*d) k 0 (indexedFamily G) := by
    refine ⟨⟨hWb,?_,?_,?_,?_⟩,?_,?_⟩
    · change FamilyBits k (indexedFamily G) (V.array family)
      rw [hVF.array _ (by decide)]
      exact hF
    · simp (disch := decide) only [W,bitmapSetup,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hVl]
    · simp (disch := decide) only [W,bitmapSetup,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hVl,clauseBase]
    · simp (disch := decide) only [W,bitmapSetup,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
    · change SlotTable.Prefix k (indexedFamily G) 0 (V.array bitmap)
      rw [hVA]; exact SlotTable.Prefix.zero _ _
    · simp [W,bitmapSetup,setManyState,Expr.eval,SlotTable.slotCount]
  obtain ⟨N,u,hu,hN,hND⟩ := SlotTable.loop_exec bitmapRoles family bitmap (by decide) incidenceCount bitmapRem
    (by decide) (by decide) (by decide) B (2*d) k (by omega) (indexedFamily G) hnB W hWI hWR hWD
  refine ⟨N,t+(setManyCost bitmapSetup+u),by unfold bitmapComputeCost; dsimp only [n] at ht; omega,
    Run.seq hV (Run.seq hW (Run.primitive hN hND.query.bounded)),hND.query.bounded,?_,?_,?_⟩
  · refine ⟨?_,?_⟩
    · intro x hx h1 h2 h3 h4
      have hNo : ¬(SlotTable.loop bitmapRoles family bitmap incidenceCount bitmapRem k).writesScalar x := by
        simp [SlotTable.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,hx 0,h1.symm,
          SlotTable.step_writesScalar bitmapRoles family bitmap incidenceCount x k hx h2.symm]
      have hSet : ¬(setMany bitmapSetup).writesScalar x := by
        rw [setMany_writesScalar]
        rintro ⟨e,he⟩
        simp only [bitmapSetup,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
        rcases he with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
        all_goals first | exact hx 0 he.symm | exact hx 1 he.symm | exact hx 4 he.symm | exact hx 7 he.symm | exact h1 he | exact h2 he
      exact (hN.scalar_preserved x hNo).trans ((hW.scalar_preserved x hSet).trans (hVF.scalar x h3 h4))
    · intro a ha
      have hNo : ¬(SlotTable.loop bitmapRoles family bitmap incidenceCount bitmapRem k).writesArray a := by
        simp [SlotTable.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesArray,
          SlotTable.step_writesArray bitmapRoles family bitmap a incidenceCount k ha.symm]
      exact (hN.array_preserved a hNo).trans (hVF.array a ha)
  · refine ⟨hND.outPrefix.length,?_⟩
    intro i
    rw [hND.outPrefix.value _ i.isLt (by rw [hND.outPrefix.length]; exact i.isLt)]
    have hbit := SlotTable.slotBit_le k (indexedFamily G) i.val
    by_cases he : slotBit k (indexedFamily G) i.val=1
    · simp [rectActive,he]
    · have hz : slotBit k (indexedFamily G) i.val=0 := by omega
      simp [rectActive,hz]
  · rw [hND.count,SlotTable.slotCount_full]
    exact Fintype.card_congr (incidenceSlotEquiv hd G hw).symm

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
