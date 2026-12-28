module

public import TruthMines.Core.Complexity.SubexponentialSAT.PrimeCount
public import TruthMines.Core.Complexity.SubexponentialSAT.SeedWord

/-! One complete color table of a binary seed, using the actual
runtime bit width, code count, and row offset. Both sides of a
bipartite incidence use this same fixed machine routine. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression

def seedBuffer : Buffer := 35
def schedRoles : ScheduleTable.Roles Scalar where
  toFun j := ⟨150+j.val,by have := j.isLt; omega⟩
  inj' := by intro i j h; apply Fin.ext; have he := congrArg Fin.val h; change 150+i.val=150+j.val at he; omega

def schedN : Scalar := 180
def schedW : Scalar := 181
def schedOffset : Scalar := 182

def colorLenExpr (Q : ℕ) : Expr Scalar Buffer := .binary .mul (.constant Q) (.reg schedN)

def colorSetup (Q s : ℕ) : List (Scalar×Expr Scalar Buffer) :=
  [(schedRoles 19,.constant 0),(schedRoles 20,colorLenExpr Q),(schedRoles 2,.constant 1),(schedRoles 3,.constant 2),
    (schedRoles 14,.reg schedW),(schedRoles 21,.reg schedN),(schedRoles 22,.constant s),
    (schedRoles 23,.binary .mul (.constant s) (.reg schedW)),(schedRoles 24,.reg schedOffset)]

def colorCompute (Q s : ℕ) (dst : Buffer) : Stmt Scalar Buffer :=
  .seq (allocBuffer dst (colorLenExpr Q)) (.seq (setMany (colorSetup Q s))
    (.primitive (ScheduleTable.loop schedRoles seedBuffer dst)))

def colorComputeCost (Q s w n : ℕ) : ℕ :=
  allocCost (colorLenExpr Q) (Q*n)+setManyCost (colorSetup Q s)+((10*w+13)*s+13)*(Q*n)+1

structure ColorFrame (dst : Buffer) (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,(∀ j : Fin 26,schedRoles j≠x)→x≠allocRem→x≠allocZero→N.scalar x=M.scalar x
  array : ∀ a,a≠dst→N.array a=M.array a

theorem colorCompute_run {Q s w n base B : ℕ} (hn : 0<n) (hN : n≤2^w)
    (z : BinaryScheduleSeed Q s w) (dst : Buffer) (hdst : dst≠seedBuffer)
    (M : Registers Scalar Buffer) (hM : BoundedLanguage.Bounded B M)
    (hOne : M.scalar one=1) (hCodes : M.scalar schedN=n)
    (hWidth : M.scalar schedW=w) (hOff : M.scalar schedOffset=base)
    (hLen : base+Q*(s*w)≤(M.array seedBuffer).length)
    (hSeed : ∀ t : Fin Q,∀ j : Fin s,∀ l : Fin w,
      (M.array seedBuffer)[base+t.val*(s*w)+j.val*w+l.val]?.getD 0=(z t j l).val)
    (hQ : Q≤B) (hs : s≤B) (hG : 2^s≤B) (hT : 2≤B) (hSize : Q*n≤B)
    (hStride : s*w≤B) :
    ∃ N u,u≤colorComputeCost Q s w n ∧ Run B (colorCompute Q s dst) M N u ∧ BoundedLanguage.Bounded B N ∧
      ColorFrame dst M N ∧
      ArraySpec (tableAt hn (fun i => explicitColorSchedule z (nativeCode n w hN i))) (N.array dst) := by
  have hE : (colorLenExpr Q).eval M=Q*n := by simp [colorLenExpr,Expr.eval,Op.eval,hCodes]
  have hEG : (colorLenExpr Q).Good B M := ⟨hQ,hM.scalar _,by change (colorLenExpr Q).eval M≤B; rw [hE]; exact hSize⟩
  obtain ⟨V,t,ht,hV,hVb,hVF,hVA⟩ := allocBuffer_run dst (colorLenExpr Q) B (Q*n) M hM hEG hE hOne
  have hvN : V.scalar schedN=n := (hVF.scalar _ (by decide) (by decide)).trans hCodes
  have hvW : V.scalar schedW=w := (hVF.scalar _ (by decide) (by decide)).trans hWidth
  have hvO : V.scalar schedOffset=base := (hVF.scalar _ (by decide) (by decide)).trans hOff
  have hnB : n≤B := hvN ▸ hVb.scalar schedN
  have hwB : w≤B := hvW ▸ hVb.scalar schedW
  have hbB : base≤B := hvO ▸ hVb.scalar schedOffset
  let W := setManyState (colorSetup Q s) V
  have hGd : setManyGood B (colorSetup Q s) V := by
    simp (disch := decide) only [colorSetup,colorLenExpr,setManyGood,Expr.Good,Expr.eval,Op.eval,Registers.scalar_set_ne,hvN,hvW,hvO]
    exact ⟨Nat.zero_le _,⟨hQ,hnB,hSize⟩,by omega,hT,hwB,hnB,hs,⟨hs,hwB,hStride⟩,hbB,trivial⟩
  have hW : Run B (setMany (colorSetup Q s)) V W (setManyCost (colorSetup Q s)) := setMany_run _ _ _ hGd
  have hWb := hW.bounded hVb
  have hWA : W.array=V.array := by
    funext a
    exact hW.array_preserved a (setMany_writesArray _ _)
  have hWI : W.scalar (schedRoles 19)=0 := by
    simp (disch := decide) only [W,colorSetup,colorLenExpr,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
  have hWR : W.scalar (schedRoles 20)=Q*n := by
    simp (disch := decide) only [W,colorSetup,colorLenExpr,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hvN]
  have hWD : ScheduleTable.Data hn hN schedRoles seedBuffer dst z W B base 0 := by
    refine ⟨hWb,?_,?_,?_,by intro j hj; omega,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hWA,hVF.array _ hdst.symm]; exact hLen
    · intro t j l
      rw [hWA,hVF.array _ hdst.symm]; exact hSeed t j l
    · rw [hWA,hVA,List.length_replicate]
    all_goals simp (disch := decide) only [W,colorSetup,colorLenExpr,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne,
      Registers.scalar_set_same,hvN,hvW,hvO]
  obtain ⟨N,u,hu,hNRun,hND⟩ := ScheduleTable.loop_exec hn hN schedRoles seedBuffer dst hdst z W B base hWI hWR hG hWD
  refine ⟨N,t+(setManyCost (colorSetup Q s)+u),by unfold colorComputeCost; omega,
    Run.seq hV (Run.seq hW (Run.primitive hNRun hND.bounded)),hND.bounded,?_,?_⟩
  · refine ⟨?_,?_⟩
    · intro x hx h1 h2
      have hNo : ¬(ScheduleTable.loop schedRoles seedBuffer dst).writesScalar x := by
        simp [ScheduleTable.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,hx 19,hx 20,
          ScheduleTable.step_frame schedRoles seedBuffer dst x (fun j => hx ⟨j.val,by omega⟩) (hx 25)]
      have hSet : ¬(setMany (colorSetup Q s)).writesScalar x := by
        rw [setMany_writesScalar]
        rintro ⟨e,he⟩
        simp only [colorSetup,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
        rcases he with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
        all_goals first | exact hx 19 he.symm | exact hx 20 he.symm | exact hx 2 he.symm | exact hx 3 he.symm | exact hx 14 he.symm |
          exact hx 21 he.symm | exact hx 22 he.symm | exact hx 23 he.symm | exact hx 24 he.symm
      exact (hNRun.scalar_preserved x hNo).trans ((hW.scalar_preserved x hSet).trans (hVF.scalar x h1 h2))
    · intro a ha
      have hNo : ¬(ScheduleTable.loop schedRoles seedBuffer dst).writesArray a := by
        simp [ScheduleTable.loop,BoundedLanguage.forRange,ScheduleTable.step,BoundedLanguage.Cmd.writesArray,
          ScheduleTable.prepare_writesArray,ScheduleTable.colorLoop_writesArray,ha.symm]
      exact (hNRun.array_preserved a hNo).trans ((congrFun hWA a).trans (hVF.array a ha))
  · exact ⟨hND.colorLength,fun i => hND.colorPrefix i i.isLt⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
