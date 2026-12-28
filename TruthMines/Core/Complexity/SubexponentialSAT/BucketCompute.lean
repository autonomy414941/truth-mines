module

public import TruthMines.Core.Complexity.SubexponentialSAT.ColorPair
public import TruthMines.Core.Complexity.SubexponentialSAT.BucketScan

/-! Count all label fibers and write the within-fiber rank of each
enabled address, with zero-initialized native buffers. Both incidence
buckets and variable groups use this exact routine. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset FiniteStackTM2.Structured BoundedLanguage.Expression

def bucketRoles : BucketScan.Roles Scalar where
  toFun := ![190,191,192,193,194,195]
  inj' := by decide

def bucketLen : Scalar := 196

def bucketSetup : List (Scalar×Expr Scalar Buffer) :=
  [(bucketRoles 0,.constant 0),(bucketRoles 1,.reg bucketLen),(bucketRoles 2,.constant 1)]

def bucketCompute (D : ℕ) (bits labs cnt rnk : Buffer) : Stmt Scalar Buffer :=
  .seq (allocBuffer cnt (.constant D)) (.seq (allocBuffer rnk (.reg bucketLen))
    (.seq (setMany bucketSetup) (BucketScan.loop bucketRoles bits labs cnt rnk)))

def bucketComputeCost (D n : ℕ) : ℕ :=
  allocCost (.constant D) D+allocCost (.reg bucketLen) n+setManyCost bucketSetup+34*n+1

structure BucketFrame (cnt rnk : Buffer) (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,(∀ j : Fin 6,bucketRoles j≠x)→x≠allocRem→x≠allocZero→N.scalar x=M.scalar x
  array : ∀ a,a≠cnt→a≠rnk→N.array a=M.array a

theorem bucketCompute_run {n D B : ℕ} (bits labs cnt rnk : Buffer)
    (hcb : cnt≠bits) (hcl : cnt≠labs) (hrb : rnk≠bits) (hrl : rnk≠labs) (hcr : cnt≠rnk)
    (active : Fin n→Bool) (label : Fin n→Fin D)
    (M : Registers Scalar Buffer) (hM : BoundedLanguage.Bounded B M) (hn : M.scalar bucketLen=n) (ho : M.scalar one=1)
    (hD : D≤B) (hBits : ArraySpec (fun i => (active i).toNat) (M.array bits))
    (hLabs : ArraySpec (fun i => (label i).val) (M.array labs)) :
    ∃ N u,u≤bucketComputeCost D n ∧ Run B (bucketCompute D bits labs cnt rnk) M N u ∧ BoundedLanguage.Bounded B N ∧
      BucketFrame cnt rnk M N ∧ ArraySpec (bucketPrefix active label n) (N.array cnt) ∧
      (N.array rnk).length=n ∧ ∀ i : Fin n,active i=true→(N.array rnk)[i.val]?.getD 0=bucketPrefix active label i.val (label i) := by
  obtain ⟨V,t,ht,hV,hVb,hVF,hVC⟩ := allocBuffer_run cnt (.constant D) B D M hM hD rfl ho
  have hVn : V.scalar bucketLen=n := (hVF.scalar _ (by decide) (by decide)).trans hn
  have hVo : V.scalar one=1 := (hVF.scalar _ (by decide) (by decide)).trans ho
  obtain ⟨W,v,hv,hW,hWb,hWF,hWR⟩ := allocBuffer_run rnk (.reg bucketLen) B n V hVb (hVb.scalar _) hVn hVo
  have hWn : W.scalar bucketLen=n := (hWF.scalar _ (by decide) (by decide)).trans hVn
  have hWC : W.array cnt=List.replicate D 0 := (hWF.array _ hcr).trans hVC
  have hWA (a : Buffer) (h1 : a≠cnt) (h2 : a≠rnk) : W.array a=M.array a :=
    (hWF.array a h2).trans (hVF.array a h1)
  have hnB : n≤B := hWn ▸ hWb.scalar bucketLen
  have h1B : 1≤B := ho ▸ hM.scalar one
  let X := setManyState bucketSetup W
  have hG : setManyGood B bucketSetup W := by
    change 0≤B ∧ (W.setScalar (bucketRoles 0) 0).scalar bucketLen≤B ∧ 1≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : bucketLen≠bucketRoles 0)]
    exact ⟨Nat.zero_le _,hWb.scalar _,h1B,trivial⟩
  have hX : Run B (setMany bucketSetup) W X (setManyCost bucketSetup) := setMany_run _ _ _ hG
  have hXb := hX.bounded hWb
  have hXI : X.scalar (bucketRoles 0)=0 := by
    simp (disch := decide) only [X,bucketSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same]
  have hXR : X.scalar (bucketRoles 1)=n := by
    simp (disch := decide) only [X,bucketSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hWn]
  have hXO : X.scalar (bucketRoles 2)=1 := by simp [X,bucketSetup,setManyState,Expr.eval]
  have hXD : BucketScan.Data bucketRoles bits labs cnt rnk active label X B 0 := by
    refine ⟨hXb,?_,?_,?_,?_,by intro i hi; omega,hXO⟩
    · change ArraySpec _ (W.array bits)
      rw [hWA _ hcb.symm hrb.symm]
      exact hBits
    · change ArraySpec _ (W.array labs)
      rw [hWA _ hcl.symm hrl.symm]
      exact hLabs
    · change ArraySpec _ (W.array cnt)
      rw [hWC]
      simpa only [show bucketPrefix active label 0=(fun _ : Fin D => 0) from by funext i; simp [bucketPrefix]] using ArraySpec.replicate D 0
    · change (W.array rnk).length=n
      rw [hWR,List.length_replicate]
  obtain ⟨N,u,hu,hN,hND⟩ := BucketScan.loop_run bucketRoles bits labs cnt rnk hcb hcl hrb hrl hcr active label X B hXI hXR hXD
  refine ⟨N,t+(v+(setManyCost bucketSetup+u)),by unfold bucketComputeCost; omega,Run.seq hV (Run.seq hW (Run.seq hX hN)),
    hND.bounded,?_,hND.countData,hND.rankLength,fun i => hND.rankPrefix i i.isLt⟩
  refine ⟨?_,?_⟩
  · intro x hx h1 h2
    have hNo : ¬(BucketScan.loop bucketRoles bits labs cnt rnk).writesScalar x := by
      simp [BucketScan.loop,BoundedLanguage.Expression.forRange,rangeBody,BucketScan.step,BucketScan.enabledStep,Stmt.writesScalar,
        hx 0,hx 1,hx 3,hx 4,hx 5]
    have hSet : ¬(setMany bucketSetup).writesScalar x := by
      rw [setMany_writesScalar]
      rintro ⟨e,he⟩
      simp only [bucketSetup,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
      rcases he with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
      · exact hx 0 he.symm
      · exact hx 1 he.symm
      · exact hx 2 he.symm
    exact (hN.scalar_preserved x hNo).trans ((hX.scalar_preserved x hSet).trans ((hWF.scalar x h1 h2).trans (hVF.scalar x h1 h2)))
  · intro a h1 h2
    have hNo : ¬(BucketScan.loop bucketRoles bits labs cnt rnk).writesArray a := by
      simp [BucketScan.loop,BoundedLanguage.Expression.forRange,rangeBody,BucketScan.step,BucketScan.enabledStep,Stmt.writesArray,h1.symm,h2.symm]
    exact (hN.array_preserved a hNo).trans (hWA a h1 h2)

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
