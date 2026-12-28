module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleFrame

/-! Common bucket input preparation and the actual all-active group
bitmap. Incidence counts use the genuine separately computed bitmap. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary

def bucketAt (len : Expr Scalar Buffer) (D : ℕ) (bits labs cnt rnk : Buffer) : Stmt Scalar Buffer :=
  .seq (.set bucketLen len) (bucketCompute D bits labs cnt rnk)

def bucketAtCost (len : Expr Scalar Buffer) (D n : ℕ) : ℕ :=
  len.slots+1+bucketComputeCost D n

theorem bucketAt_run {n D B : ℕ} (len : Expr Scalar Buffer) (bits labs cnt rnk : Buffer)
    (hcb : cnt≠bits) (hcl : cnt≠labs) (hrb : rnk≠bits) (hrl : rnk≠labs) (hcr : cnt≠rnk)
    (active : Fin n→Bool) (label : Fin n→Fin D)
    (M : Registers Scalar Buffer) (hM : BoundedLanguage.Bounded B M) (hGood : len.Good B M) (hVal : len.eval M=n)
    (ho : M.scalar one=1) (hD : D≤B) (hBits : ArraySpec (fun i => (active i).toNat) (M.array bits))
    (hLabs : ArraySpec (fun i => (label i).val) (M.array labs)) :
    ∃ N u,u≤bucketAtCost len D n ∧ Run B (bucketAt len D bits labs cnt rnk) M N u ∧ BoundedLanguage.Bounded B N ∧
      AuxFrame [cnt,rnk] M N ∧ ArraySpec (bucketPrefix active label n) (N.array cnt) ∧
      (N.array rnk).length=n ∧ ∀ i : Fin n,active i=true→(N.array rnk)[i.val]?.getD 0=bucketPrefix active label i.val (label i) := by
  let V := M.setScalar bucketLen n
  have hV : Run B (.set bucketLen len) M V (len.slots+1) := by simpa only [V,hVal] using Run.set M bucketLen len hGood
  obtain ⟨N,u,hu,hN,hNb,hNF,hNC,hNR,hNV⟩ := bucketCompute_run bits labs cnt rnk hcb hcl hrb hrl hcr active label V
    (hV.bounded hM) (by simp [V]) ((Registers.scalar_set_ne _ (by decide : one≠bucketLen) _).trans ho) hD hBits hLabs
  exact ⟨N,len.slots+1+u,by unfold bucketAtCost; omega,Run.seq hV hN,hNb,
    (AuxFrame.set _ (by decide : ¬prepStable bucketLen)).trans (AuxFrame.ofBucket hNF),hNC,hNR,hNV⟩

def groupActiveCompute (Q : ℕ) : Stmt Scalar Buffer :=
  .seq (labelPrep groupActiveBuffer (groupLenExpr Q)) (fillRange labelIdx labelRem one groupActiveBuffer (.constant 1))

def groupActiveCost (Q d : ℕ) : ℕ := labelPrepCost (groupLenExpr Q) (Q*d)+12*(Q*d)+1

theorem groupLength_eval {Q d B : ℕ} (M : Registers Scalar Buffer) (h : BoundedLanguage.Bounded B M)
    (hv : M.scalar variableCount=d) (hQ : Q≤B) (hQd : Q*d≤B) :
    (groupLenExpr Q).Good B M ∧ (groupLenExpr Q).eval M=Q*d := by
  have he : (groupLenExpr Q).eval M=Q*d := by simp [groupLenExpr,Expr.eval,Op.eval,hv]
  exact ⟨⟨hQ,h.scalar _,by change (groupLenExpr Q).eval M≤B; rw [he]; exact hQd⟩,he⟩

theorem groupActiveCompute_run {Q d B : ℕ} (M : Registers Scalar Buffer) (h : BoundedLanguage.Bounded B M)
    (hv : M.scalar variableCount=d) (ho : M.scalar one=1) (hQ : Q≤B) (hQd : Q*d≤B) :
    ∃ N u,u≤groupActiveCost Q d ∧ Run B (groupActiveCompute Q) M N u ∧ BoundedLanguage.Bounded B N ∧
      AuxFrame [groupActiveBuffer] M N ∧ ArraySpec (fun _ : Fin (Q*d) => true.toNat) (N.array groupActiveBuffer) := by
  have hG := groupLength_eval M h hv hQ hQd
  obtain ⟨V,t,ht,hV,hVb,hVF,hVI,hVR,hVL⟩ := labelPrep_run groupActiveBuffer (groupLenExpr Q) B (Q*d) M h ho hG.1 hG.2
    (fun V hb hf => groupLength_eval V hb ((hf.scalar _ (by decide) (by decide)).trans hv) hQ hQd)
  have hOne : 1≤B := ho ▸ h.scalar one
  obtain ⟨N,u,hu,hN,hNb,hNF,hNA⟩ := fillRange_run labelIdx labelRem one groupActiveBuffer (by decide) (by decide) (by decide)
    (.constant 1) B (fun _ : Fin (Q*d) => true.toNat) V hVb hVI hVR
    ((hVF.scalar _ (by decide) (by decide) (by decide) (by decide)).trans ho) hVL (fun _ _ _ _ _ _ _ => ⟨hOne,rfl⟩)
  refine ⟨N,t+u,?_,Run.seq hV hN,hNb,?_,hNA⟩
  · unfold groupActiveCost
    change u≤(1+11)*(Q*d)+1 at hu
    omega
  · exact AuxFrame.ofLabel ⟨fun x h1 h2 h3 h4 => (hNF.scalar x h3 h4).trans (hVF.scalar x h1 h2 h3 h4),
      fun a ha => (hNF.array a ha).trans (hVF.array a ha)⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
