module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleBucketAt

/-! The complete native color/rank data of one seed candidate.
The physical rank arrays are consistent with the exact incidence layout
and each node's actual group-variable ordering. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression LabelExpression GroupLabel

structure ScheduleBounds (d k Q s B : ℕ) : Prop where
  positiveQ : 0<Q
  boundQ : Q≤B
  boundS : s≤B
  boundG : 2^s≤B
  boundPair : 2^s*2^s≤B
  boundD : (2^s*2^s)^Q≤B
  boundTwo : 2≤B
  boundVars : Q*d≤B
  boundFactors : Q*(clauseBase (2*d))^k≤B
  boundGroup : Q*2^s≤B
  boundProduct : Q*d*2^s≤B

structure ScheduleSource {d k : ℕ} (G : ClauseFamily (Fin d×Bool)) (Q s dv de b B : ℕ)
    (M : Registers Scalar Buffer) : Prop where
  widths : WidthPairData Q s d ((clauseBase (2*d))^k) dv de B M
  one' : M.scalar one=1
  literals : M.scalar literalCount=2*d
  span : M.scalar slotCount=(clauseBase (2*d))^k*(2*d)
  count : M.scalar incidenceCount=Fintype.card (LiteralIndex G)
  copies' : M.scalar copies=b
  family' : FamilyBits k (indexedFamily G) (M.array family)
  active : ArraySpec (fun j => (rectActive (k:=k) G j).toNat) (M.array bitmap)

theorem ScheduleSource.reframeAux {d k Q s dv de b B : ℕ} {G : ClauseFamily (Fin d×Bool)}
    {M N : Registers Scalar Buffer} {as : List Buffer} (h : ScheduleSource (k:=k) G Q s dv de b B M)
    (hb : BoundedLanguage.Bounded B N) (hf : AuxFrame as M N) (hF : family∉as) (hA : bitmap∉as) :
    ScheduleSource (k:=k) G Q s dv de b B N :=
  ⟨h.widths.reframeAux hb hf,(hf.scalar _ (by decide)).trans h.one',(hf.scalar _ (by decide)).trans h.literals,
    (hf.scalar _ (by decide)).trans h.span,(hf.scalar _ (by decide)).trans h.count,(hf.scalar _ (by decide)).trans h.copies',
    by rw [hf.array family hF]; exact h.family',by rw [hf.array bitmap hA]; exact h.active⟩

structure ScheduleTables {d k Q g : ℕ} (hd : 0<d) (hg : 0<g) (G : ClauseFamily (Fin d×Bool))
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (M : Registers Scalar Buffer) : Prop where
  vTable : ArraySpec (tableAt hd vs) (M.array varColors)
  eTable : ArraySpec (tableAt (show 0<(clauseBase (2*d))^k by unfold clauseBase; positivity) es) (M.array factorColors)
  label : ArraySpec (fun j => (rectLabel hd hg vs es j).val) (M.array labels)
  incidenceCounts : ArraySpec (bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d))) (M.array incidenceCountTable)
  rankLength : (M.array ranks).length=(clauseBase (2*d))^k*(2*d)
  rankValue : ∀ j : Fin ((clauseBase (2*d))^k*(2*d)),rectActive (k:=k) G j=true →
    (M.array ranks)[j.val]?.getD 0=bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) j.val (rectLabel hd hg vs es j)
  groupRanks' : ArraySpec (groupRankAt hd vs) (M.array groupRanks)
  groupCounts : ArraySpec (bucketPrefix (fun _ : Fin (Q*d) => true) (groupCode hd vs) (Q*d)) (M.array groupCountTable)

def tablesWritten : List Buffer :=
  [varColors,factorColors,labels,incidenceCountTable,ranks,labelGroupBuffer,groupActiveBuffer,groupCountTable,groupRanks]

def tablesCompute (Q s : ℕ) : Stmt Scalar Buffer :=
  let g := 2^s
  .seq (colorPairCompute Q s) (.seq (incidenceLabelsCompute Q g)
    (.seq (bucketAt (.reg slotCount) ((g*g)^Q) bitmap labels incidenceCountTable ranks)
      (.seq (groupLabelsCompute Q g) (.seq (groupActiveCompute Q)
        (bucketAt (groupLenExpr Q) (Q*g) groupActiveBuffer labelGroupBuffer groupCountTable groupRanks)))))

def tablesComputeCost (Q s d k dv de : ℕ) : ℕ :=
  let g := 2^s
  let f := (clauseBase (2*d))^k
  let n := f*(2*d)
  colorPairCost Q s dv de d f+incidenceLabelsCost Q g n+
    bucketAtCost (.reg slotCount) ((g*g)^Q) n+groupLabelsCost Q g d+groupActiveCost Q d+
    bucketAtCost (groupLenExpr Q) (Q*g) (Q*d)

theorem tablesCompute_run {d k Q s dv de b B : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool))
    (M : Registers Scalar Buffer) (h : ScheduleSource (k:=k) G Q s dv de b B M) (hB : ScheduleBounds d k Q s B)
    (xs : List ℕ) (hx : M.array seedBuffer=xs) (hL : xs.length=seedPairLength Q s dv de) (hV : radixValid 2 xs) :
    let z := readSeedPair Q s dv de xs
    let vs := fun i => explicitColorSchedule z.1 (nativeCode d dv h.widths.vbound.le i)
    let es := fun i => explicitColorSchedule z.2 (nativeCode ((clauseBase (2*d))^k) de h.widths.ebound.le i)
    ∃ N u,u≤tablesComputeCost Q s d k dv de ∧ Run B (tablesCompute Q s) M N u ∧
      ScheduleSource (k:=k) G Q s dv de b B N ∧ AuxFrame tablesWritten M N ∧
      ScheduleTables hd (show 0<2^s by positivity) G vs es N := by
  let g := 2^s
  let f := (clauseBase (2*d))^k
  let z := readSeedPair Q s dv de xs
  let vs := fun i => explicitColorSchedule z.1 (nativeCode d dv h.widths.vbound.le i)
  let es := fun i => explicitColorSchedule z.2 (nativeCode f de h.widths.ebound.le i)
  have hg : 0<g := by dsimp [g]; positivity
  have hf : 0<f := by dsimp [f]; unfold clauseBase; positivity
  obtain ⟨V,t,ht,hVRun,hVb,hVF,hVV,hVE⟩ := colorPairCompute_run hd hf M h.widths xs hx hL hV h.one'
    hB.positiveQ hB.boundQ hB.boundS hB.boundG hB.boundTwo hB.boundVars hB.boundFactors
  have hVFrame := AuxFrame.ofColorPair hVF
  have hVD := h.reframeAux hVb hVFrame (by decide) (by decide)
  obtain ⟨W,u,hu,hW,hWb,hWF,hWL⟩ := incidenceLabelsCompute_run hd hg vs es V hVb hVD.one' hVD.literals
    hVD.widths.variables' hVD.widths.factors hVD.span hVV hVE hB.boundD hB.boundPair hB.boundQ hB.boundTwo
  have hWFrame := hVFrame.trans (AuxFrame.ofLabel hWF)
  have hWD := h.reframeAux hWb hWFrame (by decide) (by decide)
  obtain ⟨X,v,hv,hX,hXb,hXF,hXC,hXR,hXV⟩ := bucketAt_run (.reg slotCount) bitmap labels incidenceCountTable ranks
    (by decide) (by decide) (by decide) (by decide) (by decide) (rectActive (k:=k) G) (rectLabel hd hg vs es)
    W hWb (hWb.scalar _) hWD.span hWD.one' hB.boundD hWD.active hWL
  have hXFrame := hWFrame.trans hXF
  have hXD := h.reframeAux hXb hXFrame (by decide) (by decide)
  have hXVT : ArraySpec (tableAt hd vs) (X.array varColors) := by rw [hXF.array _ (by decide),hWF.array _ (by decide)]; exact hVV
  obtain ⟨Y,a,ha,hY,hYb,hYF,hYL⟩ := groupLabelsCompute_run hd hg vs X hXb hXD.one' hXD.widths.variables' hXVT
    hB.boundQ hB.boundVars hB.boundG hB.boundGroup
  have hYFrame := hXFrame.trans (AuxFrame.ofLabel hYF)
  have hYD := h.reframeAux hYb hYFrame (by decide) (by decide)
  obtain ⟨Z,c,hc,hZ,hZb,hZF,hZA⟩ := groupActiveCompute_run (Q:=Q) Y hYb hYD.widths.variables' hYD.one' hB.boundQ hB.boundVars
  have hZFrame := hYFrame.trans hZF
  have hZD := h.reframeAux hZb hZFrame (by decide) (by decide)
  have hZL : ArraySpec (fun i => (groupCode hd vs i).val) (Z.array labelGroupBuffer) := by rw [hZF.array _ (by decide)]; exact hYL
  have hLen := groupLength_eval Z hZb hZD.widths.variables' hB.boundQ hB.boundVars
  obtain ⟨N,w,hw,hN,hNb,hNF,hNC,hNR,hNV⟩ := bucketAt_run (groupLenExpr Q) groupActiveBuffer labelGroupBuffer groupCountTable groupRanks
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ : Fin (Q*d) => true) (groupCode hd vs)
    Z hZb hLen.1 hLen.2 hZD.one' hB.boundGroup hZA hZL
  have hFrame : AuxFrame tablesWritten M N := hZFrame.trans hNF
  have hBack (a : Buffer) (h1 : a∉[groupCountTable,groupRanks]) (h2 : a≠groupActiveBuffer) (h3 : a≠labelGroupBuffer) :
      N.array a=X.array a := by
    rw [hNF.array a h1,hZF.array a (by simpa using h2),hYF.array a h3]
  refine ⟨N,t+(u+(v+(a+(c+w)))),?_,Run.seq hVRun (Run.seq hW (Run.seq hX (Run.seq hY (Run.seq hZ hN)))),
    h.reframeAux hNb hFrame (by decide) (by decide),hFrame,?_⟩
  · unfold tablesComputeCost
    dsimp only [g,f] at ht hu hv ha hc hw ⊢
    omega
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,hNC⟩
    · rw [hBack varColors (by decide) (by decide) (by decide)]; exact hXVT
    · rw [hBack factorColors (by decide) (by decide) (by decide),hXF.array _ (by decide),hWF.array _ (by decide)]; exact hVE
    · rw [hBack labels (by decide) (by decide) (by decide),hXF.array _ (by decide)]; exact hWL
    · rw [hBack incidenceCountTable (by decide) (by decide) (by decide)]; exact hXC
    · rw [hBack ranks (by decide) (by decide) (by decide)]; exact hXR
    · rw [hBack ranks (by decide) (by decide) (by decide)]; exact hXV
    · exact ⟨hNR,fun i => hNV i rfl⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
