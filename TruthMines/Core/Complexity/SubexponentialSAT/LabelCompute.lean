module

public import TruthMines.Core.Complexity.SubexponentialSAT.BitmapCompute

/-! Materialize the actual packed incidence colors and node/group
labels in bounded buffers using the verified expression evaluators. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression GroupLabel

def labelIdx : Scalar := 198
def labelRem : Scalar := 199
def labelGroupBuffer : Buffer := 36
def groupActiveBuffer : Buffer := 37
def incidenceCountTable : Buffer := 38

def incidenceLabelRoles : LabelExpression.Roles Scalar :=
  ⟨labelIdx,literalCount,variableCount,factorCount⟩

def labelSetup (len : Expr Scalar Buffer) : List (Scalar×Expr Scalar Buffer) :=
  [(labelRem,len),(labelIdx,.constant 0)]

def labelPrep (dst : Buffer) (len : Expr Scalar Buffer) : Stmt Scalar Buffer :=
  .seq (allocBuffer dst len) (setMany (labelSetup len))

def labelPrepCost (len : Expr Scalar Buffer) (n : ℕ) : ℕ :=
  allocCost len n+setManyCost (labelSetup len)

structure LabelFrame (dst : Buffer) (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,x≠allocRem→x≠allocZero→x≠labelIdx→x≠labelRem→N.scalar x=M.scalar x
  array : ∀ a,a≠dst→N.array a=M.array a

theorem labelPrep_run (dst : Buffer) (len : Expr Scalar Buffer) (B n : ℕ) (M : Registers Scalar Buffer)
    (h : BoundedLanguage.Bounded B M) (ho : M.scalar one=1) (hGood : len.Good B M) (hVal : len.eval M=n)
    (hRecalc : ∀ V : Registers Scalar Buffer,BoundedLanguage.Bounded B V→
      AllocFrame dst M V→len.Good B V ∧ len.eval V=n) :
    ∃ N u,u≤labelPrepCost len n ∧ Run B (labelPrep dst len) M N u ∧ BoundedLanguage.Bounded B N ∧
      LabelFrame dst M N ∧ N.scalar labelIdx=0 ∧ N.scalar labelRem=n ∧ (N.array dst).length=n := by
  obtain ⟨V,t,ht,hV,hVb,hVF,hVA⟩ := allocBuffer_run dst len B n M h hGood hVal ho
  obtain ⟨hVG,hVV⟩ := hRecalc V hVb hVF
  let N := (V.setScalar labelRem n).setScalar labelIdx 0
  have hG : setManyGood B (labelSetup len) V := ⟨hVG,Nat.zero_le _,trivial⟩
  have hN : Run B (setMany (labelSetup len)) V N (setManyCost (labelSetup len)) := by
    simpa only [N,labelSetup,setManyState,Expr.eval,hVV] using setMany_run _ _ _ hG
  refine ⟨N,t+setManyCost (labelSetup len),by unfold labelPrepCost; omega,Run.seq hV hN,hN.bounded hVb,?_,
    by simp [N],by simp [N,Registers.scalar_set_ne _ (by decide : labelRem≠labelIdx)],by simp [N,hVA]⟩
  refine ⟨?_,fun a ha => hVF.array a ha⟩
  intro x h1 h2 h3 h4
  exact (Registers.scalar_set_ne _ h3 _).trans ((Registers.scalar_set_ne _ h4 _).trans (hVF.scalar x h1 h2))

def incidenceLabelsCompute (Q g : ℕ) : Stmt Scalar Buffer :=
  .seq (labelPrep labels (.reg slotCount)) (fillRange labelIdx labelRem one labels
    (LabelExpression.pack incidenceLabelRoles varColors factorColors g Q))

def incidenceLabelsCost (Q g n : ℕ) : ℕ :=
  labelPrepCost (.reg slotCount) n+((LabelExpression.pack incidenceLabelRoles varColors factorColors g Q).slots+11)*n+1

theorem incidenceLabelsCompute_run {d k Q g B : ℕ} (hd : 0<d) (hg : 0<g)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (M : Registers Scalar Buffer) (h : BoundedLanguage.Bounded B M) (ho : M.scalar one=1)
    (hl : M.scalar literalCount=2*d) (hv : M.scalar variableCount=d) (hf : M.scalar factorCount=(clauseBase (2*d))^k)
    (hn : M.scalar slotCount=(clauseBase (2*d))^k*(2*d))
    (hV : ArraySpec (tableAt hd vs) (M.array varColors))
    (hE : ArraySpec (tableAt (show 0<(clauseBase (2*d))^k by unfold clauseBase; positivity) es) (M.array factorColors))
    (hB : (g*g)^Q≤B) (hG : g*g≤B) (hQ : Q≤B) (hTwo : 2≤B) :
    ∃ N u,u≤ incidenceLabelsCost Q g ((clauseBase (2*d))^k*(2*d)) ∧ Run B (incidenceLabelsCompute Q g) M N u ∧
      BoundedLanguage.Bounded B N ∧ LabelFrame labels M N ∧ ArraySpec (fun i => (rectLabel hd hg vs es i).val) (N.array labels) := by
  obtain ⟨V,t,ht,hVRun,hVb,hVF,hVI,hVR,hVL⟩ := labelPrep_run labels (.reg slotCount) B _ M h ho (h.scalar _) hn
    (fun V hb hf => ⟨hb.scalar _,(hf.scalar slotCount (by decide) (by decide)).trans hn⟩)
  have hVD : LabelExpression.Data hd incidenceLabelRoles varColors factorColors vs es V B
      ⟨0,Nat.mul_pos (pow_pos (by unfold clauseBase; omega) _) (by omega)⟩ := by
    refine ⟨hVb,?_,?_,hVI,?_,?_,?_⟩
    · rw [hVF.array _ (by decide)]; exact hV
    · rw [hVF.array _ (by decide)]; exact hE
    · exact (hVF.scalar _ (by decide) (by decide) (by decide) (by decide)).trans hl
    · exact (hVF.scalar _ (by decide) (by decide) (by decide) (by decide)).trans hv
    · exact (hVF.scalar _ (by decide) (by decide) (by decide) (by decide)).trans hf
  obtain ⟨N,u,hu,hN,hNb,hNF,hNA⟩ := LabelExpression.fill_run hd hg incidenceLabelRoles varColors factorColors labels
    (by decide) (by decide) labelRem one (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) vs es V B hVD hB hG hQ hTwo hVR
    ((hVF.scalar _ (by decide) (by decide) (by decide) (by decide)).trans ho) hVL
  exact ⟨N,t+u,by unfold incidenceLabelsCost; omega,Run.seq hVRun hN,hNb,
    ⟨fun x h1 h2 h3 h4 => (hNF.scalar x h3 h4).trans (hVF.scalar x h1 h2 h3 h4),
      fun a ha => (hNF.array a ha).trans (hVF.array a ha)⟩,hNA⟩

def groupLenExpr (Q : ℕ) : Expr Scalar Buffer := .binary .mul (.constant Q) (.reg variableCount)

def groupLabelsCompute (Q g : ℕ) : Stmt Scalar Buffer :=
  .seq (labelPrep labelGroupBuffer (groupLenExpr Q)) (fillRange labelIdx labelRem one labelGroupBuffer
    (GroupLabel.expr labelIdx variableCount varColors g))

def groupLabelsCost (Q g d : ℕ) : ℕ :=
  labelPrepCost (groupLenExpr Q) (Q*d)+((GroupLabel.expr labelIdx variableCount varColors g).slots+11)*(Q*d)+1

theorem groupLabelsCompute_run {d Q g B : ℕ} (hd : 0<d) (hg : 0<g) (vs : Fin d→Fin Q→Fin g)
    (M : Registers Scalar Buffer) (h : BoundedLanguage.Bounded B M) (ho : M.scalar one=1)
    (hv : M.scalar variableCount=d) (hV : ArraySpec (tableAt hd vs) (M.array varColors))
    (hQ : Q≤B) (hQB : Q*d≤B) (hgB : g≤B) (hQgB : Q*g≤B) :
    ∃ N u,u≤groupLabelsCost Q g d ∧ Run B (groupLabelsCompute Q g) M N u ∧
      BoundedLanguage.Bounded B N ∧ LabelFrame labelGroupBuffer M N ∧
      ArraySpec (fun i => (groupCode hd vs i).val) (N.array labelGroupBuffer) := by
  have hCalc (V : Registers Scalar Buffer) (hb : BoundedLanguage.Bounded B V) (hv' : V.scalar variableCount=d) :
      (groupLenExpr Q).Good B V ∧ (groupLenExpr Q).eval V=Q*d := by
    have he : (groupLenExpr Q).eval V=Q*d := by simp [groupLenExpr,Expr.eval,Op.eval,hv']
    exact ⟨⟨hQ,hb.scalar _,by change (groupLenExpr Q).eval V≤B; rw [he]; exact hQB⟩,he⟩
  obtain ⟨V,t,ht,hVRun,hVb,hVF,hVI,hVR,hVL⟩ := labelPrep_run labelGroupBuffer (groupLenExpr Q) B (Q*d) M h ho (hCalc M h hv).1 (hCalc M h hv).2
    (fun V hb hf => hCalc V hb ((hf.scalar variableCount (by decide) (by decide)).trans hv))
  have hVS : V.scalar variableCount=d := (hVF.scalar _ (by decide) (by decide) (by decide) (by decide)).trans hv
  have hVT : ArraySpec (tableAt hd vs) (V.array varColors) := by rw [hVF.array _ (by decide)]; exact hV
  let f := fun i => (groupCode hd vs i).val
  let term := GroupLabel.expr labelIdx variableCount varColors g
  have hTerm : ∀ i : Fin (Q*d),∀ W : Registers Scalar Buffer,
      BoundedLanguage.Bounded B W→FillFrame labelIdx labelRem labelGroupBuffer V W→W.scalar labelIdx=i.val→
      W.scalar labelRem=Q*d-i.val→FilledPrefix f i.val (W.array labelGroupBuffer)→term.Good B W ∧ term.eval W=f i := by
    intro i W hb hf hI _ _
    exact GroupLabel.expr_eval hd hg vs labelIdx variableCount varColors W i B hb hI
      ((hf.scalar _ (by decide) (by decide)).trans hVS) (by rw [hf.array _ (by decide)]; exact hVT) hgB hQgB
  obtain ⟨N,u,hu,hN,hNb,hNF,hNA⟩ := fillRange_run labelIdx labelRem one labelGroupBuffer
    (by decide) (by decide) (by decide) term B f V hVb hVI hVR
    ((hVF.scalar _ (by decide) (by decide) (by decide) (by decide)).trans ho) hVL hTerm
  refine ⟨N,t+u,?_,Run.seq hVRun hN,hNb,?_,hNA⟩
  · unfold groupLabelsCost; dsimp only [term] at hu; omega
  · exact ⟨fun x h1 h2 h3 h4 => (hNF.scalar x h3 h4).trans (hVF.scalar x h1 h2 h3 h4),
      fun a ha => (hNF.array a ha).trans (hVF.array a ha)⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
