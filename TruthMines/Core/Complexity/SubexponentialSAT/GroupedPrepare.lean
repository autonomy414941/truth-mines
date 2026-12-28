module

public import TruthMines.Core.Complexity.SubexponentialSAT.GroupedSetup

/-! Prepare the complete native separated-count leaf: actual runtime
sizes, logarithmic seed widths, an accepted color placement, genuine
rank tables, and fixed local coefficients. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression GroupLabel
open scoped Classical

structure GroupedBounds (d k Q s R c m B : ℕ) : Prop where
  sizes : SizeSetupBounds Q (2^s) R c d m B
  schedule : ScheduleBounds d k Q s B
  widthV : 2*(d+1)≤B
  widthE : 2*((clauseBase (2*d))^k+1)≤B
  seedLength : Q*(s*(2*(d+1)))+Q*(s*(2*((clauseBase (2*d))^k+1)))≤B
  coefficient : fixedLoadsBound (coefficientPayload Q (2^s) R (by positivity))≤B
  table : ((Q*((2^s*2^s)^Q))*((2^s*2^s)^Q))*(2*R+1)≤B
  Rbound : 2*R+1≤B
  measurement : 2*(2*((2^s*2^s)^Q)+1)≤B
  copies : 2^s*copyBudget Q (2^s) m≤B
  modes : (exceptionalModes (Fin (2^s)) Q R).card≤B
  word : measureWordSize (2^s) Q (copyBudget Q (2^s) m) R≤B
  jets : Q*interpolationOrder Q R m≤B
  scale : localScale (α:=Fin (2^s)) (Q:=Q) R≤B
  prime : (c*(d+1)+1)^2≤B

noncomputable def groupedPrepare (Q s R c : ℕ) : Stmt Scalar Buffer :=
  let g := 2^s
  .seq (setMany (groupedSetup Q g R c)) (.seq (widthPairCompute Q s)
    (.seq (scheduleSearch Q s) (coefficientCompute Q g R (by positivity))))

noncomputable def groupedPrepareCost (Q s R c d k dv de : ℕ) : ℕ :=
  setManyCost (groupedSetup Q (2^s) R c)+widthPairCost Q s d ((clauseBase (2*d))^k)+scheduleSearchCost Q s d k dv de+
    fixedLoadsCost (coefficientPayload Q (2^s) R (by positivity))

theorem groupedPrepare_run {d k Q s R c B kv ke : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k)
    (hv : ∀ v,(univ.filter fun i : LiteralIndex G => (familyIncidences G).variableOf i=v).card≤kv)
    (he : ∀ e,(univ.filter fun i : LiteralIndex G => (familyIncidences G).clauseOf i=e).card≤ke)
    (hM : (kv+ke+1)*((2^s*2^s)^Q)^2≤Fintype.card (LiteralIndex G))
    (hN : (kv+ke+1)*Q*(2^s)^2≤d)
    (M : Registers Scalar Buffer) (h : BitmapSource (k:=k) G B M)
    (hB : GroupedBounds d k Q s R c (Fintype.card (LiteralIndex G)) B) :
    let b := copyBudget Q (2^s) (Fintype.card (LiteralIndex G))
    let J := interpolationOrder Q R (Fintype.card (LiteralIndex G))
    ∃ N u dv de,u≤groupedPrepareCost Q s R c d k dv de ∧ Run B (groupedPrepare Q s R c) M N u ∧
      2^dv≤2*(d+1) ∧ 2^de≤2*((clauseBase (2*d))^k+1) ∧ N.scalar primeLimit=c*(d+1) ∧
      ∃ C : Context d k Q (2^s) b,C.G=G ∧ RawLeafData C R J B N ∧
        ∀ t : Fin Q,∀ a : Fin (2^s),Fintype.card (GroupVariables (fun v => C.L.varSchedule v t) a)*2^s≤2*d := by
  let g := 2^s
  let m := Fintype.card (LiteralIndex G)
  let b := copyBudget Q g m
  let J := interpolationOrder Q R m
  have hg : 0<g := by dsimp [g]; positivity
  obtain ⟨V,hV,hVD⟩ := groupedSetup_run (Q:=Q) (g:=g) (R:=R) (c:=c) M h hB.sizes
  obtain ⟨W,t,dv,de,ht,hW,hWD,hWF⟩ := widthPairCompute_run Q s d ((clauseBase (2*d))^k) B V hVD.bitmapData.leaf.bounded
    hVD.bitmapData.leaf.variables' hVD.bitmapData.leaf.factors hB.widthV hB.widthE hB.schedule.positiveQ hB.schedule.boundS
    hB.schedule.boundQ hB.seedLength
  have hWS : ScheduleSource (k:=k) G Q s dv de b B W := by
    refine ⟨hWD,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (hWF.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hVD.bitmapData.leaf.one'
    · exact (hWF.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hVD.bitmapData.leaf.literals
    · exact (hWF.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hVD.bitmapData.leaf.span
    · exact (hWF.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hVD.bitmapData.count
    · exact (hWF.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hVD.copies'
    · rw [hWF.array]; exact hVD.bitmapData.leaf.family'
    · rw [hWF.array]; exact hVD.bitmapData.active
  have hWJ : W.scalar polyLength=J := (hWF.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hVD.length
  have hWP : W.scalar primeLimit=c*(d+1) := (hWF.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hVD.cutoff
  have hExist : ∃ xs∈validRadixWords 2 (seedPairLength Q s dv de) (seedPairLength Q s dv de),
      goodSeed (Q:=Q) (s:=s) (b:=b) hd G hWS.widths.vbound.le hWS.widths.ebound.le xs :=
    exists_good_seed_word hd hB.schedule.positiveQ G hw hWS.widths.vbound.le hWS.widths.ebound.le hv he hM hN
  obtain ⟨X,u,hu,hX,hXD,hXF,_,vs,es,hXT,hGood⟩ := scheduleSearch_run hd G W hWS hB.schedule hExist
  have hXJ : X.scalar polyLength=J := (hXF.scalar _ (by decide) (by decide) (by decide)).trans hWJ
  have hXP : X.scalar primeLimit=c*(d+1) := (hXF.scalar _ (by decide) (by decide) (by decide)).trans hWP
  obtain ⟨N,hN,hNb,hNS,hNA,hNC⟩ := coefficientCompute_run (Q:=Q) (g:=g) (R:=R) hg X hXD.widths.bounded hB.coefficient
  have hmPos : 0<m := by
    have hp : 0<(kv+ke+1)*((g*g)^Q)^2 := by positivity
    exact hp.trans_le hM
  let ref : LiteralIndex G := Classical.choice (Fintype.card_pos_iff.mp hmPos)
  let C : Context d k Q g b := ⟨hd,hg,G,hw,vs,es,hGood.1,ref⟩
  have hRaw : RawLeafData C R J B N := by
    refine ⟨hNb,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      hNC.localMagnitude,hNC.localSign,hNC.taylorMagnitude,hNC.taylorSign,hNC.exceptionMagnitude,hNC.exceptionSign,
      hNC.modeMagnitude,hNC.modeSign,hB.schedule.boundQ,hB.schedule.boundD,hB.schedule.boundG,hB.table,hB.Rbound,
      hB.measurement,hB.copies,hB.modes,hB.word,hB.jets,hB.scale⟩
    · exact (hNS _ (by decide)).trans hXD.widths.variables'
    · exact (hNS _ (by decide)).trans hXD.literals
    · exact (hNS _ (by decide)).trans hXD.widths.factors
    · exact (hNS _ (by decide)).trans hXD.span
    · exact (hNS _ (by decide)).trans hXD.copies'
    · exact (hNS _ (by decide)).trans hXJ
    · exact (hNS _ (by decide)).trans hXD.one'
    · rw [hNA _ (by decide)]; exact hXD.family'
    · rw [hNA _ (by decide)]; exact hXD.active
    · rw [hNA _ (by decide)]; exact hXT.label
    · rw [hNA _ (by decide)]; exact hXT.rankLength
    · rw [hNA _ (by decide)]; exact hXT.rankValue
    · rw [hNA _ (by decide)]; exact hXT.vTable
    · rw [hNA _ (by decide)]; exact hXT.eTable
    · rw [hNA _ (by decide)]; exact hXT.groupRanks'
    · rw [hNA _ (by decide)]; exact hXT.groupCounts
  refine ⟨N,setManyCost (groupedSetup Q g R c)+(t+(u+fixedLoadsCost (coefficientPayload Q g R hg))),dv,de,?_,
    Run.seq hV (Run.seq hW (Run.seq hX hN)),hWD.vpow,hWD.epow,(hNS _ (by decide)).trans hXP,C,rfl,hRaw,?_⟩
  · unfold groupedPrepareCost
    dsimp only [g]
    omega
  · intro t a
    change Fintype.card (GroupVariables (fun v => vs v t) a)*g≤2*d
    rw [groupCard_eq hd hg vs t a]
    exact hGood.2 _

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
