module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceTraceDetector
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleRelation
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleForms
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Forty-eight actual middle cocycles on the central theta complex

The first eighteen components are the six theta diagonal blocks with
the three antiholomorphic area forms, the next eighteen are the six
node diagonal blocks, and the last twelve are the oriented incidences
in the six-cycle. All are actual closed, alternating matrix forms.
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice

private def ppavDetectAIndex (t:Fin 6×Fin 3):Fin 48:=⟨3*t.1.val+t.2.val,by omega⟩
private def ppavDetectBIndex (t:Fin 6×Fin 3):Fin 48:=⟨18+3*t.1.val+t.2.val,by omega⟩
private def ppavDetectEIndex (t:Fin 6×Fin 2):Fin 48:=⟨36+2*t.1.val+t.2.val,by omega⟩

private theorem ppavDetectIndex_all (i:Fin 48):
    (∃ t,ppavDetectAIndex t=i)∨(∃ t,ppavDetectBIndex t=i)∨(∃ t,ppavDetectEIndex t=i) :=
  (by decide : ∀ i:Fin 48,(∃ t,ppavDetectAIndex t=i)∨
    (∃ t,ppavDetectBIndex t=i)∨(∃ t,ppavDetectEIndex t=i)) i

private def ppavDetectFrom (t:Fin 6×Fin 2):Fin 6 :=
  if t.2=0 then t.1 else d5NodeNext t.1
private def ppavDetectTo (t:Fin 6×Fin 2):Fin 6 :=
  if t.2=0 then d5NodeNext t.1 else t.1
private def ppavDetectJ (t:Fin 6×Fin 2):Fin 3:=d5ProbeDir (ppavDetectFrom t)
private def ppavDetectK (t:Fin 6×Fin 2):Fin 3 :=
  if d5ProbeDir (ppavDetectTo t)=ppavDetectJ t+1 then ppavDetectJ t+2 else ppavDetectJ t+1

private theorem ppavDetectFrom_incident (t:Fin 6×Fin 2):
    ppavDetectFrom t=t.1∨ppavDetectFrom t=d5NodeNext t.1:=by
  unfold ppavDetectFrom;split <;> simp
private theorem ppavDetectTo_incident (t:Fin 6×Fin 2):
    ppavDetectTo t=t.1∨ppavDetectTo t=d5NodeNext t.1:=by
  unfold ppavDetectTo;split <;> simp
private theorem ppavDetectFrom_ne (t:Fin 6×Fin 2):ppavDetectFrom t≠ppavDetectTo t :=
  (by decide : ∀ t:Fin 6×Fin 2,ppavDetectFrom t≠ppavDetectTo t) t
private theorem ppavDetectAxes_ne (t:Fin 6×Fin 2):ppavDetectJ t≠d5ProbeDir (ppavDetectTo t) :=
  (by decide : ∀ t:Fin 6×Fin 2,ppavDetectJ t≠d5ProbeDir (ppavDetectTo t)) t
private theorem ppavDetectJK_ne (t:Fin 6×Fin 2):ppavDetectJ t≠ppavDetectK t :=
  (by decide : ∀ t:Fin 6×Fin 2,ppavDetectJ t≠ppavDetectK t) t
private theorem ppavDetectK_ne (t:Fin 6×Fin 2):ppavDetectK t≠d5ProbeDir (ppavDetectTo t) :=
  (by decide : ∀ t:Fin 6×Fin 2,ppavDetectK t≠d5ProbeDir (ppavDetectTo t)) t
private theorem ppavDetectOriented_inj (t u:Fin 6×Fin 2)
    (hm:ppavDetectFrom t=ppavDetectFrom u) (hn:ppavDetectTo t=ppavDetectTo u):t=u :=
  (by decide : ∀ t u:Fin 6×Fin 2,ppavDetectFrom t=ppavDetectFrom u→
    ppavDetectTo t=ppavDetectTo u→t=u) t u hm hn

private theorem ppavDetectArea_ne (p:Fin 3):p≠p+1 :=
  (by decide : ∀ p:Fin 3,p≠p+1) p
private theorem ppavDetectArea_eval (p q:Fin 3):
    ppavMidWedge q (q+1) p (p+1)=if q=p then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> norm_num [ppavMidWedge]
private theorem ppavDetectEdgeWedge_eval (t:Fin 6×Fin 2):
    ppavMidWedge (ppavDetectJ t) (ppavDetectK t) (ppavDetectJ t) (ppavDetectK t)=1 :=by
  simp [ppavMidWedge]

private def ppavDetectCombo {ι:Type} [Fintype ι] {n:ℕ}
    (coeff:ι→ℂ) (j k:ι→Fin 3) (F:ι→PV→DetectMat n) (a b:Fin 3) (v:PV):DetectMat n:=
  ∑ t, (coeff t*ppavMidWedge (j t) (k t) a b) • F t v

private theorem ppavDetectCombo_smooth {ι:Type} [Fintype ι] {n:ℕ}
    (coeff:ι→ℂ) (j k:ι→Fin 3) (F:ι→PV→DetectMat n)
    (hF:∀ t,ppavMidSmooth (F t)) (a b:Fin 3):
    ppavMidSmooth (ppavDetectCombo coeff j k F a b) := by
  intro r s
  unfold ppavDetectCombo
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact ContDiff.sum fun t _=>contDiff_const.mul (hF t r s)

private theorem ppavDetectCombo_deck {ι:Type} [Fintype ι] {n:ℕ}
    (J:LL→PV→DetectMat n) (coeff:ι→ℂ) (j k:ι→Fin 3)
    (F:ι→PV→DetectMat n) (hF:∀ t,ppavDetectDeck J (F t)) (a b:Fin 3):
    ppavDetectDeck J (ppavDetectCombo coeff j k F a b) := by
  intro L v
  unfold ppavDetectCombo
  rw [Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl;intro t _
  rw [Matrix.smul_mul,Matrix.mul_smul,hF t L v]

private theorem ppavDetectCombo_diag {ι:Type} [Fintype ι] {n:ℕ}
    (coeff:ι→ℂ) (j k:ι→Fin 3) (F:ι→PV→DetectMat n)
    (hjk:∀ t,j t≠k t) (a:Fin 3) (v:PV):
    ppavDetectCombo coeff j k F a a v=0 :=by
  unfold ppavDetectCombo
  simp [ppavMidWedge_diag _ _ _ (hjk _)]

private theorem ppavDetectCombo_anti {ι:Type} [Fintype ι] {n:ℕ}
    (coeff:ι→ℂ) (j k:ι→Fin 3) (F:ι→PV→DetectMat n)
    (hjk:∀ t,j t≠k t) (a b:Fin 3) (v:PV):
    ppavDetectCombo coeff j k F a b v= -ppavDetectCombo coeff j k F b a v :=by
  unfold ppavDetectCombo
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro t _
  rw [ppavMidWedge_anti _ _ a b (hjk t),mul_neg,neg_smul]

private theorem ppavDetectCombo_D {ι:Type} [Fintype ι] {n:ℕ}
    (coeff:ι→ℂ) (j k:ι→Fin 3) (F:ι→PV→DetectMat n)
    (hF:∀ t,ppavMidSmooth (F t)) (a b c:Fin 3) (v:PV):
    ppavRectMatrixD a (ppavDetectCombo coeff j k F b c) v=
      ∑ t,(coeff t*ppavMidWedge (j t) (k t) b c) • ppavRectMatrixD a (F t) v :=by
  ext r s
  change d5RectD a (fun v=>(∑ t,(coeff t*ppavMidWedge (j t) (k t) b c) • F t v) r s) v=_
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [d5RectD_sum Finset.univ a (fun t w=>coeff t*ppavMidWedge (j t) (k t) b c*F t w r s) (fun t _=>(differentiableAt_const _).mul
    ((hF t r s).differentiable (by simp) v))]
  apply Finset.sum_congr rfl;intro t _
  rw [d5RectD_mul a (differentiableAt_const _) ((hF t r s).differentiable (by simp) v)]
  simp [d5RectD,ppavRectMatrixD]

private theorem ppavDetectCombo_closed {ι:Type} [Fintype ι] {n:ℕ}
    (coeff:ι→ℂ) (j k:ι→Fin 3) (F:ι→PV→DetectMat n)
    (hF:∀ t,ppavMidSmooth (F t)) (hjk:∀ t,j t≠k t)
    (hD:∀ t a v,a≠j t→a≠k t→ppavRectMatrixD a (F t) v=0) (a b c:Fin 3) (v:PV):
    ppavRectMatrixD a (ppavDetectCombo coeff j k F b c) v-
      ppavRectMatrixD b (ppavDetectCombo coeff j k F a c) v+
      ppavRectMatrixD c (ppavDetectCombo coeff j k F a b) v=0 :=by
  rw [ppavDetectCombo_D _ _ _ _ hF,ppavDetectCombo_D _ _ _ _ hF,
    ppavDetectCombo_D _ _ _ _ hF,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero;intro t _
  have h:=ppavMidWedge_closed (j t) (k t) (hjk t) (F t) (hF t) (hD t) a b c v
  rw [ppavMidD_smul _ _ (hF t),ppavMidD_smul _ _ (hF t),ppavMidD_smul _ _ (hF t)] at h
  rw [mul_smul,mul_smul,mul_smul,←smul_sub,←smul_add,h,smul_zero]

private theorem ppavDetectCombo_trace {ι:Type} [Fintype ι] {n:ℕ}
    (coeff:ι→ℂ) (j k:ι→Fin 3) (F:ι→PV→DetectMat n) (a b:Fin 3) (v:PV) (V:DetectMat n):
    Matrix.trace (V*ppavDetectCombo coeff j k F a b v)=
      ∑ t,(coeff t*ppavMidWedge (j t) (k t) a b)*Matrix.trace (V*F t v) :=by
  unfold ppavDetectCombo
  rw [Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl;intro t _
  rw [Matrix.mul_smul,Matrix.trace_smul]
  rfl

private def ppavDetectADiag (c:Fin 48→ℂ):Fin 3→Fin 3→PV→DetectMat 10:=
  ppavDetectCombo (fun t:Fin 6×Fin 3=>c (ppavDetectAIndex t)) Prod.snd (fun t=>t.2+1)
    (fun t _=>ppavIncidenceAProjector t.1)

private def ppavDetectBDiag (c:Fin 48→ℂ):Fin 3→Fin 3→PV→DetectMat 6:=
  ppavDetectCombo (fun t:Fin 6×Fin 3=>c (ppavDetectBIndex t)) Prod.snd (fun t=>t.2+1)
    (fun t _=>ppavIncidenceBProjector t.1)

private def ppavDetectAEdges (c:Fin 48→ℂ):Fin 3→Fin 3→PV→DetectMat 10:=
  ppavDetectCombo (fun t:Fin 6×Fin 2=>c (ppavDetectEIndex t)) ppavDetectJ ppavDetectK
    (fun t=>ppavDetectEdge t.1 (ppavDetectFrom t) (ppavDetectTo t))

private def ppavDetectC_A (c:Fin 48→ℂ) (a b:Fin 3) (v:PV):DetectMat 10:=
  ppavDetectADiag c a b v+ppavDetectAEdges c a b v

private def ppavDetectC_B (c:Fin 48→ℂ):Fin 3→Fin 3→PV→DetectMat 6:=ppavDetectBDiag c

private theorem ppavDetectADiag_smooth (c:Fin 48→ℂ) (a b:Fin 3):
    ppavMidSmooth (ppavDetectADiag c a b):=
  ppavDetectCombo_smooth (fun t:Fin 6×Fin 3=>c (ppavDetectAIndex t)) Prod.snd (fun t=>t.2+1) (fun t _=>ppavIncidenceAProjector t.1) (fun _ _ _=>contDiff_const) a b
private theorem ppavDetectBDiag_smooth (c:Fin 48→ℂ) (a b:Fin 3):
    ppavMidSmooth (ppavDetectBDiag c a b):=
  ppavDetectCombo_smooth (fun t:Fin 6×Fin 3=>c (ppavDetectBIndex t)) Prod.snd (fun t=>t.2+1) (fun t _=>ppavIncidenceBProjector t.1) (fun _ _ _=>contDiff_const) a b
private theorem ppavDetectAEdges_smooth (c:Fin 48→ℂ) (a b:Fin 3):
    ppavMidSmooth (ppavDetectAEdges c a b):=
  ppavDetectCombo_smooth _ _ _ _ (fun _t=>ppavDetectEdge_smooth _ _ _) a b

private theorem ppavDetectC_A_smooth (c:Fin 48→ℂ) (a b:Fin 3):
    ppavMidSmooth (ppavDetectC_A c a b):=
  ppavMidSmooth_add _ _ (ppavDetectADiag_smooth _ _ _) (ppavDetectAEdges_smooth _ _ _)
private theorem ppavDetectC_B_smooth (c:Fin 48→ℂ) (a b:Fin 3):
    ppavMidSmooth (ppavDetectC_B c a b):=ppavDetectBDiag_smooth c a b

private theorem ppavDetectC_A_deck (c:Fin 48→ℂ) (a b:Fin 3):ppavDetectDeck ppavJE10 (ppavDetectC_A c a b) :=by
  have hA:ppavDetectDeck ppavJE10 (ppavDetectADiag c a b):=
    ppavDetectCombo_deck _ _ _ _ _ (fun t L v=>ppavIncidenceAProjector_comm t.1 L v) a b
  have hE:ppavDetectDeck ppavJE10 (ppavDetectAEdges c a b):=
    ppavDetectCombo_deck _ _ _ _ _ (fun t=>ppavDetectEdge_deck _ _ _) a b
  intro L v
  unfold ppavDetectC_A
  rw [Matrix.add_mul,hA L v,hE L v,Matrix.mul_add]

private theorem ppavDetectC_B_deck (c:Fin 48→ℂ) (a b:Fin 3):
    ppavDetectDeck (fun L _=>ppavJ6 L) (ppavDetectC_B c a b):=
  ppavDetectCombo_deck _ _ _ _ _ (fun t L _=>ppavIncidenceBProjector_comm t.1 L) a b

private theorem ppavDetectC_A_diag (c:Fin 48→ℂ) (a:Fin 3) (v:PV):ppavDetectC_A c a a v=0:=by
  unfold ppavDetectC_A ppavDetectADiag ppavDetectAEdges
  rw [ppavDetectCombo_diag (fun t:Fin 6×Fin 3=>c (ppavDetectAIndex t)) Prod.snd (fun t=>t.2+1) (fun t _=>ppavIncidenceAProjector t.1) (fun t=>ppavDetectArea_ne t.2),
    ppavDetectCombo_diag _ _ _ _ ppavDetectJK_ne,add_zero]
private theorem ppavDetectC_B_diag (c:Fin 48→ℂ) (a:Fin 3) (v:PV):ppavDetectC_B c a a v=0:=
  ppavDetectCombo_diag (fun t:Fin 6×Fin 3=>c (ppavDetectBIndex t)) Prod.snd (fun t=>t.2+1) (fun t _=>ppavIncidenceBProjector t.1) (fun t=>ppavDetectArea_ne t.2) a v

private theorem ppavDetectC_A_anti (c:Fin 48→ℂ) (a b:Fin 3) (v:PV):
    ppavDetectC_A c a b v= -ppavDetectC_A c b a v:=by
  unfold ppavDetectC_A ppavDetectADiag ppavDetectAEdges
  rw [ppavDetectCombo_anti (fun t:Fin 6×Fin 3=>c (ppavDetectAIndex t)) Prod.snd (fun t=>t.2+1) (fun t _=>ppavIncidenceAProjector t.1) (fun t=>ppavDetectArea_ne t.2),
    ppavDetectCombo_anti _ _ _ _ ppavDetectJK_ne,neg_add]
private theorem ppavDetectC_B_anti (c:Fin 48→ℂ) (a b:Fin 3) (v:PV):
    ppavDetectC_B c a b v= -ppavDetectC_B c b a v:=
  ppavDetectCombo_anti (fun t:Fin 6×Fin 3=>c (ppavDetectBIndex t)) Prod.snd (fun t=>t.2+1) (fun t _=>ppavIncidenceBProjector t.1) (fun t=>ppavDetectArea_ne t.2) a b v

private theorem ppavDetectC_A_closed (c:Fin 48→ℂ) (a b d:Fin 3) (v:PV):
    ppavRectMatrixD a (ppavDetectC_A c b d) v-ppavRectMatrixD b (ppavDetectC_A c a d) v+
      ppavRectMatrixD d (ppavDetectC_A c a b) v=0:=by
  have hA:=ppavDetectCombo_closed (fun t:Fin 6×Fin 3=>c (ppavDetectAIndex t)) Prod.snd (fun t=>t.2+1)
    (fun t _=>ppavIncidenceAProjector t.1) (fun _ _ _=>contDiff_const)
    (fun t=>ppavDetectArea_ne t.2) (fun t e w _ _=>ppavMidD_const (ppavIncidenceAProjector t.1) e w) a b d v
  have hE:=ppavDetectCombo_closed (fun t:Fin 6×Fin 2=>c (ppavDetectEIndex t)) ppavDetectJ ppavDetectK
    (fun t=>ppavDetectEdge t.1 (ppavDetectFrom t) (ppavDetectTo t)) (fun t=>ppavDetectEdge_smooth _ _ _)
    ppavDetectJK_ne (fun t e w he _=>ppavDetectEdge_inactive _ _ _ e he w) a b d v
  change ppavRectMatrixD a (ppavDetectADiag c b d) v-ppavRectMatrixD b (ppavDetectADiag c a d) v+
    ppavRectMatrixD d (ppavDetectADiag c a b) v=0 at hA
  change ppavRectMatrixD a (ppavDetectAEdges c b d) v-ppavRectMatrixD b (ppavDetectAEdges c a d) v+
    ppavRectMatrixD d (ppavDetectAEdges c a b) v=0 at hE
  unfold ppavDetectC_A
  rw [ppavMidD_add _ _ (ppavDetectADiag_smooth _ _ _) (ppavDetectAEdges_smooth _ _ _),
    ppavMidD_add _ _ (ppavDetectADiag_smooth _ _ _) (ppavDetectAEdges_smooth _ _ _),
    ppavMidD_add _ _ (ppavDetectADiag_smooth _ _ _) (ppavDetectAEdges_smooth _ _ _)]
  calc
    _=(ppavRectMatrixD a (ppavDetectADiag c b d) v-ppavRectMatrixD b (ppavDetectADiag c a d) v+
      ppavRectMatrixD d (ppavDetectADiag c a b) v)+(ppavRectMatrixD a (ppavDetectAEdges c b d) v-
      ppavRectMatrixD b (ppavDetectAEdges c a d) v+ppavRectMatrixD d (ppavDetectAEdges c a b) v):=by abel
    _=0:=by rw [hA,hE,add_zero]

private theorem ppavDetectC_B_closed (c:Fin 48→ℂ) (a b d:Fin 3) (v:PV):
    ppavRectMatrixD a (ppavDetectC_B c b d) v-ppavRectMatrixD b (ppavDetectC_B c a d) v+
      ppavRectMatrixD d (ppavDetectC_B c a b) v=0:=
  ppavDetectCombo_closed (fun t:Fin 6×Fin 3=>c (ppavDetectBIndex t)) Prod.snd (fun t=>t.2+1) (fun t _=>ppavIncidenceBProjector t.1) (fun _ _ _=>contDiff_const) (fun t=>ppavDetectArea_ne t.2)
    (fun t e w _ _=>ppavMidD_const (ppavIncidenceBProjector t.1) e w) a b d v

end
end TruthMines.Results.WeakSemiregularityObstruction
