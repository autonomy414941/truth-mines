module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawTypes
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceHomFamilies
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormReduction
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleForms
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceDetectorFamily
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace

/-!
# Closed, alternating and linear incidence representative families
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3

private theorem ppavPosClass1_smooth (c d:IncCoord) (a:Fin 3):ppavMidSmooth (ppavPosClass1 c d a):=
  ppavIncSum_smooth _ _ (fun t=>ppavMidGTarget_smooth _ _)
private theorem ppavPosClass1_deck (c d:IncCoord) (a:Fin 3):ppavPosDeck (ppavPosClass1 c d a):=
  ppavIncSum_pos_deck _ _ (fun t=>ppavMidGTarget_deck _ _)
private theorem ppavPosClass1_D (c d:IncCoord) (a b:Fin 3) (v:PV):
    ppavRectMatrixD b (ppavPosClass1 c d a) v=0:=by
  unfold ppavPosClass1
  rw [ppavIncSum_D _ _ (fun t=>ppavMidGTarget_smooth _ _)]
  apply Finset.sum_eq_zero;intro t _
  rw [ppavMidGTarget_D,smul_zero]
private theorem ppavPosClass1_closed (c d:IncCoord):ppavRawClosed1 (ppavPosClass1 c d):=by
  intro a b v
  rw [ppavPosClass1_D,ppavPosClass1_D]

private theorem ppavPosClass2_D (c:IncCoord) (a b e:Fin 3) (v:PV):
    ppavRectMatrixD e (ppavPosClass2 c a b) v=0:=by
  unfold ppavPosClass2
  rw [ppavIncSum_D _ _ (fun t=>ppavMidGTarget_smooth _ _)]
  apply Finset.sum_eq_zero;intro t _
  rw [ppavMidGTarget_D,smul_zero]

private theorem ppavPosClass2_closed (c:IncCoord):ppavRawClosed2 (ppavPosClass2 c):=by
  intro a b e v
  rw [ppavPosClass2_D,ppavPosClass2_D,ppavPosClass2_D,sub_self,add_zero]

private theorem ppavPosClass2_alt (c:IncCoord):ppavRawAlt2 (ppavPosClass2 c):=by
  constructor
  · intro a v
    unfold ppavPosClass2 ppavIncSum
    apply Finset.sum_eq_zero;intro t _
    simp only [ppavPos2Coeff]
    rw [ppavMidWedge_diag _ _ _ (by generalize ppavDetectJ t=j;fin_cases j <;> decide),
      zero_mul,zero_smul]
  · intro a b v
    unfold ppavPosClass2 ppavIncSum
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro t _
    simp only [ppavPos2Coeff]
    rw [ppavMidWedge_anti _ _ a b
      (by generalize ppavDetectJ t=j;fin_cases j <;> decide),neg_mul,neg_smul]

private theorem ppavNegClass2_alt (c d:IncCoord):ppavRawAlt2 (ppavNegClass2 c d):=by
  constructor
  · intro a v
    unfold ppavNegClass2 ppavIncSum
    apply Finset.sum_eq_zero;intro t _
    simp only [ppavNeg2Coeff]
    rw [ppavMidWedge_diag _ _ _ (by generalize ppavDetectJ t=j;fin_cases j <;> decide),
      ppavMidWedge_diag _ _ _ (by generalize ppavDetectJ t=j;fin_cases j <;> decide)]
    simp
  · intro a b v
    unfold ppavNegClass2 ppavIncSum
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro t _
    simp only [ppavNeg2Coeff]
    rw [ppavMidWedge_anti _ _ a b (by generalize ppavDetectJ t=j;fin_cases j <;> decide),
      ppavMidWedge_anti _ _ a b (by generalize ppavDetectJ t=j;fin_cases j <;> decide)]
    simp only [neg_mul,←neg_add,neg_smul]

private theorem ppavNegClass2_closed (c d:IncCoord):ppavRawClosed2 (ppavNegClass2 c d):=by
  intro a b e v
  unfold ppavNegClass2
  rw [ppavIncSum_D _ _ (fun t=>ppavIncidenceRawOf_smooth _ _),
    ppavIncSum_D _ _ (fun t=>ppavIncidenceRawOf_smooth _ _),
    ppavIncSum_D _ _ (fun t=>ppavIncidenceRawOf_smooth _ _),←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero;intro t _
  let F:=ppavIncidenceRawOf t.1 (ppavDetectFrom t)
  let j:=ppavDetectJ t
  have h1:=ppavMidWedge_closed j (j+1) ((by decide : ∀ a:Fin 3,a≠a+1) j) F
    (ppavIncidenceRawOf_smooth _ _) (fun k w hk _=>ppavIncidenceRawOf_inactive _ _ k hk w) a b e v
  have h2:=ppavMidWedge_closed j (j+2) ((by decide : ∀ a:Fin 3,a≠a+2) j) F
    (ppavIncidenceRawOf_smooth _ _) (fun k w hk _=>ppavIncidenceRawOf_inactive _ _ k hk w) a b e v
  rw [ppavMidD_smul _ _ (ppavIncidenceRawOf_smooth _ _),ppavMidD_smul _ _ (ppavIncidenceRawOf_smooth _ _),
    ppavMidD_smul _ _ (ppavIncidenceRawOf_smooth _ _)] at h1 h2
  have he:=congrArg (fun M:MidMat 10 6=>c t • M) h1
  have hf:=congrArg (fun M:MidMat 10 6=>d t • M) h2
  simp only [smul_sub,smul_add,smul_zero,smul_smul] at he hf
  change ppavNeg2Coeff j (c t) (d t) b e • ppavRectMatrixD a F v-
    ppavNeg2Coeff j (c t) (d t) a e • ppavRectMatrixD b F v+
    ppavNeg2Coeff j (c t) (d t) a b • ppavRectMatrixD e F v=0
  have hcomm (x y:ℂ) (N:MidMat 10 6):(x*y) • N=(y*x) • N:=by rw [mul_comm]
  conv_lhs => simp only [ppavNeg2Coeff,add_smul]
  calc
    _=((c t*ppavMidWedge j (j+1) b e) • ppavRectMatrixD a F v-
      (c t*ppavMidWedge j (j+1) a e) • ppavRectMatrixD b F v+
      (c t*ppavMidWedge j (j+1) a b) • ppavRectMatrixD e F v)+
      ((d t*ppavMidWedge j (j+2) b e) • ppavRectMatrixD a F v-
      (d t*ppavMidWedge j (j+2) a e) • ppavRectMatrixD b F v+
      (d t*ppavMidWedge j (j+2) a b) • ppavRectMatrixD e F v):=by
        rw [hcomm (ppavMidWedge j (j+1) b e),hcomm (ppavMidWedge j (j+2) b e),
          hcomm (ppavMidWedge j (j+1) a e),hcomm (ppavMidWedge j (j+2) a e),
          hcomm (ppavMidWedge j (j+1) a b),hcomm (ppavMidWedge j (j+2) a b)]
        abel
    _=0:=by rw [he,hf,add_zero]

private def ppavPosClass2_linear:IncCoord→ₗ[ℂ](Fin 3→Fin 3→PV→MidMat 6 10) where
  toFun:=ppavPosClass2
  map_add' c d:=by
    funext a b v
    change ppavPosClass2 (c+d) a b v=ppavPosClass2 c a b v+ppavPosClass2 d a b v
    unfold ppavPosClass2
    have he:(fun t=>ppavPos2Coeff (ppavDetectJ t) ((c+d) t) a b)=
      (fun t=>ppavPos2Coeff (ppavDetectJ t) (c t) a b)+(fun t=>ppavPos2Coeff (ppavDetectJ t) (d t) a b):=by
      funext t;simp [ppavPos2Coeff,mul_add]
    rw [he,ppavIncSum_add]
  map_smul' z c:=by
    funext a b v
    change ppavPosClass2 (z • c) a b v=z • ppavPosClass2 c a b v
    unfold ppavPosClass2
    have he:(fun t=>ppavPos2Coeff (ppavDetectJ t) ((z • c) t) a b)=
        z • (fun t=>ppavPos2Coeff (ppavDetectJ t) (c t) a b):=by
      funext t;simp [ppavPos2Coeff];ring
    rw [he,ppavIncSum_smul]

private def ppavNegClass2_linear:IncCoord×IncCoord→ₗ[ℂ](Fin 3→Fin 3→PV→MidMat 10 6) where
  toFun:=fun c=>ppavNegClass2 c.1 c.2
  map_add' c d:=by
    funext a b v
    change ppavNegClass2 (c.1+d.1) (c.2+d.2) a b v=
      ppavNegClass2 c.1 c.2 a b v+ppavNegClass2 d.1 d.2 a b v
    unfold ppavNegClass2
    have he:(fun t=>ppavNeg2Coeff (ppavDetectJ t) ((c.1+d.1) t) ((c.2+d.2) t) a b)=
      (fun t=>ppavNeg2Coeff (ppavDetectJ t) (c.1 t) (c.2 t) a b)+
      (fun t=>ppavNeg2Coeff (ppavDetectJ t) (d.1 t) (d.2 t) a b):=by
      funext t;simp [ppavNeg2Coeff];ring
    rw [he,ppavIncSum_add]
  map_smul' z c:=by
    funext a b v
    change ppavNegClass2 (z • c.1) (z • c.2) a b v=z • ppavNegClass2 c.1 c.2 a b v
    unfold ppavNegClass2
    have he:(fun t=>ppavNeg2Coeff (ppavDetectJ t) ((z • c.1) t) ((z • c.2) t) a b)=
        z • (fun t=>ppavNeg2Coeff (ppavDetectJ t) (c.1 t) (c.2 t) a b):=by
      funext t;simp [ppavNeg2Coeff];ring
    rw [he,ppavIncSum_smul]

end
end TruthMines.Results.WeakSemiregularityObstruction
