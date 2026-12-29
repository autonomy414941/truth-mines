module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceDetectorFamily
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceTraceDetector
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Independence of the forty-eight central middle classes

Diagonal classes are detected by the trace mean in the corresponding
diagonal projector. Each oriented adjacent class is detected by the
opposite actual Hom block and its normalized trace pairing.
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M₀" => ppavFixedRectSections (0 : Fin 3 → ℤ)

private theorem ppavDetectA_diag_pair_zero (m n:Fin 6) (h:m≠n):
    Matrix.trace (ppavIncidenceAProjector m*ppavIncidenceAProjector n)=0 :=
  ppavDetectTrace_disjoint d5BlockLabel m m n n _ _
    (ppavDetectAProjector_support m) (ppavDetectAProjector_support n) (Or.inl h)

private theorem ppavDetectB_diag_pair_zero (m n:Fin 6) (h:m≠n):
    Matrix.trace (ppavIncidenceBProjector m*ppavIncidenceBProjector n)=0 :=
  ppavDetectTrace_disjoint id m m n n _ _
    (ppavDetectBProjector_support m) (ppavDetectBProjector_support n) (Or.inl h)

private theorem ppavDetectA_diag_edge_zero (n:Fin 6) (r m s:Fin 6) (h:m≠s) (v:PV):
    Matrix.trace (ppavIncidenceAProjector n*ppavDetectEdge r m s v)=0 :=by
  apply ppavDetectTrace_disjoint d5BlockLabel n n m s _ _
    (ppavDetectAProjector_support n) (ppavDetectEdge_support r m s v)
  by_cases hn:n=s
  · exact Or.inr (hn.trans_ne h.symm)
  · exact Or.inl hn

private theorem ppavDetectEdge_pair_zero (t u:Fin 6×Fin 2) (h:t≠u) (v:PV):
    Matrix.trace (ppavDetectEdge t.1 (ppavDetectTo t) (ppavDetectFrom t) v*
      ppavDetectEdge u.1 (ppavDetectFrom u) (ppavDetectTo u) v)=0 :=by
  apply ppavDetectTrace_disjoint d5BlockLabel (ppavDetectTo t) (ppavDetectFrom t)
    (ppavDetectFrom u) (ppavDetectTo u) _ _ (ppavDetectEdge_support _ _ _ v)
    (ppavDetectEdge_support _ _ _ v)
  by_cases h1:ppavDetectTo t=ppavDetectTo u
  · exact Or.inr (fun h2=>h (ppavDetectOriented_inj t u h2 h1))
  · exact Or.inl h1

private theorem ppavDetectADiag_trace (c:Fin 48→ℂ) (t:Fin 6×Fin 3) (v:PV):
    Matrix.trace (ppavIncidenceAProjector t.1*ppavDetectADiag c t.2 (t.2+1) v)=
      c (ppavDetectAIndex t)*(if d5RectDegree t.1=4 then 1 else 2) :=by
  unfold ppavDetectADiag
  rw [ppavDetectCombo_trace]
  rw [Finset.sum_eq_single t]
  · rw [ppavDetectArea_eval,ite_eq_left rfl,mul_one,ppavDetectAProjector_trace]
  · intro u _ hu
    by_cases h:u.2=t.2
    · have hn:t.1≠u.1:=by intro he;exact hu (Prod.ext he.symm h)
      rw [ppavDetectA_diag_pair_zero _ _ hn,mul_zero]
    · rw [ppavDetectArea_eval,ite_eq_right h,mul_zero,zero_mul]
  · simp

private theorem ppavDetectBDiag_trace (c:Fin 48→ℂ) (t:Fin 6×Fin 3) (v:PV):
    Matrix.trace (ppavIncidenceBProjector t.1*ppavDetectBDiag c t.2 (t.2+1) v)=c (ppavDetectBIndex t) :=by
  unfold ppavDetectBDiag
  rw [ppavDetectCombo_trace]
  rw [Finset.sum_eq_single t]
  · rw [ppavDetectArea_eval,ite_eq_left rfl,mul_one,ppavDetectBProjector_trace,mul_one]
  · intro u _ hu
    by_cases h:u.2=t.2
    · have hn:t.1≠u.1:=by intro he;exact hu (Prod.ext he.symm h)
      rw [ppavDetectB_diag_pair_zero _ _ hn,mul_zero]
    · rw [ppavDetectArea_eval,ite_eq_right h,mul_zero,zero_mul]
  · simp

private theorem ppavDetectA_diag_edge_trace (c:Fin 48→ℂ) (n:Fin 6) (a b:Fin 3) (v:PV):
    Matrix.trace (ppavIncidenceAProjector n*ppavDetectAEdges c a b v)=0 :=by
  unfold ppavDetectAEdges
  rw [ppavDetectCombo_trace]
  apply Finset.sum_eq_zero;intro t _
  rw [ppavDetectA_diag_edge_zero n t.1 _ _ (ppavDetectFrom_ne t) v,mul_zero]

private theorem ppavDetectA_edge_diag_trace (c:Fin 48→ℂ) (t:Fin 6×Fin 2) (a b:Fin 3) (v:PV):
    Matrix.trace (ppavDetectEdge t.1 (ppavDetectTo t) (ppavDetectFrom t) v*
      ppavDetectADiag c a b v)=0 :=by
  unfold ppavDetectADiag
  rw [ppavDetectCombo_trace]
  apply Finset.sum_eq_zero;intro u _
  rw [Matrix.trace_mul_comm,ppavDetectA_diag_edge_zero u.1 t.1 _ _ (ppavDetectFrom_ne t).symm v,mul_zero]

private theorem ppavDetectA_edges_trace (c:Fin 48→ℂ) (t:Fin 6×Fin 2) (v:PV):
    Matrix.trace (ppavDetectEdge t.1 (ppavDetectTo t) (ppavDetectFrom t) v*
      ppavDetectAEdges c (ppavDetectJ t) (ppavDetectK t) v)=
      c (ppavDetectEIndex t)*(ppavIncidenceCrossTrace t.1 (ppavDetectTo t) (ppavDetectFrom t)).val v :=by
  unfold ppavDetectAEdges
  rw [ppavDetectCombo_trace]
  rw [Finset.sum_eq_single t]
  · rw [ppavDetectEdgeWedge_eval,mul_one,ppavDetectEdge_pair]
  · intro u _ hu
    rw [ppavDetectEdge_pair_zero t u hu.symm v,mul_zero]
  · simp

private theorem ppavDetectA_trace_diag (c:Fin 48→ℂ) (t:Fin 6×Fin 3) (v:PV):
    Matrix.trace (ppavIncidenceAProjector t.1*ppavDetectC_A c t.2 (t.2+1) v)=
      c (ppavDetectAIndex t)*(if d5RectDegree t.1=4 then 1 else 2) :=by
  rw [ppavDetectC_A,Matrix.mul_add,Matrix.trace_add,ppavDetectADiag_trace,ppavDetectA_diag_edge_trace,add_zero]

private theorem ppavDetectA_trace_edge (c:Fin 48→ℂ) (t:Fin 6×Fin 2) (v:PV):
    Matrix.trace (ppavDetectEdge t.1 (ppavDetectTo t) (ppavDetectFrom t) v*
      ppavDetectC_A c (ppavDetectJ t) (ppavDetectK t) v)=
      c (ppavDetectEIndex t)*(ppavIncidenceCrossTrace t.1 (ppavDetectTo t) (ppavDetectFrom t)).val v :=by
  rw [ppavDetectC_A,Matrix.mul_add,Matrix.trace_add,ppavDetectA_edge_diag_trace,ppavDetectA_edges_trace,zero_add]

private theorem ppavDetectA_exact_diagonal (c:Fin 48→ℂ) (W:Fin 3→PV→DetectMat 10)
    (hS:∀ a,ppavMidSmooth (W a)) (hE:∀ a,ppavDetectDeck ppavJE10 (W a))
    (h:∀ a b v,ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v=ppavDetectC_A c a b v)
    (t:Fin 6×Fin 3):c (ppavDetectAIndex t)=0 :=by
  let P:=ppavIncidenceAProjector t.1
  let F:=ppavTraceConst (c (ppavDetectAIndex t)*(if d5RectDegree t.1=4 then 1 else 2))
  have hm:=ppavDetectTraceA_exact (fun _=>P) W (fun _ _=>contDiff_const)
    (fun L v=>ppavIncidenceAProjector_comm t.1 L v) hS hE t.2 (t.2+1)
    (fun v=>ppavMidD_const P _ v) (fun v=>ppavMidD_const P _ v) F
    (fun v=>by rw [h];exact (ppavDetectA_trace_diag c t v).symm)
  change ppavTraceMean 0 1 2 (ppavTraceConst _)=0 at hm
  rw [ppavTraceMean_const] at hm
  exact (mul_eq_zero.mp hm).resolve_right (by split <;> norm_num)

private theorem ppavDetectB_exact_diagonal (c:Fin 48→ℂ) (W:Fin 3→PV→DetectMat 6)
    (hS:∀ a,ppavMidSmooth (W a)) (hE:∀ a,ppavDetectDeck (fun L _=>ppavJ6 L) (W a))
    (h:∀ a b v,ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v=ppavDetectC_B c a b v)
    (t:Fin 6×Fin 3):c (ppavDetectBIndex t)=0 :=by
  let P:=ppavIncidenceBProjector t.1
  let F:=ppavTraceConst (c (ppavDetectBIndex t))
  have hm:=ppavDetectTraceB_exact (fun _=>P) W (fun _ _=>contDiff_const)
    (fun L _=>ppavIncidenceBProjector_comm t.1 L) hS hE t.2 (t.2+1)
    (fun v=>ppavMidD_const P _ v) (fun v=>ppavMidD_const P _ v) F
    (fun v=>by rw [h];exact (ppavDetectBDiag_trace c t v).symm)
  simpa only [F,ppavTraceMean_const] using hm

private theorem ppavDetectA_exact_edge (c:Fin 48→ℂ) (W:Fin 3→PV→DetectMat 10)
    (hS:∀ a,ppavMidSmooth (W a)) (hE:∀ a,ppavDetectDeck ppavJE10 (W a))
    (h:∀ a b v,ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v=ppavDetectC_A c a b v)
    (t:Fin 6×Fin 2):c (ppavDetectEIndex t)=0 :=by
  let V:=ppavDetectEdge t.1 (ppavDetectTo t) (ppavDetectFrom t)
  let F:M₀:=c (ppavDetectEIndex t) • ppavIncidenceCrossTrace t.1 (ppavDetectTo t) (ppavDetectFrom t)
  have hm:=ppavDetectTraceA_exact V W (ppavDetectEdge_smooth _ _ _) (ppavDetectEdge_deck _ _ _)
    hS hE (ppavDetectJ t) (ppavDetectK t)
    (fun v=>ppavDetectEdge_inactive _ _ _ _ (ppavDetectAxes_ne t) v)
    (fun v=>ppavDetectEdge_inactive _ _ _ _ (ppavDetectK_ne t) v) F
    (fun v=>by rw [h];exact (ppavDetectA_trace_edge c t v).symm)
  change ppavTraceMean 0 1 2 (c (ppavDetectEIndex t) •
    ppavIncidenceCrossTrace t.1 (ppavDetectTo t) (ppavDetectFrom t))=0 at hm
  rw [map_smul,ppavIncidenceCrossTrace_mean _ _ _ (ppavDetectTo_incident t)
    (ppavDetectFrom_incident t) (ppavDetectAxes_ne t).symm,smul_eq_mul,mul_one] at hm
  exact hm

/-- All forty-eight classes are linearly independent modulo actual
boundaries in the direct sum of the theta and node endomorphism
Dolbeault complexes. -/
private theorem ppavDetect48_independent (c:Fin 48→ℂ)
    (WA:Fin 3→PV→DetectMat 10) (WB:Fin 3→PV→DetectMat 6)
    (hAs:∀ a,ppavMidSmooth (WA a)) (hAe:∀ a,ppavDetectDeck ppavJE10 (WA a))
    (hBs:∀ a,ppavMidSmooth (WB a)) (hBe:∀ a,ppavDetectDeck (fun L _=>ppavJ6 L) (WB a))
    (hA:∀ a b v,ppavRectMatrixD a (WA b) v-ppavRectMatrixD b (WA a) v=ppavDetectC_A c a b v)
    (hB:∀ a b v,ppavRectMatrixD a (WB b) v-ppavRectMatrixD b (WB a) v=ppavDetectC_B c a b v):
    c=0 :=by
  funext i
  rcases ppavDetectIndex_all i with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact ppavDetectA_exact_diagonal c WA hAs hAe hA t
  · exact ppavDetectB_exact_diagonal c WB hBs hBe hB t
  · exact ppavDetectA_exact_edge c WA hAs hAe hA t

end
end TruthMines.Results.WeakSemiregularityObstruction
