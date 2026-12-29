module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleRelation
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleForms
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatDeckCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Trace detectors for the actual central endomorphism complexes

The trace of a closed dual block paired with a genuine differential
boundary has zero rectangular mean. This uses the full automorphy
matrices and the actual Dolbeault differential.
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M₀" => ppavFixedRectSections (0 : Fin 3 → ℤ)
local notation "D₀" => ppavFixedRectD (0 : Fin 3 → ℤ) 0

private abbrev DetectMat (n:ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem ppavDetectJE_inverse (L:LL) (v:PV):
    ppavJE10 (-L) (v+ppavZCoord L.val)*ppavJE10 L v=1 ∧
    ppavJE10 L v*ppavJE10 (-L) (v+ppavZCoord L.val)=1 := by
  constructor
  · simpa using ppavJE10_cocycle L (-L) v
  · have h:=ppavJE10_cocycle (-L) L (v+ppavZCoord L.val)
    have hz:(v+ppavZCoord L.val)+ppavZCoord (-L).val=v:=by
      change (v+ppavZCoord L.val)+ppavZCoord (-L.val)=v
      rw [map_neg,add_neg_cancel_right]
    rw [hz,neg_add_cancel,ppavJE10_zero] at h
    exact h

private theorem ppavDetectTrace_conjugate {n:ℕ} (J I A B:DetectMat n)
    (hI:I*J=1) (hJ:J*I=1) (h:B*J=J*A):Matrix.trace B=Matrix.trace A := by
  calc
    _=Matrix.trace (B*(J*I)):=by rw [hJ,Matrix.mul_one]
    _=Matrix.trace ((B*J)*I):=by rw [Matrix.mul_assoc]
    _=Matrix.trace (J*(A*I)):=by rw [h,Matrix.mul_assoc]
    _=Matrix.trace ((A*I)*J):=Matrix.trace_mul_comm _ _
    _=_:=by rw [Matrix.mul_assoc,hI,Matrix.mul_one]

private theorem ppavDetectTrace_smooth {n:ℕ} (F:PV→DetectMat n) (hF:ppavMidSmooth F):
    ContDiff ℝ ∞ (fun v=>Matrix.trace (F v)) := by
  simp only [Matrix.trace]
  exact ContDiff.sum fun i _=>hF i i

private theorem ppavDetectTrace_D {n:ℕ} (F:PV→DetectMat n) (hF:ppavMidSmooth F) (a:Fin 3) (v:PV):
    d5RectD a (fun v=>Matrix.trace (F v)) v=Matrix.trace (ppavRectMatrixD a F v) := by
  unfold Matrix.trace
  exact d5RectD_sum Finset.univ a (fun i w=>F w i i) (fun i _=>(hF i i).differentiable (by simp) v)

private abbrev ppavDetectDeck {n:ℕ} (J:LL→PV→DetectMat n) (F:PV→DetectMat n):Prop :=
  ∀ (L:LL) (v:PV),F (v+ppavZCoord L.val)*J L v=J L v*F v

private theorem ppavDetectDeck_mul {n:ℕ} (J:LL→PV→DetectMat n) (F G:PV→DetectMat n)
    (hF:ppavDetectDeck J F) (hG:ppavDetectDeck J G):ppavDetectDeck J (fun v=>F v*G v) := by
  intro L v
  rw [Matrix.mul_assoc,hG L v,←Matrix.mul_assoc,hF L v,Matrix.mul_assoc]

private theorem ppavDetectTrace_periodic {n:ℕ} (J I:LL→PV→DetectMat n)
    (hI:∀ L v,I L v*J L v=1) (hJ:∀ L v,J L v*I L v=1)
    (F:PV→DetectMat n) (hF:ppavDetectDeck J F):
    ∀ (L:LL) v,Matrix.trace (F (v+ppavZCoord L.val))=Matrix.trace (F v) :=
  fun L v=>ppavDetectTrace_conjugate _ _ _ _ (hI L v) (hJ L v) (hF L v)

private theorem ppavDetectTrace_boundary_value {n:ℕ} (V:PV→DetectMat n) (W:Fin 3→PV→DetectMat n)
    (hV:ppavMidSmooth V) (hW:∀ a,ppavMidSmooth (W a)) (a b:Fin 3) (v:PV)
    (ha:ppavRectMatrixD a V v=0) (hb:ppavRectMatrixD b V v=0):
    Matrix.trace (V v*(ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v))=
      d5RectD a (fun v=>Matrix.trace (V v*W b v)) v-
      d5RectD b (fun v=>Matrix.trace (V v*W a v)) v := by
  rw [ppavDetectTrace_D _ (ppavMidSmooth_mul _ _ hV (hW b)),
    ppavDetectTrace_D _ (ppavMidSmooth_mul _ _ hV (hW a)),
    ppavRectMatrixD_mul _ _ _ _
      (fun i j=>(hV i j).differentiable (by simp) v)
      (fun i j=>(hW b i j).differentiable (by simp) v),
    ppavRectMatrixD_mul _ _ _ _
      (fun i j=>(hV i j).differentiable (by simp) v)
      (fun i j=>(hW a i j).differentiable (by simp) v),ha,hb,
    Matrix.zero_mul,zero_add,Matrix.zero_mul,zero_add,Matrix.mul_sub,Matrix.trace_sub]

/-- Genuine exactness forces the expected scalar trace mean to vanish. -/
private theorem ppavDetectTrace_exact {n:ℕ} (J I:LL→PV→DetectMat n)
    (hI:∀ L v,I L v*J L v=1) (hJ:∀ L v,J L v*I L v=1)
    (V:PV→DetectMat n) (W:Fin 3→PV→DetectMat n)
    (hV:ppavMidSmooth V) (hVe:ppavDetectDeck J V)
    (hW:∀ a,ppavMidSmooth (W a)) (hWe:∀ a,ppavDetectDeck J (W a))
    (a b:Fin 3) (ha:∀ v,ppavRectMatrixD a V v=0) (hb:∀ v,ppavRectMatrixD b V v=0)
    (F:M₀) (hF:∀ v,F.val v=
      Matrix.trace (V v*(ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v))):
    ppavTraceMean 0 1 2 F=0 := by
  let f (i:Fin 3):M₀:=ppavFlatScalarSection (fun v=>Matrix.trace (V v*W i v))
    (ppavDetectTrace_smooth _ (ppavMidSmooth_mul _ _ hV (hW i)))
    (ppavDetectTrace_periodic J I hI hJ _ (ppavDetectDeck_mul J _ _ hVe (hWe i)))
  have he:F=D₀ a (f b)-D₀ b (f a):=by
    apply Subtype.ext
    funext v
    change F.val v=(D₀ a (f b)).val v-(D₀ b (f a)).val v
    rw [hF,ppavDetectTrace_boundary_value V W hV hW a b v (ha v) (hb v)]
    dsimp only [f]
    rw [ppavFlatScalarSection_D,ppavFlatScalarSection_D]
  rw [he,map_sub,ppavTraceMean_D 0 1 2 (by decide) (by decide) (by decide),
    ppavTraceMean_D 0 1 2 (by decide) (by decide) (by decide),sub_zero]

private theorem ppavDetectTraceA_exact (V:PV→DetectMat 10) (W:Fin 3→PV→DetectMat 10)
    (hV:ppavMidSmooth V) (hVe:ppavDetectDeck ppavJE10 V)
    (hW:∀ a,ppavMidSmooth (W a)) (hWe:∀ a,ppavDetectDeck ppavJE10 (W a))
    (a b:Fin 3) (ha:∀ v,ppavRectMatrixD a V v=0) (hb:∀ v,ppavRectMatrixD b V v=0)
    (F:M₀) (hF:∀ v,F.val v=
      Matrix.trace (V v*(ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v))):
    ppavTraceMean 0 1 2 F=0 :=
  ppavDetectTrace_exact ppavJE10 (fun L v=>ppavJE10 (-L) (v+ppavZCoord L.val))
    (fun L v=>(ppavDetectJE_inverse L v).1) (fun L v=>(ppavDetectJE_inverse L v).2)
    V W hV hVe hW hWe a b ha hb F hF

private theorem ppavDetectTraceB_exact (V:PV→DetectMat 6) (W:Fin 3→PV→DetectMat 6)
    (hV:ppavMidSmooth V) (hVe:ppavDetectDeck (fun L _=>ppavJ6 L) V)
    (hW:∀ a,ppavMidSmooth (W a)) (hWe:∀ a,ppavDetectDeck (fun L _=>ppavJ6 L) (W a))
    (a b:Fin 3) (ha:∀ v,ppavRectMatrixD a V v=0) (hb:∀ v,ppavRectMatrixD b V v=0)
    (F:M₀) (hF:∀ v,F.val v=
      Matrix.trace (V v*(ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v))):
    ppavTraceMean 0 1 2 F=0 :=
  ppavDetectTrace_exact (fun L _=>ppavJ6 L) (fun L _=>(ppavJ6 L)ᴴ)
    (fun L _=>ppavJ6_conjTranspose_mul L) (fun L _=>ppavJ6_mul_conjTranspose L)
    V W hV hVe hW hWe a b ha hb F hF

private abbrev ppavDetectSupport {n:ℕ} (lbl:Fin n→Fin 6) (r s:Fin 6) (A:DetectMat n):Prop :=
  ∀ i j,lbl i≠r∨lbl j≠s→A i j=0

private theorem ppavDetectTrace_disjoint {n:ℕ} (lbl:Fin n→Fin 6) (r s t u:Fin 6)
    (A B:DetectMat n) (hA:ppavDetectSupport lbl r s A) (hB:ppavDetectSupport lbl t u B)
    (h:r≠u∨s≠t):Matrix.trace (A*B)=0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro i _
  change (A*B) i i=0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi:lbl i=r
  · by_cases hj:lbl j=s
    · have h':lbl j≠t∨lbl i≠u:=by rcases h with h|h; exact Or.inr (hi.trans_ne h); exact Or.inl (hj.trans_ne h)
      rw [hB j i h',mul_zero]
    · rw [hA i j (Or.inr hj),zero_mul]
  · rw [hA i j (Or.inl hi),zero_mul]

private theorem ppavDetectAProjector_support (n:Fin 6):
    ppavDetectSupport d5BlockLabel n n (ppavIncidenceAProjector n):=by
  intro i j h
  by_cases hij:i=j
  · subst j
    rcases h with h|h <;> simp [ppavIncidenceAProjector,h]
  · exact Matrix.diagonal_apply_ne _ hij

private theorem ppavDetectBProjector_support (r:Fin 6):
    ppavDetectSupport id r r (ppavIncidenceBProjector r):=by
  intro i j h
  by_cases hij:i=j
  · subst j
    rcases h with h|h <;> change i≠r at h <;> simp [ppavIncidenceBProjector,h]
  · exact Matrix.diagonal_apply_ne _ hij

private theorem ppavDetectAProjector_trace (n:Fin 6):
    Matrix.trace (ppavIncidenceAProjector n*ppavIncidenceAProjector n)=
      if d5RectDegree n=4 then (1:ℂ) else 2 := by
  rw [ppavIncidenceAProjector,Matrix.diagonal_mul_diagonal]
  fin_cases n <;> norm_num [Matrix.trace,Fin.sum_univ_succ,ppavMidLabel_table,d5RectDegree]

private theorem ppavDetectBProjector_trace (r:Fin 6):
    Matrix.trace (ppavIncidenceBProjector r*ppavIncidenceBProjector r)=1 := by
  rw [ppavIncidenceBProjector,Matrix.diagonal_mul_diagonal]
  fin_cases r <;> norm_num [Matrix.trace,Fin.sum_univ_succ]

private theorem ppavDetectRaw_rightProject (r n:Fin 6) (v:PV):
    ppavIncidenceRawOf r n v*ppavIncidenceBProjector r=ppavIncidenceRawOf r n v := by
  ext i s
  rw [ppavIncidenceBProjector,Matrix.mul_diagonal]
  by_cases h:s=r
  · simp [h]
  · rw [ppavIncidenceRawOf_offcol r n s h v i,zero_mul]

private def ppavDetectEdge (r m n:Fin 6) (v:PV):DetectMat 10:=
  ppavIncidenceRawOf r m v*ppavIncidenceGTarget r n v

private theorem ppavDetectEdge_smooth (r m n:Fin 6):ppavMidSmooth (ppavDetectEdge r m n) :=
  ppavMidSmooth_mul _ _ (ppavIncidenceRawOf_smooth r m) (ppavMidGTarget_smooth r n)

private theorem ppavDetectEdge_deck (r m n:Fin 6):ppavDetectDeck ppavJE10 (ppavDetectEdge r m n) :=
  fun L v=>ppavMidRaw_GTarget_deck r m n v L

private theorem ppavDetectEdge_inactive (r m n:Fin 6) (a:Fin 3) (h:a≠d5ProbeDir m) (v:PV):
    ppavRectMatrixD a (ppavDetectEdge r m n) v=0 :=
  ppavMidRaw_GTarget_inactive r m n a h v

private theorem ppavDetectEdge_support (r m n:Fin 6) (v:PV):
    ppavDetectSupport d5BlockLabel m n (ppavDetectEdge r m n v):=
  fun i j h=>ppavMidRaw_GTarget_support r m n v i j h

private theorem ppavDetectEdge_pair (r m n:Fin 6) (v:PV):
    Matrix.trace (ppavDetectEdge r n m v*ppavDetectEdge r m n v)=
      (ppavIncidenceCrossTrace r n m).val v := by
  rw [ppavIncidenceCrossTrace_projected_value]
  unfold ppavDetectEdge
  simp only [ppavIncidenceGTarget_eq,←Matrix.mul_assoc,ppavDetectRaw_rightProject]

end
end TruthMines.Results.WeakSemiregularityObstruction
