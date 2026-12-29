module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceAdjacentExact
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatThetaEnd
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatNodeEnd
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidencePositiveRaw
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Actual incidence matrix calculus for the central middle relation
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M" => ppavFixedRectSections
local notation "D" => ppavFixedRectD

private abbrev MidMat (m n:ℕ):=Matrix (Fin m) (Fin n) ℂ
private abbrev MidA:=MidMat 10 10
private abbrev MidB:=MidMat 6 6
private abbrev MidU:=MidMat 10 6

private abbrev ppavMidSmooth {m n:ℕ} (F:PV→MidMat m n):Prop :=
  ∀ i j,ContDiff ℝ ∞ (fun v=>F v i j)

private theorem ppavMidSmooth_mul {m n p:ℕ} (A:PV→MidMat m n) (B:PV→MidMat n p)
    (hA:ppavMidSmooth A) (hB:ppavMidSmooth B):ppavMidSmooth (fun v=>A v*B v) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _=>(hA i k).mul (hB k j)

private theorem ppavMidSmooth_add {m n:ℕ} (A B:PV→MidMat m n)
    (hA:ppavMidSmooth A) (hB:ppavMidSmooth B):ppavMidSmooth (fun v=>A v+B v) :=
  fun i j=>(hA i j).add (hB i j)

private theorem ppavMidSmooth_sub {m n:ℕ} (A B:PV→MidMat m n)
    (hA:ppavMidSmooth A) (hB:ppavMidSmooth B):ppavMidSmooth (fun v=>A v-B v) :=
  fun i j=>(hA i j).sub (hB i j)

private theorem ppavMidSmooth_smul {m n:ℕ} (A:PV→MidMat m n) (c:ℂ)
    (hA:ppavMidSmooth A):ppavMidSmooth (fun v=>c • A v) :=
  fun i j=>contDiff_const.mul (hA i j)

private theorem ppavMidD_add {m n:ℕ} (A B:PV→MidMat m n) (hA:ppavMidSmooth A) (hB:ppavMidSmooth B)
    (a:Fin 3) (v:PV):
    ppavRectMatrixD a (fun v=>A v+B v) v=ppavRectMatrixD a A v+ppavRectMatrixD a B v := by
  ext i j
  exact ppavFlatD_add a ((hA i j).differentiable (by simp) v) ((hB i j).differentiable (by simp) v)

private theorem ppavMidD_sub {m n:ℕ} (A B:PV→MidMat m n) (hA:ppavMidSmooth A) (hB:ppavMidSmooth B)
    (a:Fin 3) (v:PV):
    ppavRectMatrixD a (fun v=>A v-B v) v=ppavRectMatrixD a A v-ppavRectMatrixD a B v := by
  ext i j
  exact ppavFlatD_sub a ((hA i j).differentiable (by simp) v) ((hB i j).differentiable (by simp) v)

private theorem ppavMidD_smul {m n:ℕ} (A:PV→MidMat m n) (c:ℂ) (hA:ppavMidSmooth A)
    (a:Fin 3) (v:PV):
    ppavRectMatrixD a (fun v=>c • A v) v=c • ppavRectMatrixD a A v := by
  ext i j
  change d5RectD a (fun v=>c*A v i j) v=c*d5RectD a (fun v=>A v i j) v
  rw [d5RectD_mul a (differentiableAt_const c) ((hA i j).differentiable (by simp) v)]
  simp [d5RectD]

private theorem ppavMidD_const {m n:ℕ} (A:MidMat m n) (a:Fin 3) (v:PV):
    ppavRectMatrixD a (fun _=>A) v=0 := by
  ext i j
  change d5RectD a (fun _=>A i j) v=0
  simp [d5RectD]

private theorem ppavMidG0_raw :
    ppavPositiveRaw (fun r i=>ppavGNormalized r i)=ppavG0 := by
  funext v
  ext r i
  exact ppavGNormalized_product r i v

private theorem ppavMidG0_smooth:ppavMidSmooth ppavG0 := by
  rw [←ppavMidG0_raw]
  exact ppavPositiveRaw_smooth _ (fun r i=>(ppavGNormalized_regular r i).1)

private theorem ppavMidG0_D (a:Fin 3) (v:PV):ppavRectMatrixD a ppavG0 v=0 := by
  rw [←ppavMidG0_raw]
  ext r i
  rw [ppavPositiveRaw_D _ (fun r i=>(ppavGNormalized_regular r i).1)]
  have h:=congrArg (fun x:M (d5RectBlockDegree (d5BlockLabel i))=>x.val v)
    (ppavGBlock_closed r (d5BlockLabel i) i rfl a)
  rw [ppavFixedRectD_apply] at h
  change d5RectD a (ppavGNormalized r i) v+
    (2*(Real.pi:ℂ)*(d5RectBlockDegree (d5BlockLabel i) a:ℂ)*(d5RectY v a:ℂ)+
      d5BlockWeight (d5BlockLabel i) a (d5NodePointB r))*ppavGNormalized r i v=0 at h
  rw [h,mul_zero,Matrix.zero_apply]

private theorem ppavMidGTarget_smooth (r n:Fin 6):ppavMidSmooth (ppavIncidenceGTarget r n) := by
  intro s i
  by_cases h:s=r∧d5BlockLabel i=n
  · have he:(fun v=>ppavIncidenceGTarget r n v s i)=(fun v=>ppavG0 v r i):=by funext v;simp [ppavIncidenceGTarget,h]
    rw [he];exact ppavMidG0_smooth r i
  · have he:(fun v=>ppavIncidenceGTarget r n v s i)=(fun _=>0):=by funext v;simp [ppavIncidenceGTarget,h]
    rw [he];exact contDiff_const

private theorem ppavMidGTarget_D (r n:Fin 6) (a:Fin 3) (v:PV):
    ppavRectMatrixD a (ppavIncidenceGTarget r n) v=0 := by
  ext s i
  change d5RectD a (fun v=>ppavIncidenceGTarget r n v s i) v=0
  by_cases h:s=r∧d5BlockLabel i=n
  · have he:(fun v=>ppavIncidenceGTarget r n v s i)=(fun v=>ppavG0 v r i):=by funext v;simp [ppavIncidenceGTarget,h]
    rw [he]
    exact congrArg (fun A:PositiveMat=>A r i) (ppavMidG0_D a v)
  · have he:(fun v=>ppavIncidenceGTarget r n v s i)=(fun _=>0):=by funext v;simp [ppavIncidenceGTarget,h]
    rw [he];simp [d5RectD]

private theorem ppavMidGTarget_deck (r n:Fin 6) (v:PV) (L:LL):
    ppavIncidenceGTarget r n (v+ppavZCoord L.val)*ppavJE10 L v=ppavJ6 L*ppavIncidenceGTarget r n v := by
  simp only [ppavIncidenceGTarget_eq]
  calc
    _ = ppavIncidenceBProjector r*ppavG0 (v+ppavZCoord L.val)*
      (ppavIncidenceAProjector n*ppavJE10 L v) := by simp only [Matrix.mul_assoc]
    _ = ppavIncidenceBProjector r*(ppavG0 (v+ppavZCoord L.val)*ppavJE10 L v)*
      ppavIncidenceAProjector n := by rw [ppavIncidenceAProjector_comm];simp only [Matrix.mul_assoc]
    _ = ppavIncidenceBProjector r*(ppavJ6 L*ppavG0 v)*ppavIncidenceAProjector n := by
      rw [ppavG0_intertwine_JE10]
    _ = _ := by rw [←Matrix.mul_assoc (ppavIncidenceBProjector r),ppavIncidenceBProjector_comm];simp only [Matrix.mul_assoc]

private theorem ppavMidRaw_offrow (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i≠n) (s:Fin 6) (v:PV):
    ppavIncidenceRawOf r n v i s=0 := by
  unfold ppavIncidenceRawOf
  split <;> simp [ppavIncidenceRaw4,ppavIncidenceRaw2,ppavIncidenceRawBlock_entry,hi]

private theorem ppavMidRaw_GTarget_support (r m n:Fin 6) (v:PV) (i j:Fin 10)
    (h:d5BlockLabel i≠m∨d5BlockLabel j≠n):
    (ppavIncidenceRawOf r m v*ppavIncidenceGTarget r n v) i j=0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro s _
  rcases h with hi|hj
  · rw [ppavMidRaw_offrow r m i hi s v,zero_mul]
  · simp [ppavIncidenceGTarget,hj]

private theorem ppavMidRaw_GTarget_diag (r n:Fin 6) (v:PV) (i:Fin 10) (hi:d5BlockLabel i=n):
    (ppavIncidenceRawOf r n v*ppavIncidenceGTarget r n v) i i=
      (ppavIncidenceRawOf r n v*ppavG0 v) i i := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h:s=r
  · subst s;simp [ppavIncidenceGTarget,hi]
  · simp [ppavIncidenceRawOf_offcol r n s h v i]

private theorem ppavMidRaw_G_decomp (r m:Fin 6) (v:PV):
    ppavIncidenceRawOf r m v*ppavG0 v=
      ppavIncidenceRawOf r m v*ppavIncidenceGTarget r r v+
      ppavIncidenceRawOf r m v*ppavIncidenceGTarget r (d5NodeNext r) v := by
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h:s=r
  · subst s
    have hn:r≠d5NodeNext r:=by fin_cases r <;> decide
    by_cases h0:d5BlockLabel j=r
    · have h1:d5BlockLabel j≠d5NodeNext r:=fun hh=>hn (h0.symm.trans hh)
      simp [ppavIncidenceGTarget,h0,h1,hn,Ne.symm hn]
    · by_cases h1:d5BlockLabel j=d5NodeNext r
      · simp [ppavIncidenceGTarget,h0,h1,hn,Ne.symm hn]
      · simp [ppavIncidenceGTarget,h0,h1,ppavG0_off_incidence r j h0 h1 v]
  · simp [ppavIncidenceRawOf_offcol r m s h v i]

private theorem ppavMidTraceOf_A4 (r n:Fin 6) (hd:d5RectDegree n=4) (v:PV):
    (ppavIncidenceTraceOf r n).val v=
      (ppavIncidenceRawOf r n v*ppavIncidenceGTarget r n v) (d5RowStart n) (d5RowStart n) := by
  rw [ppavMidRaw_GTarget_diag r n v _ (d5RowStart_label n)]
  simpa [ppavIncidenceTraceOf,ppavIncidenceRawOf,hd] using ppavIncidenceRaw4Trace_A_value r n v

private theorem ppavMidTraceOf_A2 (r n:Fin 6) (hd:d5RectDegree n=2) (v:PV):
    (ppavIncidenceTraceOf r n).val v=
      (ppavIncidenceRawOf r n v*ppavIncidenceGTarget r n v) (d5RowPairIndex n 0) (d5RowPairIndex n 0)+
      (ppavIncidenceRawOf r n v*ppavIncidenceGTarget r n v) (d5RowPairIndex n 1) (d5RowPairIndex n 1) := by
  rw [ppavMidRaw_GTarget_diag r n v _ (d5RowPairIndex_label n hd 0),
    ppavMidRaw_GTarget_diag r n v _ (d5RowPairIndex_label n hd 1)]
  have hn:d5RectDegree n≠4:=by rw [hd];decide
  simpa [ppavIncidenceTraceOf,ppavIncidenceRawOf,hn] using ppavIncidenceRaw2Trace_A_value r n hd v

private theorem ppavMidRaw_GTarget_deck (r m n:Fin 6) (v:PV) (L:LL):
    (ppavIncidenceRawOf r m (v+ppavZCoord L.val)*ppavIncidenceGTarget r n (v+ppavZCoord L.val))*
      ppavJE10 L v=ppavJE10 L v*(ppavIncidenceRawOf r m v*ppavIncidenceGTarget r n v) := by
  rw [Matrix.mul_assoc,ppavMidGTarget_deck,←Matrix.mul_assoc,ppavIncidenceRawOf_deck,Matrix.mul_assoc]

private theorem ppavMidRaw_GTarget_inactive (r m n:Fin 6) (a:Fin 3)
    (ha:a≠d5ProbeDir m) (v:PV):
    ppavRectMatrixD a (fun v=>ppavIncidenceRawOf r m v*ppavIncidenceGTarget r n v) v=0 := by
  rw [ppavRectMatrixD_mul _ _ _ _
    (fun i s=>(ppavIncidenceRawOf_smooth r m i s).differentiable (by simp) v)
    (fun s i=>(ppavMidGTarget_smooth r n s i).differentiable (by simp) v),
    ppavIncidenceRawOf_inactive r m a ha,ppavMidGTarget_D]
  simp

end
end TruthMines.Results.WeakSemiregularityObstruction
