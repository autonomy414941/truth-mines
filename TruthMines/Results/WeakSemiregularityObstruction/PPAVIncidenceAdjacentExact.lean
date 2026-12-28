module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidencePositiveRaw
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidencePositiveActive
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Exactness of the genuine opposite-axis incidence product

The positive active one-form has a full-lattice smooth primitive.
Multiplication by the negative incidence form on the other active axis
therefore gives the required exact degree-two EndA matrix cochain.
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

private abbrev AdjMatA := Matrix (Fin 10) (Fin 10) ℂ

private def ppavIncidenceGTarget (r n:Fin 6) (v:PV):PositiveMat :=
  fun s i=>if s=r∧d5BlockLabel i=n then ppavG0 v r i else 0

private theorem ppavIncidenceGTarget_eq (r n:Fin 6) (v:PV):
    ppavIncidenceGTarget r n v=ppavIncidenceBProjector r*ppavG0 v*ppavIncidenceAProjector n := by
  ext s i
  rw [ppavIncidenceBProjector,ppavIncidenceAProjector,Matrix.mul_diagonal,Matrix.diagonal_mul]
  change (if s=r∧d5BlockLabel i=n then ppavG0 v r i else 0)=_
  by_cases h:s=r <;> by_cases hi:d5BlockLabel i=n <;> simp [h,hi]

private theorem ppavPositiveFields4_smooth (r n:Fin 6) (f:M (d5RectBlockDegree n))
    (s:Fin 6) (i:Fin 10):ContDiff ℝ ∞ (ppavPositiveFields4 r n f s i) := by
  by_cases h:s=r∧d5BlockLabel i=n
  · have he:ppavPositiveFields4 r n f s i=f.val:=by funext v;simp [ppavPositiveFields4,h]
    rw [he];exact f.property.1
  · have he:ppavPositiveFields4 r n f s i=(fun _=>0):=by funext v;simp [ppavPositiveFields4,h]
    rw [he];exact contDiff_const

private theorem ppavPositiveFields2_smooth (r n:Fin 6)
    (f:M (d5RectBlockDegree n)×M (d5RectBlockDegree n))
    (s:Fin 6) (i:Fin 10):ContDiff ℝ ∞ (ppavPositiveFields2 r n f s i) := by
  by_cases h:s=r∧d5BlockLabel i=n
  · by_cases hi:i=d5RowPairIndex n 0
    · have he:ppavPositiveFields2 r n f s i=f.1.val:=by funext v;rw [ppavPositiveFields2,ite_eq_left h,ite_eq_left hi]
      rw [he];exact f.1.property.1
    · have he:ppavPositiveFields2 r n f s i=f.2.val:=by funext v;simp [ppavPositiveFields2,h,hi]
      rw [he];exact f.2.property.1
  · have he:ppavPositiveFields2 r n f s i=(fun _=>0):=by funext v;simp [ppavPositiveFields2,h]
    rw [he];exact contDiff_const

private theorem ppavPositiveRaw_entry_active (F:PositiveFields) (hF:∀ r i,ContDiff ℝ ∞ (F r i))
    (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) (f:M (d5RectBlockDegree n))
    (hf:F r i=f.val) (a:Fin 3) (v:PV)
    (hD:D (d5RectBlockDegree n) (fun j=>d5BlockWeight n j (d5NodePointB r)) a f=
      if a=d5ProbeDir n then ppavGBlock r n i hi else 0):
    ppavRectMatrixD a (ppavPositiveRaw F) v r i=
      if a=d5ProbeDir n then ppavG0 v r i else 0 := by
  rw [ppavPositiveRaw_D F hF,hi,hf]
  by_cases ha:a=d5ProbeDir n
  · rw [ite_eq_left ha] at hD ⊢
    have h:=congrArg (fun x:M (d5RectBlockDegree n)=>x.val v) hD
    rw [ppavFixedRectD_apply] at h
    change d5RectD a f.val v+(2*(Real.pi:ℂ)*(d5RectBlockDegree n a:ℂ)*(d5RectY v a:ℂ)+
        d5BlockWeight n a (d5NodePointB r))*f.val v=ppavGNormalized r i v at h
    rw [h,ppavGNormalized_product]
  · rw [ite_eq_right ha] at hD ⊢
    have h:=congrArg (fun x:M (d5RectBlockDegree n)=>x.val v) hD
    rw [ppavFixedRectD_apply] at h
    change d5RectD a f.val v+(2*(Real.pi:ℂ)*(d5RectBlockDegree n a:ℂ)*(d5RectY v a:ℂ)+
        d5BlockWeight n a (d5NodePointB r))*f.val v=0 at h
    rw [h,mul_zero]

private theorem ppavPositiveRaw_entry_zero (F:PositiveFields) (hF:∀ r i,ContDiff ℝ ∞ (F r i))
    (s:Fin 6) (i:Fin 10) (h:F s i=(fun _=>0)) (a:Fin 3) (v:PV):
    ppavRectMatrixD a (ppavPositiveRaw F) v s i=0 := by
  rw [ppavPositiveRaw_D F hF,h]
  simp [d5RectD]

private theorem ppavIncidencePositiveRaw4_exact (r n:Fin 6) (hd:d5RectDegree n=4):
    ∃ Q:PV→PositiveMat,(∀ s i,ContDiff ℝ ∞ (fun v=>Q v s i)) ∧
      (∀ (v:PV) (L:LL),Q (v+ppavZCoord L.val)*ppavJE10 L v=ppavJ6 L*Q v) ∧
      ∀ a v,ppavRectMatrixD a Q v=if a=d5ProbeDir n then ppavIncidenceGTarget r n v else 0 := by
  obtain ⟨w,hw,hD⟩:=ppavIncidencePositive4_active_exact r n hd
  let F:=ppavPositiveFields4 r n w
  have hF:∀ s i,ContDiff ℝ ∞ (F s i):=ppavPositiveFields4_smooth r n w
  refine ⟨ppavPositiveRaw F,ppavPositiveRaw_smooth F hF,
    fun v L=>ppavPositiveRaw_deck F (ppavPositiveFields4_blocks r n hd w hw) v L,fun a v=>?_⟩
  ext s i
  by_cases h:s=r∧d5BlockLabel i=n
  · rcases h with ⟨hs,hi⟩
    subst s
    have hi':i∈Finset.univ.filter (fun i:Fin 10=>d5BlockLabel i=n):=by simp [hi]
    rw [ppavBlockFilter4 n hd,Finset.mem_singleton] at hi'
    subst i
    have hf:F r (d5RowStart n)=w.val:=by funext v;simp [F,ppavPositiveFields4,d5RowStart_label]
    rw [ppavPositiveRaw_entry_active F hF r n _ (d5RowStart_label n) w hf a v (hD a)]
    split <;> simp [ppavIncidenceGTarget,d5RowStart_label]
  · have hz:F s i=(fun _=>0):=by funext v;simp [F,ppavPositiveFields4,h]
    rw [ppavPositiveRaw_entry_zero F hF s i hz]
    split <;> simp [ppavIncidenceGTarget,h]

private theorem ppavIncidencePositiveRaw2_exact (r n:Fin 6) (hd:d5RectDegree n=2):
    ∃ Q:PV→PositiveMat,(∀ s i,ContDiff ℝ ∞ (fun v=>Q v s i)) ∧
      (∀ (v:PV) (L:LL),Q (v+ppavZCoord L.val)*ppavJE10 L v=ppavJ6 L*Q v) ∧
      ∀ a v,ppavRectMatrixD a Q v=if a=d5ProbeDir n then ppavIncidenceGTarget r n v else 0 := by
  obtain ⟨w,hw,hD⟩:=ppavIncidencePositive2_active_exact r n hd
  let F:=ppavPositiveFields2 r n w
  have hF:∀ s i,ContDiff ℝ ∞ (F s i):=ppavPositiveFields2_smooth r n w
  refine ⟨ppavPositiveRaw F,ppavPositiveRaw_smooth F hF,
    fun v L=>ppavPositiveRaw_deck F (ppavPositiveFields2_blocks r n hd w hw) v L,fun a v=>?_⟩
  ext s i
  by_cases h:s=r∧d5BlockLabel i=n
  · rcases h with ⟨hs,hi⟩
    subst s
    have hi':i∈Finset.univ.filter (fun i:Fin 10=>d5BlockLabel i=n):=by simp [hi]
    rw [ppavBlockFilter2 n hd,Finset.mem_insert,Finset.mem_singleton] at hi'
    rcases hi' with h0|h1
    · subst i
      have hf:F r (d5RowPairIndex n 0)=w.1.val:=by
        funext v;simp [F,ppavPositiveFields2,d5RowPairIndex_label n hd 0]
      have hh:=congrArg Prod.fst (hD a)
      have hD0:D (d5RectBlockDegree n) (fun j=>d5BlockWeight n j (d5NodePointB r)) a w.1=
          if a=d5ProbeDir n then ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0) else 0:=by
        by_cases ha:a=d5ProbeDir n
        · rw [ite_eq_left ha] at hh ⊢;exact hh
        · rw [ite_eq_right ha] at hh ⊢;exact hh
      rw [ppavPositiveRaw_entry_active F hF r n _ (d5RowPairIndex_label n hd 0) w.1 hf a v hD0]
      split <;> simp [ppavIncidenceGTarget,d5RowPairIndex_label n hd 0]
    · subst i
      have hn:d5RowPairIndex n 1≠d5RowPairIndex n 0:=by fin_cases n <;> decide
      have hf:F r (d5RowPairIndex n 1)=w.2.val:=by
        funext v;simp [F,ppavPositiveFields2,d5RowPairIndex_label n hd 1,hn]
      have hh:=congrArg Prod.snd (hD a)
      have hD1:D (d5RectBlockDegree n) (fun j=>d5BlockWeight n j (d5NodePointB r)) a w.2=
          if a=d5ProbeDir n then ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1) else 0:=by
        by_cases ha:a=d5ProbeDir n
        · rw [ite_eq_left ha] at hh ⊢;exact hh
        · rw [ite_eq_right ha] at hh ⊢;exact hh
      rw [ppavPositiveRaw_entry_active F hF r n _ (d5RowPairIndex_label n hd 1) w.2 hf a v hD1]
      split <;> simp [ppavIncidenceGTarget,d5RowPairIndex_label n hd 1]
  · have hz:F s i=(fun _=>0):=by funext v;simp [F,ppavPositiveFields2,h]
    rw [ppavPositiveRaw_entry_zero F hF s i hz]
    split <;> simp [ppavIncidenceGTarget,h]

private theorem ppavIncidencePositiveRaw_exact (r n:Fin 6):
    ∃ Q:PV→PositiveMat,(∀ s i,ContDiff ℝ ∞ (fun v=>Q v s i)) ∧
      (∀ (v:PV) (L:LL),Q (v+ppavZCoord L.val)*ppavJE10 L v=ppavJ6 L*Q v) ∧
      ∀ a v,ppavRectMatrixD a Q v=if a=d5ProbeDir n then ppavIncidenceGTarget r n v else 0 := by
  rcases d5ActualCurve_degree_cases n with h|h
  · exact ppavIncidencePositiveRaw4_exact r n h
  · exact ppavIncidencePositiveRaw2_exact r n h

private theorem ppavIncidenceRawOf_smooth (r n:Fin 6) (i:Fin 10) (s:Fin 6):
    ContDiff ℝ ∞ (fun v=>ppavIncidenceRawOf r n v i s) := by
  by_cases hd:d5RectDegree n=4
  · simpa [ppavIncidenceRawOf,hd,ppavIncidenceRaw4] using
      ppavIncidenceRawBlock_smooth r n (ppavIncidenceNormConst4 r n)⁻¹ i s
  · simpa [ppavIncidenceRawOf,hd,ppavIncidenceRaw2] using
      ppavIncidenceRawBlock_smooth r n (ppavIncidenceNormConst2 r n (ppavIncidenceDegree_two n hd))⁻¹ i s

private theorem ppavIncidenceRawOf_deck (r n:Fin 6) (L:LL) (v:PV):
    ppavIncidenceRawOf r n (v+ppavZCoord L.val)*ppavJ6 L=
      ppavJE10 L v*ppavIncidenceRawOf r n v := by
  by_cases hd:d5RectDegree n=4
  · simpa [ppavIncidenceRawOf,hd,ppavIncidenceRaw4] using
      ppavIncidenceRawBlock_deck r n (ppavIncidenceNormConst4 r n)⁻¹ L v
  · simpa [ppavIncidenceRawOf,hd,ppavIncidenceRaw2] using
      ppavIncidenceRawBlock_deck r n (ppavIncidenceNormConst2 r n (ppavIncidenceDegree_two n hd))⁻¹ L v

private theorem ppavIncidenceRawOf_inactive (r n:Fin 6) (a:Fin 3) (ha:a≠d5ProbeDir n) (v:PV):
    ppavRectMatrixD a (ppavIncidenceRawOf r n) v=0 := by
  by_cases hd:d5RectDegree n=4
  · simpa [ppavIncidenceRawOf,hd,ppavIncidenceRaw4] using
      ppavIncidenceRawBlock_inactive r n (ppavIncidenceNormConst4 r n)⁻¹ a ha v
  · simpa [ppavIncidenceRawOf,hd,ppavIncidenceRaw2] using
      ppavIncidenceRawBlock_inactive r n (ppavIncidenceNormConst2 r n (ppavIncidenceDegree_two n hd))⁻¹ a ha v

/-- Exact opposite-axis cochain with the true raw components S and G.
The convention is coefficient + on the ordered pair (active m,active n). -/
private theorem ppavIncidenceAdjacent_exact (r m n:Fin 6) (haxis:d5ProbeDir m≠d5ProbeDir n):
    ∃ W:Fin 3→PV→AdjMatA,(∀ a i j,ContDiff ℝ ∞ (fun v=>W a v i j)) ∧
      (∀ a (v:PV) (L:LL),W a (v+ppavZCoord L.val)*ppavJE10 L v=ppavJE10 L v*W a v) ∧
      ∀ a b v,ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v=
        if a=d5ProbeDir m∧b=d5ProbeDir n then ppavIncidenceRawOf r m v*ppavIncidenceGTarget r n v
        else if a=d5ProbeDir n∧b=d5ProbeDir m then -(ppavIncidenceRawOf r m v*ppavIncidenceGTarget r n v) else 0 := by
  obtain ⟨Q,hQs,hQe,hQd⟩:=ppavIncidencePositiveRaw_exact r n
  let S:=ppavIncidenceRawOf r m
  let W a v:=if a=d5ProbeDir m then -(S v*Q v) else (0:AdjMatA)
  have hS (i:Fin 10) (s:Fin 6):ContDiff ℝ ∞ (fun v=>S v i s):=ppavIncidenceRawOf_smooth r m i s
  have hSQ (i j:Fin 10):ContDiff ℝ ∞ (fun v=>(S v*Q v) i j):=by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun s _=>(hS i s).mul (hQs s j)
  have hWe (v:PV) (L:LL):(S (v+ppavZCoord L.val)*Q (v+ppavZCoord L.val))*ppavJE10 L v=
      ppavJE10 L v*(S v*Q v):=by
    rw [Matrix.mul_assoc,hQe,←Matrix.mul_assoc,ppavIncidenceRawOf_deck,Matrix.mul_assoc]
  have hD (a:Fin 3) (v:PV) (ha:a≠d5ProbeDir m):
      ppavRectMatrixD a (fun v=>S v*Q v) v=
        if a=d5ProbeDir n then S v*ppavIncidenceGTarget r n v else 0:=by
    rw [ppavRectMatrixD_mul a S Q v
      (fun i s=>(hS i s).differentiable (by simp) v) (fun s i=>(hQs s i).differentiable (by simp) v),
      ppavIncidenceRawOf_inactive r m a ha v,hQd]
    split <;> simp
  have hDW (a b:Fin 3) (v:PV) (ha:a≠d5ProbeDir m):
      ppavRectMatrixD a (W b) v=
        if b=d5ProbeDir m∧a=d5ProbeDir n then -(S v*ppavIncidenceGTarget r n v) else 0:=by
    by_cases hb:b=d5ProbeDir m
    · have he:(W b)=(fun v=> -(S v*Q v)):=by funext v;simp [W,hb]
      rw [he]
      have H:ppavRectMatrixD a (fun v=> -(S v*Q v)) v= -ppavRectMatrixD a (fun v=>S v*Q v) v:=by
        ext i j
        change d5RectD a (fun v=> -((S v*Q v) i j)) v= -d5RectD a (fun v=>(S v*Q v) i j) v
        unfold d5RectD
        rw [fderiv_fun_neg]
        simp only [_root_.neg_apply]
        ring
      rw [H,hD a v ha]
      by_cases hn:a=d5ProbeDir n <;> simp [hb,hn]
    · have he:(W b)=(fun _=>0):=by funext v;simp [W,hb]
      rw [he]
      have H:ppavRectMatrixD a (fun _=>0:PV→AdjMatA) v=0:=by
        ext i j;change d5RectD a (fun _=>0) v=0;simp [d5RectD]
      rw [H];simp [hb]
  refine ⟨W,fun a i j=>?_,fun a v L=>?_,fun a b v=>?_⟩
  · by_cases h:a=d5ProbeDir m
    · simpa [W,h,Matrix.neg_apply] using (hSQ i j).neg
    · simp [W,h];exact contDiff_const
  · by_cases h:a=d5ProbeDir m
    · simp [W,h,Matrix.neg_mul,Matrix.mul_neg,hWe]
    · simp [W,h]
  · by_cases ha:a=d5ProbeDir m
    · by_cases hb:b=d5ProbeDir m
      · subst a;subst b;simp [haxis]
      · have he:(W b)=(fun _=>0):=by funext v;simp [W,hb]
        have H:ppavRectMatrixD a (W b) v=0:=by
          rw [he];ext i j;change d5RectD a (fun _=>0) v=0;simp [d5RectD]
        rw [H,hDW b a v hb]
        by_cases hn:b=d5ProbeDir n <;> simp [ha,hb,hn,haxis,S]
    · by_cases hb:b=d5ProbeDir m
      · have he:(W a)=(fun _=>0):=by funext v;simp [W,ha]
        have H:ppavRectMatrixD b (W a) v=0:=by
          rw [he];ext i j;change d5RectD b (fun _=>0) v=0;simp [d5RectD]
        rw [H,hDW a b v ha]
        by_cases hn:a=d5ProbeDir n <;> simp [ha,hb,hn,S,haxis,Ne.symm haxis]
      · rw [hDW a b v ha,hDW b a v hb]
        simp [ha,hb]

end
end TruthMines.Results.WeakSemiregularityObstruction
