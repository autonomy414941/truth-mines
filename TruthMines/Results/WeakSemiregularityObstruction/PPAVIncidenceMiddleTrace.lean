module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatThetaEnd
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatNodeEnd
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M₀" => ppavFixedRectSections (0 : Fin 3 → ℤ)

private theorem ppavMidNext_ne (r:Fin 6):r≠d5NodeNext r:=by fin_cases r <;> decide
private theorem ppavMidAxis_next_ne (r:Fin 6):d5ProbeDir r≠d5ProbeDir (d5NodeNext r):=by
  fin_cases r <;> decide

private theorem ppavMidScale4 (n:Fin 6) (hd:d5RectDegree n=4):d5BlockScale n=1 := by
  fin_cases n <;> (try norm_num [d5RectDegree] at hd) <;> norm_num [d5BlockScale]

private theorem ppavMidScale2 (n:Fin 6) (hd:d5RectDegree n=2):d5BlockScale n=(1/2:ℂ) := by
  fin_cases n <;> (try norm_num [d5RectDegree] at hd) <;> norm_num [d5BlockScale]

private def ppavMidTarget (r:Fin 6):MidA :=
  d5BlockScale (d5NodeNext r) • ppavIncidenceAProjector (d5NodeNext r) -
    d5BlockScale r • ppavIncidenceAProjector r

private theorem ppavMidTarget_value (r:Fin 6) (i:Fin 10):
    ppavMidTarget r i i=
      (if d5BlockLabel i=d5NodeNext r then d5BlockScale (d5NodeNext r) else 0)-
      (if d5BlockLabel i=r then d5BlockScale r else 0) := by
  unfold ppavMidTarget ppavIncidenceAProjector
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
  by_cases h0:d5BlockLabel i=r <;> by_cases h1:d5BlockLabel i=d5NodeNext r <;> simp [h0,h1]

private theorem ppavMidTarget_off (r:Fin 6) (i j:Fin 10) (h:i≠j):ppavMidTarget r i j=0 := by
  unfold ppavMidTarget ppavIncidenceAProjector
  simp [Matrix.sub_apply,Matrix.smul_apply,Matrix.diagonal_apply,h]

private theorem ppavMidTarget_comm (r:Fin 6) (L:LL) (v:PV):
    ppavMidTarget r*ppavJE10 L v=ppavJE10 L v*ppavMidTarget r := by
  unfold ppavMidTarget
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    ppavIncidenceAProjector_comm,ppavIncidenceAProjector_comm]

private def ppavMidSelf (r n:Fin 6) (v:PV):MidA :=
  ppavIncidenceRawOf r n v*ppavIncidenceGTarget r n v

private theorem ppavMidSelf_smooth (r n:Fin 6):ppavMidSmooth (ppavMidSelf r n) :=
  ppavMidSmooth_mul _ _ (ppavIncidenceRawOf_smooth r n) (ppavMidGTarget_smooth r n)

private theorem ppavMidSelf_deck (r n:Fin 6):ppavAFlatEquivariant (ppavMidSelf r n) :=
  fun v L=>ppavMidRaw_GTarget_deck r n n v L

private theorem ppavMidSelf_diag (r n:Fin 6) (v:PV):ppavAFlatDiagonal (ppavMidSelf r n v) := by
  intro i j h
  by_cases hi:d5BlockLabel i=n
  · exact ppavMidRaw_GTarget_support r n n v i j (Or.inr (fun hj=>h (hi.trans hj.symm)))
  · exact ppavMidRaw_GTarget_support r n n v i j (Or.inl hi)

private def ppavMidAResidual (r:Fin 6) (v:PV):MidA :=
  ppavMidTarget r-(ppavMidSelf r (d5NodeNext r) v-ppavMidSelf r r v)

private theorem ppavMidAResidual_smooth (r:Fin 6):ppavMidSmooth (ppavMidAResidual r) :=
  ppavMidSmooth_sub _ _ (fun _ _=>contDiff_const)
    (ppavMidSmooth_sub _ _ (ppavMidSelf_smooth r _) (ppavMidSelf_smooth r r))

private theorem ppavMidAResidual_deck (r:Fin 6):ppavAFlatEquivariant (ppavMidAResidual r) := by
  intro v L
  unfold ppavMidAResidual
  rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,ppavMidTarget_comm,
    ppavMidSelf_deck,ppavMidSelf_deck]

private theorem ppavMidAResidual_diag (r:Fin 6) (v:PV):ppavAFlatDiagonal (ppavMidAResidual r v) := by
  intro i j h
  unfold ppavMidAResidual
  rw [Matrix.sub_apply,Matrix.sub_apply,ppavMidTarget_off r i j (fun hh=>h (congrArg d5BlockLabel hh)),
    ppavMidSelf_diag r _ v i j h,ppavMidSelf_diag r r v i j h]
  simp

private theorem ppavMidAResidual_inactive (r:Fin 6) (a:Fin 3) (v:PV)
    (ha:a≠d5ProbeDir r) (hb:a≠d5ProbeDir (d5NodeNext r)):
    ppavRectMatrixD a (ppavMidAResidual r) v=0 := by
  unfold ppavMidAResidual
  rw [ppavMidD_sub (fun _=>ppavMidTarget r) _ (fun _ _=>contDiff_const)
    (ppavMidSmooth_sub _ _ (ppavMidSelf_smooth r _) (ppavMidSelf_smooth r r)),
    ppavMidD_sub _ _ (ppavMidSelf_smooth r _) (ppavMidSelf_smooth r r),
    ppavMidD_const]
  unfold ppavMidSelf
  rw [ppavMidRaw_GTarget_inactive _ _ _ _ hb,ppavMidRaw_GTarget_inactive _ _ _ _ ha]
  simp

private theorem ppavMidSelf_offdiag_entry (r n:Fin 6) (v:PV) (i:Fin 10) (hi:d5BlockLabel i≠n):
    ppavMidSelf r n v i i=0 :=
  ppavMidRaw_GTarget_support r n n v i i (Or.inl hi)

private theorem ppavMidAResidual_mean1 (r t:Fin 6) (hd:d5RectDegree t=4) (c:ℂ):
    ppavTraceMean 0 1 2 (ppavAFlatTrace1 (fun v=>c • ppavMidAResidual r v)
      (ppavMidSmooth_smul _ c (ppavMidAResidual_smooth r))
      (by intro v L;rw [Matrix.smul_mul,Matrix.mul_smul,ppavMidAResidual_deck]) t hd)=0 := by
  let F:=ppavAFlatTrace1 (fun v=>c • ppavMidAResidual r v)
      (ppavMidSmooth_smul _ c (ppavMidAResidual_smooth r))
      (by intro v L;rw [Matrix.smul_mul,Matrix.mul_smul,ppavMidAResidual_deck]) t hd
  change ppavTraceMean 0 1 2 F=0
  by_cases h1:t=d5NodeNext r
  · subst t
    have hn:=ppavMidNext_ne r
    have he:F=c • (ppavTraceConst 1-ppavIncidenceTraceOf r (d5NodeNext r)) := by
      apply Subtype.ext;funext v
      rw [show F.val v=(c • ppavMidAResidual r v :MidA) (d5RowStart (d5NodeNext r)) (d5RowStart (d5NodeNext r))
        from rfl,Matrix.smul_apply,smul_eq_mul,ppavMidAResidual,Matrix.sub_apply,Matrix.sub_apply,
        ppavMidTarget_value,d5RowStart_label,ppavMidScale4 _ hd,
        ppavMidSelf_offdiag_entry r r v _ (by rw [d5RowStart_label];exact Ne.symm hn)]
      change _=c*(1-(ppavIncidenceTraceOf r (d5NodeNext r)).val v)
      rw [show ppavMidSelf r (d5NodeNext r) v (d5RowStart (d5NodeNext r)) (d5RowStart (d5NodeNext r))=
        (ppavIncidenceTraceOf r (d5NodeNext r)).val v from (ppavMidTraceOf_A4 r _ hd v).symm]
      simp [hn,Ne.symm hn]
    rw [he,map_smul,map_sub,ppavTraceMean_const,ppavIncidenceTraceOf_mean r _ (Or.inr rfl),sub_self,smul_zero]
  · by_cases h0:t=r
    · subst t
      have hn:=ppavMidNext_ne r
      have he:F=c • (ppavIncidenceTraceOf r r-ppavTraceConst 1) := by
        apply Subtype.ext;funext v
        rw [show F.val v=(c • ppavMidAResidual r v:MidA) (d5RowStart r) (d5RowStart r) from rfl,
          Matrix.smul_apply,smul_eq_mul,ppavMidAResidual,Matrix.sub_apply,Matrix.sub_apply,
          ppavMidTarget_value,d5RowStart_label,ppavMidScale4 _ hd,
          ppavMidSelf_offdiag_entry r (d5NodeNext r) v _ (by rw [d5RowStart_label];exact hn)]
        change _=c*((ppavIncidenceTraceOf r r).val v-1)
        rw [show ppavMidSelf r r v (d5RowStart r) (d5RowStart r)=(ppavIncidenceTraceOf r r).val v
          from (ppavMidTraceOf_A4 r r hd v).symm]
        simp only [ite_eq_right hn,ite_true];ring
      rw [he,map_smul,map_sub,ppavTraceMean_const,ppavIncidenceTraceOf_mean r r (Or.inl rfl),sub_self,smul_zero]
    · have he:F=0:=by
        apply Subtype.ext;funext v
        rw [show F.val v=(c • ppavMidAResidual r v:MidA) (d5RowStart t) (d5RowStart t) from rfl,
          Matrix.smul_apply,smul_eq_mul,ppavMidAResidual,Matrix.sub_apply,Matrix.sub_apply,
          ppavMidTarget_value,d5RowStart_label,
          ppavMidSelf_offdiag_entry r (d5NodeNext r) v _ (by rw [d5RowStart_label];exact h1),
          ppavMidSelf_offdiag_entry r r v _ (by rw [d5RowStart_label];exact h0)]
        simp [h1,h0]
      rw [he,map_zero]

private theorem ppavMidAResidual_mean2 (r t:Fin 6) (hd:d5RectDegree t=2) (c:ℂ):
    ppavTraceMean 0 1 2 (ppavAFlatTrace2 (fun v=>c • ppavMidAResidual r v)
      (ppavMidSmooth_smul _ c (ppavMidAResidual_smooth r))
      (by intro v L;rw [Matrix.smul_mul,Matrix.mul_smul,ppavMidAResidual_deck]) t hd)=0 := by
  let F:=ppavAFlatTrace2 (fun v=>c • ppavMidAResidual r v)
      (ppavMidSmooth_smul _ c (ppavMidAResidual_smooth r))
      (by intro v L;rw [Matrix.smul_mul,Matrix.mul_smul,ppavMidAResidual_deck]) t hd
  change ppavTraceMean 0 1 2 F=0
  have hval (v:PV): F.val v=c*((
      ppavMidTarget r (d5RowPairIndex t 0) (d5RowPairIndex t 0) +
      ppavMidTarget r (d5RowPairIndex t 1) (d5RowPairIndex t 1))-
      ((ppavMidSelf r (d5NodeNext r) v (d5RowPairIndex t 0) (d5RowPairIndex t 0)+
        ppavMidSelf r (d5NodeNext r) v (d5RowPairIndex t 1) (d5RowPairIndex t 1))-
      (ppavMidSelf r r v (d5RowPairIndex t 0) (d5RowPairIndex t 0)+
        ppavMidSelf r r v (d5RowPairIndex t 1) (d5RowPairIndex t 1))))/2 := by
    change ((c • ppavMidAResidual r v:MidA) (d5RowPairIndex t 0) (d5RowPairIndex t 0)+
      (c • ppavMidAResidual r v:MidA) (d5RowPairIndex t 1) (d5RowPairIndex t 1))/2=_
    simp only [Matrix.smul_apply,smul_eq_mul,ppavMidAResidual,Matrix.sub_apply]
    ring
  by_cases h1:t=d5NodeNext r
  · subst t
    have hn:=ppavMidNext_ne r
    have he:F=c • ((1/2:ℂ) • (ppavTraceConst 1-ppavIncidenceTraceOf r (d5NodeNext r))) := by
      apply Subtype.ext;funext v
      rw [hval,ppavMidTarget_value,ppavMidTarget_value,d5RowPairIndex_label _ hd 0,d5RowPairIndex_label _ hd 1,
        ppavMidScale2 _ hd,
        ppavMidSelf_offdiag_entry r r v _ (by rw [d5RowPairIndex_label _ hd 0];exact Ne.symm hn),
        ppavMidSelf_offdiag_entry r r v _ (by rw [d5RowPairIndex_label _ hd 1];exact Ne.symm hn)]
      unfold ppavMidSelf
      rw [←ppavMidTraceOf_A2 r _ hd v]
      change _=c*((1/2:ℂ)*(1-(ppavIncidenceTraceOf r (d5NodeNext r)).val v))
      simp only [ite_eq_right (Ne.symm hn),ite_true];ring
    rw [he,map_smul,map_smul,map_sub,ppavTraceMean_const,ppavIncidenceTraceOf_mean r _ (Or.inr rfl)]
    simp
  · by_cases h0:t=r
    · subst t
      have hn:=ppavMidNext_ne r
      have he:F=c • ((1/2:ℂ) • (ppavIncidenceTraceOf r r-ppavTraceConst 1)) := by
        apply Subtype.ext;funext v
        rw [hval,ppavMidTarget_value,ppavMidTarget_value,d5RowPairIndex_label _ hd 0,d5RowPairIndex_label _ hd 1,
          ppavMidScale2 _ hd,
          ppavMidSelf_offdiag_entry r (d5NodeNext r) v _ (by rw [d5RowPairIndex_label _ hd 0];exact hn),
          ppavMidSelf_offdiag_entry r (d5NodeNext r) v _ (by rw [d5RowPairIndex_label _ hd 1];exact hn)]
        unfold ppavMidSelf
        rw [←ppavMidTraceOf_A2 r r hd v]
        change _=c*((1/2:ℂ)*((ppavIncidenceTraceOf r r).val v-1))
        simp only [ite_eq_right hn,ite_true];ring
      rw [he,map_smul,map_smul,map_sub,ppavTraceMean_const,ppavIncidenceTraceOf_mean r r (Or.inl rfl)]
      simp
    · have he:F=0:=by
        apply Subtype.ext;funext v
        rw [hval,ppavMidTarget_value,ppavMidTarget_value,d5RowPairIndex_label _ hd 0,d5RowPairIndex_label _ hd 1,
          ppavMidSelf_offdiag_entry r (d5NodeNext r) v _ (by rw [d5RowPairIndex_label _ hd 0];exact h1),
          ppavMidSelf_offdiag_entry r (d5NodeNext r) v _ (by rw [d5RowPairIndex_label _ hd 1];exact h1),
          ppavMidSelf_offdiag_entry r r v _ (by rw [d5RowPairIndex_label _ hd 0];exact h0),
          ppavMidSelf_offdiag_entry r r v _ (by rw [d5RowPairIndex_label _ hd 1];exact h0)]
        simp [h1,h0]
      rw [he,map_zero]

end
end TruthMines.Results.WeakSemiregularityObstruction
