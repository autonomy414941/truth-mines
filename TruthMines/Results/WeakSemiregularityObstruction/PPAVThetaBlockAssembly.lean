module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVRankTwoFlatEnd
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatDeckCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatRectCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# The six actual theta component blocks

The cohomology representatives of the scalar and rank-two blocks are
extracted from, and assembled back into, the original ten-dimensional
automorphy cocycle. No independent bundle or block-diagonal model is used.
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
private abbrev FlatMatA := Matrix (Fin 10) (Fin 10) ℂ
private abbrev FlatMat2 := Matrix (Fin 2) (Fin 2) ℂ

private abbrev ppavAFlatEquivariant (A:PV→FlatMatA) : Prop :=
  ∀ (v:PV) (L:LL),A (v+ppavZCoord L.val)*ppavJE10 L v=ppavJE10 L v*A v

private abbrev ppavAFlatDiagonal (A:FlatMatA) : Prop :=
  ∀ i j,d5BlockLabel i≠d5BlockLabel j→A i j=0

private def ppavAExtract1 (n:Fin 6) (A:FlatMatA):ℂ :=
  A (d5RowStart n) (d5RowStart n)

private def ppavAExtract2 (n:Fin 6) (A:FlatMatA):FlatMat2 :=
  fun i j=>A (d5RowPairIndex n i) (d5RowPairIndex n j)

private theorem ppavAFlat_mul_entry_right (A B:FlatMatA) (hB:ppavAFlatDiagonal B)
    (i j:Fin 10) (n:Fin 6) (hj:d5BlockLabel j=n):
    (A*B) i j=∑ k∈Finset.univ.filter (fun k:Fin 10=>d5BlockLabel k=n),A i k*B k j := by
  rw [Matrix.mul_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk:d5BlockLabel k=n
  · simp [hk]
  · simp [hk,hB k j (fun h=>hk (h.trans hj))]

private theorem ppavAFlat_mul_entry_left (A B:FlatMatA) (hA:ppavAFlatDiagonal A)
    (i j:Fin 10) (n:Fin 6) (hi:d5BlockLabel i=n):
    (A*B) i j=∑ k∈Finset.univ.filter (fun k:Fin 10=>d5BlockLabel k=n),A i k*B k j := by
  rw [Matrix.mul_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk:d5BlockLabel k=n
  · simp [hk]
  · simp [hk,hA i k (fun h=>hk (h.symm.trans hi))]

private theorem ppavAExtract1_mul_right (n:Fin 6) (hd:d5RectDegree n=4)
    (A B:FlatMatA) (hB:ppavAFlatDiagonal B):
    ppavAExtract1 n (A*B)=ppavAExtract1 n A*ppavAExtract1 n B := by
  unfold ppavAExtract1
  rw [ppavAFlat_mul_entry_right A B hB _ _ n (d5RowStart_label n),ppavBlockFilter4 n hd,
    Finset.sum_singleton]

private theorem ppavAExtract1_mul_left (n:Fin 6) (hd:d5RectDegree n=4)
    (A B:FlatMatA) (hA:ppavAFlatDiagonal A):
    ppavAExtract1 n (A*B)=ppavAExtract1 n A*ppavAExtract1 n B := by
  unfold ppavAExtract1
  rw [ppavAFlat_mul_entry_left A B hA _ _ n (d5RowStart_label n),ppavBlockFilter4 n hd,
    Finset.sum_singleton]

private theorem ppavAExtract2_mul_right (n:Fin 6) (hd:d5RectDegree n=2)
    (A B:FlatMatA) (hB:ppavAFlatDiagonal B):
    ppavAExtract2 n (A*B)=ppavAExtract2 n A*ppavAExtract2 n B := by
  ext i j
  change (A*B) (d5RowPairIndex n i) (d5RowPairIndex n j)=_
  rw [ppavAFlat_mul_entry_right A B hB _ _ n (d5RowPairIndex_label n hd j),
    ppavBlockFilter2 n hd,Finset.sum_pair (show d5RowPairIndex n 0≠d5RowPairIndex n 1 by
      fin_cases n <;> decide),Matrix.mul_apply,Fin.sum_univ_two]
  rfl

private theorem ppavAExtract2_mul_left (n:Fin 6) (hd:d5RectDegree n=2)
    (A B:FlatMatA) (hA:ppavAFlatDiagonal A):
    ppavAExtract2 n (A*B)=ppavAExtract2 n A*ppavAExtract2 n B := by
  ext i j
  change (A*B) (d5RowPairIndex n i) (d5RowPairIndex n j)=_
  rw [ppavAFlat_mul_entry_left A B hA _ _ n (d5RowPairIndex_label n hd i),
    ppavBlockFilter2 n hd,Finset.sum_pair (show d5RowPairIndex n 0≠d5RowPairIndex n 1 by
      fin_cases n <;> decide),Matrix.mul_apply,Fin.sum_univ_two]
  rfl

private theorem ppavAExtract1_J (n:Fin 6) (hd:d5RectDegree n=4) (L:LL) (v:PV) :
    ppavAExtract1 n (ppavJE10 L v)=
      ppavBlock1 (ppavPBaseEB n L) (d5BlockAlpha n) (v (d5ProbeDir n))
        (ppavLatticeS L (d5ProbeDir n)) 0 0 := by
  fin_cases n <;> first | rfl | norm_num [d5RectDegree] at hd

private theorem ppavAExtract2_J (n:Fin 6) (hd:d5RectDegree n=2) (L:LL) (v:PV) :
    ppavAExtract2 n (ppavJE10 L v)=
      ppavBlock2 (ppavPBaseEB n L) (v (d5ProbeDir n))
        (ppavLatticeM L (d5ProbeDir n)) (ppavLatticeS L (d5ProbeDir n)) := by
  fin_cases n <;> first | (ext i j;fin_cases i <;> fin_cases j <;> rfl) | norm_num [d5RectDegree] at hd

private theorem ppavAExtract1_J_ne (n:Fin 6) (hd:d5RectDegree n=4) (L:LL) (v:PV):
    ppavAExtract1 n (ppavJE10 L v)≠0 := by
  rw [ppavAExtract1_J n hd]
  exact Complex.exp_ne_zero _

private theorem ppavAExtract1_deck (A:PV→FlatMatA) (hA:ppavAFlatEquivariant A)
    (n:Fin 6) (hd:d5RectDegree n=4) (L:LL) (v:PV) :
    ppavAExtract1 n (A (v+ppavZCoord L.val))=ppavAExtract1 n (A v) := by
  have h:=congrArg (ppavAExtract1 n) (hA v L)
  rw [ppavAExtract1_mul_right n hd _ _ (ppavIncidenceJE10_offlabel L v),
    ppavAExtract1_mul_left n hd _ _ (ppavIncidenceJE10_offlabel L v),mul_comm (ppavAExtract1 n (ppavJE10 L v))] at h
  exact mul_right_cancel₀ (ppavAExtract1_J_ne n hd L v) h

private theorem ppavAExtract2_deck (A:PV→FlatMatA) (hA:ppavAFlatEquivariant A)
    (n:Fin 6) (hd:d5RectDegree n=2) :
    ppavRankTwoEquivariant (d5ProbeDir n) (ppavPBaseEB n) (fun v=>ppavAExtract2 n (A v)) := by
  intro L v
  have h:=congrArg (ppavAExtract2 n) (hA v L)
  rw [ppavAExtract2_mul_right n hd _ _ (ppavIncidenceJE10_offlabel L v),
    ppavAExtract2_mul_left n hd _ _ (ppavIncidenceJE10_offlabel L v),
    ppavAExtract2_J n hd] at h
  exact h

private def ppavAAssemble (a0:ℂ) (a1 a2:FlatMat2) (a3:ℂ) (a4 a5:FlatMat2):FlatMatA :=
  Matrix.reindex ppavBlock10Equiv ppavBlock10Equiv
    (Matrix.fromBlocks (Matrix.fromBlocks (Matrix.fromBlocks (!![a0]) 0 0 a1) 0 0
      (Matrix.fromBlocks a2 0 0 (!![a3]))) 0 0 (Matrix.fromBlocks a4 0 0 a5))

private theorem ppavAAssemble_mul (a0:ℂ) (a1 a2:FlatMat2) (a3:ℂ) (a4 a5:FlatMat2)
    (b0:ℂ) (b1 b2:FlatMat2) (b3:ℂ) (b4 b5:FlatMat2) :
    ppavAAssemble a0 a1 a2 a3 a4 a5 * ppavAAssemble b0 b1 b2 b3 b4 b5 =
      ppavAAssemble (a0*b0) (a1*b1) (a2*b2) (a3*b3) (a4*b4) (a5*b5) := by
  have H (a b:ℂ): (!![a]:Matrix (Fin 1) (Fin 1) ℂ)*(!![b])=!![a*b]:=by
    ext i j;fin_cases i;fin_cases j;simp [Matrix.mul_apply,Fin.sum_univ_one]
  unfold ppavAAssemble
  simp only [Matrix.reindex_apply,Matrix.submatrix_mul_equiv,Matrix.fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,H]

private theorem ppavAAssemble_extract (A:FlatMatA) (hA:ppavAFlatDiagonal A):
    ppavAAssemble (ppavAExtract1 0 A) (ppavAExtract2 1 A) (ppavAExtract2 2 A)
      (ppavAExtract1 3 A) (ppavAExtract2 4 A) (ppavAExtract2 5 A)=A := by
  ext i j
  obtain ⟨p,rfl⟩:=ppavBlock10Equiv.surjective i
  obtain ⟨q,rfl⟩:=ppavBlock10Equiv.surjective j
  rcases p with (((p|p)|(p|p))|(p|p)) <;>
    rcases q with (((q|q)|(q|q))|(q|q)) <;>
    fin_cases p <;> fin_cases q <;>
    first | rfl | exact (hA _ _ (by decide)).symm

private theorem ppavAAssemble_diagonal (a0:ℂ) (a1 a2:FlatMat2) (a3:ℂ) (a4 a5:FlatMat2):
    ppavAFlatDiagonal (ppavAAssemble a0 a1 a2 a3 a4 a5) := by
  intro i j h
  obtain ⟨p,rfl⟩:=ppavBlock10Equiv.surjective i
  obtain ⟨q,rfl⟩:=ppavBlock10Equiv.surjective j
  rcases p with (((p|p)|(p|p))|(p|p)) <;>
    rcases q with (((q|q)|(q|q))|(q|q)) <;>
    fin_cases p <;> fin_cases q <;>
    first | rfl | exact False.elim (h (by decide))

private theorem ppavAAssemble_sub (a0:ℂ) (a1 a2:FlatMat2) (a3:ℂ) (a4 a5:FlatMat2)
    (b0:ℂ) (b1 b2:FlatMat2) (b3:ℂ) (b4 b5:FlatMat2) :
    ppavAAssemble a0 a1 a2 a3 a4 a5 - ppavAAssemble b0 b1 b2 b3 b4 b5 =
      ppavAAssemble (a0-b0) (a1-b1) (a2-b2) (a3-b3) (a4-b4) (a5-b5) := by
  ext i j
  obtain ⟨p,rfl⟩:=ppavBlock10Equiv.surjective i
  obtain ⟨q,rfl⟩:=ppavBlock10Equiv.surjective j
  rcases p with (((p|p)|(p|p))|(p|p)) <;>
    rcases q with (((q|q)|(q|q))|(q|q)) <;>
    fin_cases p <;> fin_cases q <;>
    first | rfl | (change (0:ℂ)-0=0;rw [sub_zero])

private theorem ppavAAssemble_smooth (f0:PV→ℂ) (f1 f2:PV→FlatMat2) (f3:PV→ℂ) (f4 f5:PV→FlatMat2)
    (h0:ContDiff ℝ ∞ f0) (h1:∀ i j,ContDiff ℝ ∞ (fun v=>f1 v i j))
    (h2:∀ i j,ContDiff ℝ ∞ (fun v=>f2 v i j)) (h3:ContDiff ℝ ∞ f3)
    (h4:∀ i j,ContDiff ℝ ∞ (fun v=>f4 v i j)) (h5:∀ i j,ContDiff ℝ ∞ (fun v=>f5 v i j))
    (i j:Fin 10) :
    ContDiff ℝ ∞ (fun v=>ppavAAssemble (f0 v) (f1 v) (f2 v) (f3 v) (f4 v) (f5 v) i j) := by
  obtain ⟨p,rfl⟩:=ppavBlock10Equiv.surjective i
  obtain ⟨q,rfl⟩:=ppavBlock10Equiv.surjective j
  rcases p with (((p|p)|(p|p))|(p|p)) <;>
    rcases q with (((q|q)|(q|q))|(q|q)) <;>
    fin_cases p <;> fin_cases q <;>
    first
    | exact h0
    | exact h1 _ _
    | exact h2 _ _
    | exact h3
    | exact h4 _ _
    | exact h5 _ _
    | exact contDiff_const

private theorem ppavAAssemble_D (f0:PV→ℂ) (f1 f2:PV→FlatMat2) (f3:PV→ℂ) (f4 f5:PV→FlatMat2)
    (a:Fin 3) (v:PV) :
    ppavRectMatrixD a (fun v=>ppavAAssemble (f0 v) (f1 v) (f2 v) (f3 v) (f4 v) (f5 v)) v=
      ppavAAssemble (d5RectD a f0 v) (ppavRectMatrixD a f1 v) (ppavRectMatrixD a f2 v)
        (d5RectD a f3 v) (ppavRectMatrixD a f4 v) (ppavRectMatrixD a f5 v) := by
  ext i j
  obtain ⟨p,rfl⟩:=ppavBlock10Equiv.surjective i
  obtain ⟨q,rfl⟩:=ppavBlock10Equiv.surjective j
  rcases p with (((p|p)|(p|p))|(p|p)) <;>
    rcases q with (((q|q)|(q|q))|(q|q)) <;>
    fin_cases p <;> fin_cases q <;>
    first | rfl | (change d5RectD a (fun _=>0) v=0;simp [d5RectD])

private theorem ppavAAssemble_J (L:LL) (v:PV) :
    ppavAAssemble (ppavAExtract1 0 (ppavJE10 L v)) (ppavAExtract2 1 (ppavJE10 L v))
      (ppavAExtract2 2 (ppavJE10 L v)) (ppavAExtract1 3 (ppavJE10 L v))
      (ppavAExtract2 4 (ppavJE10 L v)) (ppavAExtract2 5 (ppavJE10 L v))=ppavJE10 L v :=
  ppavAAssemble_extract _ (ppavIncidenceJE10_offlabel L v)

private theorem ppavAAssemble_deck (f0:PV→ℂ) (f1 f2:PV→FlatMat2) (f3:PV→ℂ) (f4 f5:PV→FlatMat2)
    (h0:∀ (L:LL) v,f0 (v+ppavZCoord L.val)=f0 v)
    (h1:ppavRankTwoEquivariant (d5ProbeDir 1) (ppavPBaseEB 1) f1)
    (h2:ppavRankTwoEquivariant (d5ProbeDir 2) (ppavPBaseEB 2) f2)
    (h3:∀ (L:LL) v,f3 (v+ppavZCoord L.val)=f3 v)
    (h4:ppavRankTwoEquivariant (d5ProbeDir 4) (ppavPBaseEB 4) f4)
    (h5:ppavRankTwoEquivariant (d5ProbeDir 5) (ppavPBaseEB 5) f5):
    ppavAFlatEquivariant (fun v=>ppavAAssemble (f0 v) (f1 v) (f2 v) (f3 v) (f4 v) (f5 v)) := by
  intro v L
  rw [←ppavAAssemble_J L v]
  rw [ppavAAssemble_mul,ppavAAssemble_mul,h0,h3]
  have h1' := h1 L v
  have h2' := h2 L v
  have h4' := h4 L v
  have h5' := h5 L v
  rw [←ppavAExtract2_J 1 (by decide) L v] at h1'
  rw [←ppavAExtract2_J 2 (by decide) L v] at h2'
  rw [←ppavAExtract2_J 4 (by decide) L v] at h4'
  rw [←ppavAExtract2_J 5 (by decide) L v] at h5'
  rw [h1',h2',h4',h5',mul_comm (f0 v),mul_comm (f3 v)]

end
end TruthMines.Results.WeakSemiregularityObstruction
