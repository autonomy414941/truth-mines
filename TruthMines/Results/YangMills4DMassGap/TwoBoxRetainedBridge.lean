/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoBoxDyadicTail
public import TruthMines.Results.YangMills4DMassGap.ContinuumBarePartitions
import Mathlib.Tactic

/-! # Exact retained and bare partition correspondence

The common extensive factor cancels from the two actual partition
functions. The five-way criterion therefore applies to a
retained family with the stated, exact block-mass identities.
Neither those identities nor the terminal entry is inferred from
a small-field effective-action bound.

The finite boxLogPurity connector requires an actual matching
spatial box. It does not supply the outstanding fixed-spatial-box
entry for an independently chosen continuum scaling sequence. -/

@[expose] public noncomputable section
open Filter Set
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

theorem sun_partitionFunctionG_eq (N:ℕ)(L:Fin 4→ℕ)[∀ i,NeZero (L i)](β:ℝ):
    partitionFunctionG (CompactGraph.sunUnitaryInclusion N) L β=partitionFunction N L β:=by
  rfl

theorem wilsonTwoBoxAlpha_log_difference (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β):
    wilsonTwoBoxAlpha N p hβ=
      2*Real.log (partitionFunction N (Fin.cons p (twoBoxStage p 0)) β)-
        Real.log (partitionFunction N (Fin.cons (2*p) (twoBoxStage p 0)) β):=by
  rw [wilsonTwoBoxAlpha_partition,Real.log_div (pow_ne_zero _ (partitionFunction_pos N _ β).ne')
    (partitionFunction_pos N _ β).ne',Real.log_pow]
  norm_num

theorem wilsonTwoBoxAlpha_eq_boxLogPurity (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β)
    (L:Fin 4→ℕ)[∀ i,NeZero (L i)]
    (hshape:∀ j:Fin 3,L j.succ=2*p):
    wilsonTwoBoxAlpha N p hβ=
      boxLogPurity (CompactGraph.sunUnitaryInclusion N) L β p (NeZero.pos p):=by
  have hdim (t:ℕ) : timeBox L t=Fin.cons t (twoBoxStage p 0):=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [timeBox]
    · simp [timeBox,Fin.succ_ne_zero,twoBoxStage,hshape]
  have hp:0<p:=NeZero.pos p
  have h (t:ℕ)(ht:0<t)[NeZero t]:
      boxPartition (CompactGraph.sunUnitaryInclusion N) L β t ht=
        partitionFunction N (Fin.cons t (twoBoxStage p 0)) β:=by
    let : ∀ i,NeZero (timeBox L t i) := timeBox_neZero L ht
    unfold boxPartition
    rw [sun_partitionFunctionG_eq]
    exact WilsonTransfer.partitionFunction_congr (hdim t) β
  rw [wilsonTwoBoxAlpha_log_difference,boxLogPurity,h p hp,h (2*p) (by omega)]

/-- The exact common extensive contribution cancels before
taking a subsequence. The supplied equations concern the actual
original Wilson partitions at both specified shapes. -/
theorem retainedDefect_eq_wilsonTwoBox (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β)
    (f V Zs Zd:ℝ)
    (hs:partitionFunction N (Fin.cons p (twoBoxStage p 0)) β=Real.exp (f*V)*Zs)
    (hd:partitionFunction N (Fin.cons (2*p) (twoBoxStage p 0)) β=Real.exp (f*(2*V))*Zd):
    2*Real.log Zs-Real.log Zd=wilsonTwoBoxAlpha N p hβ:=by
  have hs0:=partitionFunction_pos N (Fin.cons p (twoBoxStage p 0)) β
  have hd0:=partitionFunction_pos N (Fin.cons (2*p) (twoBoxStage p 0)) β
  rw [hs] at hs0
  rw [hd] at hd0
  have hZs:0<Zs:=pos_of_mul_pos_right hs0 (Real.exp_pos _).le
  have hZd:0<Zd:=pos_of_mul_pos_right hd0 (Real.exp_pos _).le
  rw [wilsonTwoBoxAlpha_log_difference,hs,hd,Real.log_mul (Real.exp_pos _).ne' hZs.ne',
    Real.log_mul (Real.exp_pos _).ne' hZd.ne',Real.log_exp,Real.log_exp]
  ring

theorem retainedWilson_five_conditions (N:ℕ)(P:ℕ→ℕ)[∀ n,NeZero (P n)]
    (β:ℕ→ℝ)(hβ:∀ n,0≤β n)(f V Zs Zd:ℕ→ℕ→ℝ)
    (hs:∀ n k,partitionFunction N (Fin.cons (2^k*P n) (twoBoxStage (2^k*P n) 0)) (β n)=
       Real.exp (f n k*V n k)*Zs n k)
    (hd:∀ n k,partitionFunction N (Fin.cons (2*(2^k*P n)) (twoBoxStage (2^k*P n) 0)) (β n)=
       Real.exp (f n k*(2*V n k))*Zd n k):
    let A:=fun n k=>2*Real.log (Zs n k)-Real.log (Zd n k)
    let B:=compactRetainedDefect A 0
    (DefectCommonEntry B retainedDefectThreshold↔DefectStrictLimsupEntry B retainedDefectThreshold) ∧
    (DefectCommonEntry B retainedDefectThreshold↔DefectSubseqCrossover B retainedDefectThreshold) ∧
    (DefectCommonEntry B retainedDefectThreshold↔DefectSubseqVanishing B) ∧
    (DefectCommonEntry B retainedDefectThreshold↔DefectUniformVanishing B):=by
  have h:(fun n k=>2*Real.log (Zs n k)-Real.log (Zd n k))=
      fun n k=>wilsonTwoBoxAlpha N (2^k*P n) (hβ n):=by
    funext n k
    exact retainedDefect_eq_wilsonTwoBox N _ (hβ n) _ _ _ _ (hs n k) (hd n k)
  rw [h]
  exact wilsonTwoBox_dyadic_five_conditions N P β hβ

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end
