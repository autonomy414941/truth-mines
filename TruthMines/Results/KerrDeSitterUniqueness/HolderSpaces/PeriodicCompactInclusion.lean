/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.LowerCompact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Compact inclusions of the even periodic Hölder spaces

The image of the closed unit ball is sequentially compact in any strictly
lower order at a sub-Lipschitz exponent. The argument uses uniform derivative
jets and the genuine lower-order Hölder convergence, not norm density of
smooth functions in the big Hölder spaces.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped NNReal Topology BoundedContinuousFunction

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {m n : ℕ} {α : ℝ≥0}

/-- The actual order-lowering inclusion on the even periodic subspaces. -/
@[no_expose] def evenPeriodicLowerCLM (hn : m ≤ n) (hα : α ≤ 1) :
    EvenPeriodic2 n α →L[ℝ] EvenPeriodic2 m α :=
  ((BoundedHolder.lowerCLM hn hα).comp
    (evenPeriodicSubmodule2 n α (2*Real.pi)).subtypeL).codRestrict
    (evenPeriodicSubmodule2 m α (2*Real.pi)) fun u => by
      apply (mem_evenPeriodicSubmodule2_iff _ _).2
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        BoundedHolder.lowerCLM_apply]
      let U : EvenPeriodic2 n α := u
      exact ⟨U.period_x,U.period_y,U.even_x,U.even_y⟩

@[simp] theorem evenPeriodicLowerCLM_apply (hn : m ≤ n) (hα : α ≤ 1)
    (u : EvenPeriodic2 n α) (z : ℝ × ℝ) :
    evenPeriodicLowerCLM hn hα u z = u z :=
  BoundedHolder.lowerCLM_apply _ _ _ _

/-- A loss of one derivative gives compactness for the true Hölder norm. -/
theorem isCompactOperator_evenPeriodicLowerCLM_succ (hα : 0 < α) (hα₁ : α < 1) :
    IsCompactOperator (evenPeriodicLowerCLM (Nat.le_succ m) hα₁.le) := by
  let L := evenPeriodicLowerCLM (Nat.le_succ m) hα₁.le
  change IsCompactOperator L.toLinearMap
  apply (isCompactOperator_iff_image_closedBall_subset_compact L.toLinearMap
    (r := 1) one_pos).2
  refine ⟨L '' Metric.closedBall 0 1, IsSeqCompact.isCompact ?_, subset_rfl⟩
  intro x hx
  choose u hu he using hx
  have hb (j : ℕ) : ‖u j‖ ≤ (1:ℝ) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu j
  obtain ⟨v,φ,hφ,hv,hj⟩ := exists_subseq_evenPeriodicJets hα hα₁.le u 1
    (by simpa only [NNReal.coe_one] using hb)
  have hv' : ‖v‖ ≤ (1:ℝ) := by simpa only [NNReal.coe_one] using hv
  refine ⟨L v,⟨v,by simpa only [Metric.mem_closedBall,dist_zero_right] using hv',rfl⟩,
    φ,hφ,?_⟩
  let d (k : ℕ) : BoundedHolder (ℝ × ℝ) ℝ (m+1) α := (u (φ k)).val - v.val
  have hd (k : ℕ) : ‖d k‖ ≤ ((2 : ℝ≥0) : ℝ) := by
    change ‖(u (φ k)).val - v.val‖ ≤ _
    apply (_root_.norm_sub_le _ _).trans
    calc
      _ ≤ (1:ℝ)+1 := add_le_add (show ‖(u (φ k)).val‖ ≤ 1 from hb _)
        (show ‖v.val‖ ≤ 1 from hv')
      _ = ((2 : ℝ≥0) : ℝ) := by norm_num
  have hdj (j : Fin (m+1)) :
      Tendsto (fun k => (d k).val.1 j.castSucc) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 (hj j.castSucc) ε hε
    refine ⟨N,fun k hk => ?_⟩
    have hh := hN k hk
    change dist ((u (φ k)).val.val.1 j.castSucc - v.val.val.1 j.castSucc) 0 < ε
    rw [BoundedContinuousFunction.dist_eq_iSup]
    rw [BoundedContinuousFunction.dist_eq_iSup] at hh
    simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.coe_zero, Pi.zero_apply]
    simpa only [dist_eq_norm, sub_zero] using hh
  have ht := lowerHolder_tendsto_zero hα₁ d 2 hd hdj
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hn := continuous_norm.continuousAt.tendsto.comp ht
  simp only [Function.comp_def, norm_zero] at hn
  have heq (k : ℕ) :
      ‖x (φ k) - L v‖ = ‖(d k).lowerHolder (Nat.le_succ m) hα₁.le‖ := by
    rw [← he (φ k), ← map_sub]
    rfl
  simpa only [Function.comp_apply,heq] using hn

/-- Every strict lowering of the derivative order is compact. -/
theorem isCompactOperator_evenPeriodicLowerCLM (hmn : m < n)
    (hα : 0 < α) (hα₁ : α < 1) :
    IsCompactOperator (evenPeriodicLowerCLM hmn.le hα₁.le) := by
  let A := evenPeriodicLowerCLM (Nat.le_succ m) hα₁.le
  let B := evenPeriodicLowerCLM (Nat.succ_le_of_lt hmn) hα₁.le
  have he : evenPeriodicLowerCLM hmn.le hα₁.le = A.comp B := by
    ext u z
    simp only [A,B,ContinuousLinearMap.comp_apply,evenPeriodicLowerCLM_apply]
  rw [he]
  exact (isCompactOperator_evenPeriodicLowerCLM_succ (m := m) hα hα₁).comp_clm B

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
