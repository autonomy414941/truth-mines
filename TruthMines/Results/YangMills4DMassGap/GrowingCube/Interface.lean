/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.GrowingCube.CubeVarianceBudget
public import TruthMines.Results.YangMills4DMassGap.GrowingCube.SpectralGap

/-! # The native growing-cube interfaces

The two-box tail and the two-period derivative observables refer to
the same partition functions. The stronger first-doubling log-purity
seed implies the exact tail seed, but is not inferred from 0.023 here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.YangMills4DMassGap.GrowingCube

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.RenyiAngle
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open Set

theorem growingLogPurity_eq_twoBoxAlpha (N L:ℕ)[NeZero L] (n:ℕ) {b:ℝ}(hb:0≤b) :
    growingLogPurity N L n b=wilsonTwoBoxAlpha N (2^n*L) hb := by
  rw [growingLogPurity,actualWilsonLogPurity_eq hb,wilsonTwoBoxAlpha]
  unfold logPurity thermalBoxAlpha
  rw [Real.log_div (pow_ne_zero _ ((transfer N (twoBoxStage (2^n*L) 0) hb).pos _ (NeZero.pos _)).ne')
    ((transfer N (twoBoxStage (2^n*L) 0) hb).pos _ (NeZero.pos _)).ne',Real.log_pow]
  norm_num

private theorem strong_seed_exp_upper :
    Real.exp (511/100000:ℝ)<twoBoxPhi (2562/1000000:ℝ) := by
  have h:=Real.exp_bound' (x:=511/100000) (by norm_num) (by norm_num) (n:=7) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h.trans_lt (by norm_num [twoBoxPhi])

/-- The precise stronger log seed in the paper entails its stated
excited relative trace seed, by the actual top-mode inequality. -/
theorem wilsonTwoBoxTail_of_strong_alpha (N p:ℕ)[NeZero p]{b:ℝ}(hb:0≤b)
    (hα:wilsonTwoBoxAlpha N p hb≤(511/100000:ℝ)) :
    wilsonTwoBoxTail N p hb≤(2562/1000000:ℝ) := by
  let T:=transfer N (twoBoxStage p 0) hb
  let i:=wilsonTop N (twoBoxStage p 0) hb
  have hp:=NeZero.pos p
  have hi:=wilsonTop_pos N (twoBoxStage p 0) hb
  have hR:1+T.defect p≤Real.exp (511/100000:ℝ):=by
    rw [←thermalBoxAlpha_exp T hp]
    exact Real.exp_le_exp.mpr hα
  have hy:=T.excess_nonneg hi hp
  have hd:=T.excess_le_defect hi (wilsonTop_max N (twoBoxStage p 0) hb) hp
  have h2:Real.exp (511/100000:ℝ)<2:=strong_seed_exp_upper.trans (by norm_num [twoBoxPhi])
  have hy1:T.excess p i<1:=by linarith only [hR,hd,h2]
  have H:twoBoxPhi (T.excess p i)≤Real.exp (511/100000:ℝ):=(thermal_phi_le_ratio T hi hp).trans hR
  change T.excess p i≤(2562/1000000:ℝ)
  by_contra! h
  have hh:=twoBoxPhi_strictMono (by norm_num : (2562/1000000:ℝ)∈Icc 0 1) ⟨hy,hy1.le⟩ h
  exact (not_lt_of_ge H) (strong_seed_exp_upper.trans hh)

/-- Conditional on the stronger first-doubling log-purity seed, the
original sharp rate holds on every subsequent actual growing cube. -/
theorem growingCube_strong_gap_of_first_alpha (N L:ℕ)[NeZero L]{b:ℝ}(hb:0≤b)
    (hα:growingLogPurity N L 1 b≤(511/100000:ℝ)) (k:ℕ) :
    let p:=2^(k+1)*L
    let m:ℝ:=(Real.log 72+(169/200)*(2:ℝ)^(k+1))/(p:ℝ)
    (169/200:ℝ)/(L:ℝ)<m ∧
    wilsonTwoBoxAlpha N p hb≤(1/36:ℝ)*Real.exp (-(169/200)*(2:ℝ)^(k+1)) ∧
    actualCubeGap N p hb m := by
  rw [growingLogPurity_eq_twoBoxAlpha N L 1 hb] at hα
  change wilsonTwoBoxAlpha N (2*L) hb≤(511/100000:ℝ) at hα
  exact wilson_growingCube_strong_gap N L hb (wilsonTwoBoxTail_of_strong_alpha N (2*L) hb hα) k

end TruthMines.Results.YangMills4DMassGap.GrowingCube
