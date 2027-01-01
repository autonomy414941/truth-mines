/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSigmaBlowupLogContradiction
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskAdditiveHarnack
import Mathlib.Tactic

/-! # First blow-up contradiction after the Ernst gradient estimate -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift.NativeSigmaBlowup

variable {Λ J L c d : ℝ} (B : NativeSigmaBlowup Λ J L c d)

/-- The uniform local bound on the genuine first-scale hyperbolic
energy rules out a first sigma blow-up. The signed additive Harnack
estimate gives the requisite lower sigma without a further extraction. -/
theorem impossible_of_gradient_bound (hΛ : 0<Λ)
    (hgrad : ∀R>0,∃K≥0,∀ᶠ n in atTop,∀z∈ball (0:E₂) R,
      hyperbolicEnergy (B.p n) (B.Y n) z≤K) : False := by
  obtain ⟨M,hM,hM'⟩ := B.sigma_laplacian_bound hΛ hgrad 4 (by norm_num)
  have hU : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  apply B.impossible_of_sigma_lower hΛ
  refine ⟨5*Real.log 2+17*M,by positivity,?_⟩
  filter_upwards [hM',B.windows 4 (by norm_num),B.sigmaBound 4 (by norm_num)] with n hMn hn hsn
  have hs := (B.fields_smoothOn n hn.1).2.2.2.2
  intro z hz
  have H := bounded_source_additive_harnack (R:=1) (by norm_num) hM hU
    (σ:=B.σ n) (by simpa using hs) (by simpa using hsn) (B.center_values n).2.2.2
    (by simpa using hMn) hz
  have Hp : |B.σ n z|≤5*Real.log 2+17*M := by simpa using H
  exact (abs_le.mp Hp).1

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift.NativeSigmaBlowup
end
