/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerWhitney
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingTraceGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerMatchedNormalization
import Mathlib.Tactic

/-! # Comparable matched references under bounded time translation

The true reference is the fixed-height Whitney mean. Its change
between boundedly separated times is controlled by the existing
Whitney chain estimate, independently of the spacetime. The matched
conformal field and density then change by exact scalar identities.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual common-reference differences, and their positive
exponential ratios, are uniform for bounded time separations. -/
theorem nativeCornerRetainedReference_shift_bound {L:ℝ}(hL:0≤L):
    ∃K≥0,∀ (S:Space)(T:GlobalTwist S)(left north:Bool){r0:ℝ},
      0<r0 → r0<S.μ*Real.pi → r0<Real.pi →
      ∀t t₀:ℝ,Real.pi/2≤t → Real.pi/2≤t₀ → |t-t₀|≤L →
      let m:=nativeCornerRetainedReference S T left north r0 t
      let m₀:=nativeCornerRetainedReference S T left north r0 t₀
      |m-m₀|≤K ∧
      Real.exp (-K)*Real.exp m₀≤Real.exp m ∧
      Real.exp m≤Real.exp K*Real.exp m₀:=by
  let h:ℝ:=(Real.pi/2)/4
  have hp:0<Real.pi/2:=by positivity
  have hh:0<h:=by dsimp [h];positivity
  let A:=whitneyChainConstant (4*whitneyCutoffEnergy)
  have hA:0≤A:=whitneyChainConstant_nonneg _
  let K:=A*(1+|Real.log (h/(Real.pi/2))|+L/(Real.pi/2))
  have hK:0≤K:=by dsimp [K];positivity
  refine ⟨K,hK,?_⟩
  intro S T left north r0 hr hrx hry t t₀ ht ht₀ hL'
  let m:=nativeCornerRetainedReference S T left north r0 t
  let m₀:=nativeCornerRetainedReference S T left north r0 t₀
  have H:=logCornerWhitney_mean_bound S T left north hr hrx hry t t₀ h ht ht₀ hh (by rfl)
  have hb:|m-m₀|≤K:=by
    exact H.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_right hL' hp.le) _) hA)
  obtain ⟨hl,hu⟩:=abs_le.mp hb
  change |m-m₀|≤K ∧ Real.exp (-K)*Real.exp m₀≤Real.exp m ∧
    Real.exp m≤Real.exp K*Real.exp m₀
  refine ⟨hb,?_,?_⟩
  · rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Literal shift of the matched conformal field, with unchanged
underlying physical field. -/
theorem logCornerMatchedSigma_shift (S:Space)(left north:Bool)(r0 m m₀:ℝ)(z:OrbitPlane):
    logCornerMatchedSigma S left north r0 m₀ z=
      logCornerMatchedSigma S left north r0 m z+(m-m₀)/2:=by
  unfold logCornerMatchedSigma
  ring

/-- Exact change of positive matching scale for the actual density,
without a positivity or boundedness premise on the signed field itself. -/
theorem logCornerMatchedR_shift (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 m m₀:ℝ)(z:OrbitPlane):
    logCornerMatchedR S T left north r0 m₀ z=
      Real.exp (m-m₀)*logCornerMatchedR S T left north r0 m z:=by
  unfold logCornerMatchedR
  rw [Real.exp_sub]
  field_simp [Real.exp_ne_zero]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
