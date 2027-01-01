/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAreaDerivative
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBaseZero
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! # The native base areas and the strict local area step -/

@[expose] public noncomputable section
open Set Filter
open scoped NNReal ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {n:ℕ}{α:ℝ≥0}

theorem nativeHolderArea_eq_meridian (ha:α≤1)(S:Space)(T:GlobalTwist S)(x:ℝ):
    let u:=nativeHolderFields (n:=n) (α:=α) ha S T
    holderHorizonArea ha x (u 1) (u 2)=
      2*Real.pi*∫y in (0:ℝ)..Real.pi,meridianDensity S (x,y):=by
  let u:=nativeHolderFields (n:=n) (α:=α) ha S T
  change holderHorizonArea ha x (u 1) (u 2)=2*Real.pi*∫y in (0:ℝ)..Real.pi,meridianDensity S (x,y)
  rw [holderHorizonArea_apply]
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  have E:=nativeHolderFields_values (n:=n) (α:=α) ha S T (x,y)
  change Real.sin y*Real.exp (u 1 (x,y)+u 2 (x,y))=meridianDensity S (x,y)
  rw [E.2.1,E.2.2.1]
  change Real.sin y*Real.exp (Real.log (S.v₀ (x,y))+S.a (x,y))=
      (Real.sin y*S.v₀ (x,y))*Real.exp (S.a (x,y))
  rw [Real.exp_add,Real.exp_log (vProfile_pos S (x,y))]
  ring

theorem nativeHolderArea_eq_areas (ha:α≤1)(S:Space)(T:GlobalTwist S):
    let u:=nativeHolderFields (n:=n) (α:=α) ha S T
    holderHorizonArea ha 0 (u 1) (u 2)=S.horizonAreaLeft ∧
      holderHorizonArea ha Real.pi (u 1) (u 2)=S.horizonAreaRight:=by
  exact ⟨nativeHolderArea_eq_meridian (n:=n) ha S T 0,
    nativeHolderArea_eq_meridian (n:=n) ha S T Real.pi⟩

/-- A negative derivative of the other area preserves the strict
left/right order and strictly decreases the other area as the
prescribed area is increased. -/
theorem strict_area_step_of_negative_rate {B:ℝ→ℝ}{a₀ d:ℝ}
    (hgap:a₀<B a₀)(hB:HasDerivAt B d a₀)(hd:d<0):
    ∀ᶠ a in 𝓝[>] a₀,a₀<a∧a<B a∧B a<B a₀:=by
  have hc:Tendsto (fun a:ℝ=>B a-a) (𝓝 a₀) (𝓝 (B a₀-a₀)):=
    hB.continuousAt.sub continuousAt_id
  have hp:=hc.eventually (lt_mem_nhds (sub_pos.mpr hgap))
  have hnear:∀ᶠ a in 𝓝[>] a₀,0<B a-a:=hp.filter_mono nhdsWithin_le_nhds
  have hs:∀ᶠ a in 𝓝[>] a₀,slope B a₀ a<0:=
    (hB.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a₀)).eventually (gt_mem_nhds hd)
  filter_upwards [eventually_mem_nhdsWithin,hnear,hs] with a ha hpos hneg
  have hgt:a₀<a:=ha
  refine ⟨hgt,sub_pos.mp hpos,?_⟩
  simp only [slope_fun_def,vsub_eq_sub,smul_eq_mul] at hneg
  by_contra! h
  exact hneg.not_ge (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hgt.le)) (sub_nonneg.mpr h))

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
