/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.StapleVarianceEnergy
import all TruthMines.Results.YangMills4DMassGap.StapleVarianceEnergy
import all TruthMines.Results.YangMills4DMassGap.RenyiAngleStar
import Mathlib.Tactic

/-! # Exact centered zero-frequency action and its radial reconstruction

The operator in this module is the genuine pointwise Wilson singleton
kernel. Its summed defect and squared integral are the literal
versions of (8.1) and (8.2); the full Hilbert-space sweep is a separate
operator realization.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory ProbabilityTheory Finset Set
open scoped ProbabilityTheory
namespace TruthMines.Results.YangMills4DMassGap
open RainbowBessel RenyiAngle SU2WilsonBessel

def centeredZeroAction {L:Fin 4→ℕ}[∀μ,NeZero (L μ)](b:ℝ)(U:GaugeConfig 2 L):ℝ:=
  (totalPlaquetteTrace U-(∫X,totalPlaquetteTrace X ∂wilsonMeasure 2 L b))/
    Real.sqrt (L 0:ℝ)

def centeredRadialAction {L:Fin 4→ℕ}[∀μ,NeZero (L μ)](b:ℝ)(U:GaugeConfig 2 L):ℝ:=
  (∑e:Link4D L,(starEnergy b (su2StapleScale U e)-
    ∫X,starEnergy b (su2StapleScale X e) ∂wilsonMeasure 2 L b))/(4*Real.sqrt (L 0:ℝ))

theorem singleton_centeredZeroAction_defect {L:Fin 4→ℕ}[∀μ,NeZero (L μ)]
    (_hL:∀μ,2≤L μ)(b:ℝ)(U:GaugeConfig 2 L)(e:Link4D L):
    centeredZeroAction b U-blockHeatBath 2 b {e} (centeredZeroAction b) U=
      (totalPlaquetteTrace U-blockHeatBath 2 b {e} totalPlaquetteTrace U)/Real.sqrt (L 0:ℝ):=by
  let m:=∫X,totalPlaquetteTrace X ∂wilsonMeasure 2 L b
  let s:=Real.sqrt (L 0:ℝ)
  have hEq:centeredZeroAction b=(fun X:GaugeConfig 2 L=>s⁻¹*(totalPlaquetteTrace X-m)):=by
    funext X
    unfold centeredZeroAction
    dsimp [m,s]
    ring
  rw [hEq,blockHeatBath_const_mul 2 b {e} _ _ _,
    blockHeatBath_sub 2 b {e} continuous_totalPlaquetteTrace continuous_const,
    blockHeatBath_const]
  change _=(_-_) / s
  ring

private theorem integrated_radial_sum_eq_total {L:Fin 4→ℕ}[∀μ,NeZero (L μ)]
    (hL:∀μ,2≤L μ)(b:ℝ):
    (∑e:Link4D L,∫X,starEnergy b (su2StapleScale X e) ∂wilsonMeasure 2 L b)=
      4*(∫X,totalPlaquetteTrace X ∂wilsonMeasure 2 L b):=by
  have hEq(e:Link4D L):(∫X,starEnergy b (su2StapleScale X e) ∂wilsonMeasure 2 L b)=
      ∫X,stapleTrace e X ∂wilsonMeasure 2 L b:=by
    have H:=integral_staple_residual_zero hL b e
    rw [integral_sub ((continuous_stapleTrace e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_starEnergy_comp b e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at H
    linarith
  simp_rw [hEq]
  rw [←integral_finsetSum _ (fun e _=>
    (continuous_stapleTrace e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [sum_stapleTrace hL]
  exact integral_const_mul 4 totalPlaquetteTrace

/-- Actual summed singleton defect equals four times the difference
of the centered action and centered radial staple observable. -/
theorem centeredZeroAction_staple_decomposition {L:Fin 4→ℕ}[∀μ,NeZero (L μ)]
    (hL:∀μ,2≤L μ)(b:ℝ)(U:GaugeConfig 2 L):
    (∑e:Link4D L,(centeredZeroAction b U-blockHeatBath 2 b {e} (centeredZeroAction b) U))=
      4*(centeredZeroAction b U-centeredRadialAction b U):=by
  simp_rw [singleton_centeredZeroAction_defect hL b, singleton_total_trace_defect hL b]
  rw [←sum_div,sum_sub_distrib,sum_stapleTrace hL]
  unfold centeredZeroAction centeredRadialAction
  rw [sum_sub_distrib,integrated_radial_sum_eq_total hL b]
  have hs:0<Real.sqrt (L 0:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast (show 0<L 0 by linarith [hL 0]))
  field_simp [hs.ne']
  unfold totalPlaquetteTrace
  ring

/-- Exact squared-defect Dirichlet energy, with the physical L⁻¹
normalization of the zero mode. -/
theorem centeredZeroAction_staple_dirichlet {L:Fin 4→ℕ}[∀μ,NeZero (L μ)]
    (hL:∀μ,2≤L μ)(b:ℝ):
    (∑e:Link4D L,∫U,(centeredZeroAction b U-
      blockHeatBath 2 b {e} (centeredZeroAction b) U)^2 ∂wilsonMeasure 2 L b)=
      (∑e:Link4D L,∫U,(su2StapleScale U e)^2*
        deriv (adjacentRatio 1) (b*su2StapleScale U e) ∂wilsonMeasure 2 L b)/(L 0:ℝ):=by
  have hLn:0≤(L 0:ℝ):=Nat.cast_nonneg _
  simp_rw [singleton_centeredZeroAction_defect hL b,div_pow,Real.sq_sqrt hLn,integral_div,
    singleton_total_trace_defect_square_integral hL b]
  rw [←sum_div]

end TruthMines.Results.YangMills4DMassGap
