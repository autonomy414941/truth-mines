/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanHarmonicMean
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # The actual harmonic averaging kernel in dimension three

The existing radial kernel has true mass scaling under Haar
dilation. Its value and first derivative consequently admit
uniform bounds of the exact orders R⁻³ and R⁻⁴. These are used in
the scalar Laplace case of Ambrosio §5. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff ENNReal
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.Campanato

local notation "E" => Euclidean 3
local notation "κ" => euclideanRadialKernel (n:=3)

private theorem radialRaw_scale {r:ℝ}(hr:0<r)(z:E):
    euclideanRadialRaw r z=euclideanRadialRaw 1 (r⁻¹•z):=by
  unfold euclideanRadialRaw
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  congr 1
  field_simp [hr.ne']

/-- Actual radial kernel normalization, with the genuine volume
factor in dimension three. -/
theorem harmonicKernel_three_scale {r:ℝ}(hr:0<r)(z:E):
    κ r z=(r^3)⁻¹*κ 1 (r⁻¹•z):=by
  have H:=Measure.integral_comp_inv_smul (volume:Measure E)
    (euclideanRadialRaw 1 (n:=3)) r
  rw [show Module.finrank ℝ E=3 by simp,abs_of_nonneg (pow_nonneg hr.le _),smul_eq_mul] at H
  simp_rw [←radialRaw_scale hr] at H
  change euclideanRadialMass 3 r=r^3*euclideanRadialMass 3 1 at H
  rw [euclideanRadialKernel,radialRaw_scale hr,H,euclideanRadialKernel]
  rw [div_eq_mul_inv,mul_inv,div_eq_mul_inv]
  ring

theorem harmonicKernel_three_fderiv_scale {r:ℝ}(hr:0<r)(z:E):
    fderiv ℝ (κ r) z=(r^4)⁻¹•fderiv ℝ (κ 1) (r⁻¹•z):=by
  have H:=(((euclideanRadialKernel_smooth (n:=3) 1).differentiable (by simp)
    (r⁻¹•z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul r⁻¹)).const_mul (r^3)⁻¹
  rw [show κ r=(fun w:E=>(r^3)⁻¹*κ 1 (r⁻¹•w)) from funext (harmonicKernel_three_scale hr)]
  refine H.fderiv.trans ?_
  ext w
  simp [smul_eq_mul]
  field_simp [hr.ne']

theorem harmonicKernel_three_bounds:
    ∃K≥0,∀r:ℝ,0<r→∀z:E,|κ r z|≤K/r^3∧‖fderiv ℝ (κ r) z‖≤K/r^4:=by
  let S:=closedBall (0:E) 1
  have hS:IsCompact S:=isCompact_closedBall _ _
  have hκ:=euclideanRadialKernel_smooth (n:=3) 1
  have hD:Continuous (fderiv ℝ (κ 1)):=(show ContDiff ℝ 1 (κ 1) from hκ.of_le (by simp)).continuous_fderiv one_ne_zero
  obtain ⟨M,hM⟩:=hS.exists_bound_of_continuousOn hκ.continuous.continuousOn
  obtain ⟨N,hN⟩:=hS.exists_bound_of_continuousOn hD.continuousOn
  let K:=max 0 (max M N)
  have hK:0≤K:=le_max_left _ _
  have hSκ:tsupport (κ 1)⊆S:=euclideanRadialKernel_support (by norm_num)
  have hSD:tsupport (fderiv ℝ (κ 1))⊆S:=(tsupport_fderiv_subset ℝ).trans hSκ
  have hbound(z:E):|κ 1 z|≤K∧‖fderiv ℝ (κ 1) z‖≤K:=by
    by_cases hz:z∈S
    · refine ⟨?_,(hN z hz).trans ((le_max_right M N).trans (le_max_right 0 _))⟩
      rw [←Real.norm_eq_abs]
      exact (hM z hz).trans ((le_max_left M N).trans (le_max_right 0 _))
    · have E0:κ 1 z=0:=by
        by_contra h
        exact hz (hSκ (subset_tsupport _ h))
      have E1:fderiv ℝ (κ 1) z=0:=by
        by_contra h
        exact hz (hSD (subset_tsupport _ h))
      rw [E0,E1,abs_zero,norm_zero]
      exact ⟨hK,hK⟩
  refine ⟨K,hK,?_⟩
  intro r hr z
  have H:=hbound (r⁻¹•z)
  constructor
  · rw [harmonicKernel_three_scale hr,abs_mul,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
    exact (mul_le_mul_of_nonneg_left H.1 (inv_nonneg.mpr (pow_nonneg hr.le _))).trans_eq (by ring)
  · rw [harmonicKernel_three_fderiv_scale hr,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
    exact (mul_le_mul_of_nonneg_left H.2 (inv_nonneg.mpr (pow_nonneg hr.le _))).trans_eq (by ring)

end TruthMines.Results.KerrDeSitterUniqueness.Campanato
