/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatCappedKernelMoments
import Mathlib.Tactic

/-! # Pointwise Hölder bounds for actual flat convolutions

These are ordinary Lebesgue integral bounds, phrased first for
nonnegative extended integrands so that they directly consume the
actual polar coarea estimates. Translation and reflection preserve
the whole kernel moment. No weighted measure is introduced.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem positiveEuclideanConvolution_holder {n:ℕ}{p q:ℝ}(hpq:p.HolderConjugate q)
    {f k:Euclidean n→ℝ≥0∞}(hf:Measurable f)(hk:Measurable k)(x:Euclidean n):
    positiveEuclideanConvolution f k x≤
      (∫⁻ y,f y^p)^(1/p)*(∫⁻ y,k y^q)^(1/q):=by
  have hm:Measurable (fun y=>k (x-y)):=hk.comp (measurable_const.sub measurable_id)
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf.aemeasurable hm.aemeasurable
  have E:(∫⁻ y,(k (x-y))^q)=∫⁻ y,k y^q:=
    ((volume:Measure (Euclidean n)).measurePreserving_sub_left x).lintegral_comp (hk.pow_const _)
  change positiveEuclideanConvolution f k x≤(∫⁻ y,f y^p)^(1/p)*(∫⁻ y,(k (x-y))^q)^(1/q) at H
  rwa [E] at H

theorem flatLogKernel_holder {p q R:ℝ}(hpq:p.HolderConjugate q)(hR:0<R)
    {f:Euclidean 2→ℝ≥0∞}(hf:Measurable f)(x:Euclidean 2):
    positiveEuclideanConvolution f (fun y=>ENNReal.ofReal (flatLogKernel R y)) x≤
      (∫⁻ y,f y^p)^(1/p) *
      (ENNReal.ofReal ((1+q)^q*euclideanSurfaceMass 2*R^2))^(1/q):=by
  have H:=positiveEuclideanConvolution_holder hpq hf
    (flatLogKernel_measurable R).ennreal_ofReal x
  refine H.trans ?_
  gcongr
  · exact div_nonneg zero_le_one hpq.symm.pos.le
  · exact flatLogKernel_lintegral_moment_le hpq.symm.pos hR

theorem flatInverseKernel_holder {p q R:ℝ}(hpq:p.HolderConjugate q)(hq2:q<2)(hR:0<R)
    {f:Euclidean 2→ℝ≥0∞}(hf:Measurable f)(x:Euclidean 2):
    positiveEuclideanConvolution f
      (fun y=>ENNReal.ofReal (radialPower (Ioo 0 R) (-1) y)) x≤
      (∫⁻ y,f y^p)^(1/p) *
      (ENNReal.ofReal (euclideanSurfaceMass 2*(R^(2-q)/(2-q))))^(1/q):=by
  have H:=positiveEuclideanConvolution_holder hpq hf
    (radialPower_measurable (n:=2) (s:=Ioo 0 R) measurableSet_Ioo (-1)).ennreal_ofReal x
  rwa [flatInverseKernel_lintegral_moment hpq.symm.pos hq2 hR] at H

theorem flatCappedKernel_holder {p q δ k:ℝ}(hpq:p.HolderConjugate q)(hδ:0<δ)(hkq:2<k*q)
    {f:Euclidean 2→ℝ≥0∞}(hf:Measurable f)(x:Euclidean 2):
    positiveEuclideanConvolution f (fun y=>ENNReal.ofReal (flatCappedKernel δ k y)) x≤
      (∫⁻ y,f y^p)^(1/p) *
      (ENNReal.ofReal (euclideanSurfaceMass 2 * δ^(2-k*q)*(1/2+1/(k*q-2))))^(1/q):=by
  have H:=positiveEuclideanConvolution_holder hpq hf
    (flatCappedKernel_measurable δ k).ennreal_ofReal x
  rwa [flatCappedKernel_lintegral_moment hδ hpq.symm.pos hkq] at H

/-- The unweighted exponents in the density-gradient step. -/
theorem flatInverseKernel_young_threeHalves_to_five {R:ℝ}(hR:0<R)
    {f:Euclidean 2→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,positiveEuclideanConvolution f
      (fun y=>ENNReal.ofReal (radialPower (Ioo 0 R) (-1) y)) x ^ (5:ℝ))≤
     (∫⁻ y,f y^(3/2:ℝ))^(5/(3/2):ℝ) *
      (ENNReal.ofReal (euclideanSurfaceMass 2*(R^(2-15/8:ℝ)/(2-15/8))))^(5/(15/8):ℝ):=
  flatInverseKernel_young (p:=3/2) (q:=15/8) (r:=5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hf

/-- The unweighted exponents in the regular-gradient switching step. -/
theorem flatInverseKernel_young_sevenFifths_to_four {R:ℝ}(hR:0<R)
    {f:Euclidean 2→ℝ≥0∞}(hf:Measurable f):
    (∫⁻ x,positiveEuclideanConvolution f
      (fun y=>ENNReal.ofReal (radialPower (Ioo 0 R) (-1) y)) x ^ (4:ℝ))≤
     (∫⁻ y,f y^(7/5:ℝ))^(4/(7/5):ℝ) *
      (ENNReal.ofReal (euclideanSurfaceMass 2*(R^(2-28/15:ℝ)/(2-28/15))))^(4/(28/15):ℝ):=
  flatInverseKernel_young (p:=7/5) (q:=28/15) (r:=4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hf

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
