/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLogKernelMoments
import Mathlib.Tactic

/-! # Capped far-kernel moments on the flat meridional plane

The true tail kernel is cut off at the separation scale, not at the
origin of integration. Its norm follows from exact radial moments
below and above that scale. Only the null singular center is omitted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def flatCappedKernel (δ k:ℝ)(x:Euclidean 2):ℝ:=
  (Ioi (0:ℝ)).indicator (fun t=>max δ t ^ (-k)) ‖x‖

theorem flatCappedKernel_measurable (δ k:ℝ):Measurable (flatCappedKernel δ k):=
  (((measurable_const.max measurable_id).pow_const _).indicator
    measurableSet_Ioi).comp continuous_norm.measurable

theorem flatCappedKernel_nonneg (δ k:ℝ)(x:Euclidean 2):0≤flatCappedKernel δ k x:=by
  unfold flatCappedKernel
  by_cases hx:‖x‖∈Ioi (0:ℝ)
  · rw [indicator_of_mem hx]
    exact Real.rpow_nonneg ((norm_nonneg x).trans (le_max_right _ _)) _
  · simp [hx]

/-- Actual q-th moment of the capped power. The integrability threshold
at infinity is kq>2, and all scale factors are exact. -/
theorem flatCappedKernel_moment {δ k q:ℝ}(hδ:0<δ)(hq:0<q)(hkq:2<k*q):
    Integrable (fun x=>flatCappedKernel δ k x^q) ∧
    (∫ x,flatCappedKernel δ k x^q)=
      euclideanSurfaceMass 2 * δ^(2-k*q)*(1/2+1/(k*q-2)):=by
  have hz:0<(k*q)-2:=by linarith
  have H0:=radialPower_inner (n:=2) (by norm_num) hδ (b:=0) (by norm_num)
  have H1:=radialPower_outer (n:=2) (by norm_num) hδ (b:=(-k*q)) (by norm_num;linarith)
  have E(x:Euclidean 2):flatCappedKernel δ k x^q=
    δ^(-k*q)*radialPower (Ioo 0 δ) 0 x+radialPower (Ici δ) (-k*q) x:=by
    by_cases hx:0<‖x‖
    · by_cases hy:‖x‖<δ
      · have hnot:‖x‖∉Ici δ:=not_le.mpr hy
        unfold flatCappedKernel radialPower
        rw [indicator_of_mem (show ‖x‖∈Ioi (0:ℝ) from hx),indicator_of_mem (show ‖x‖∈Ioo 0 δ from ⟨hx,hy⟩),
          indicator_of_notMem hnot,max_eq_left hy.le,←Real.rpow_mul hδ.le,Real.rpow_zero,mul_one,add_zero]
      · have hyes:‖x‖∈Ici δ:=le_of_not_gt hy
        have hnot:‖x‖∉Ioo 0 δ:=fun hz=>hy hz.2
        unfold flatCappedKernel radialPower
        rw [indicator_of_mem (show ‖x‖∈Ioi (0:ℝ) from hx),indicator_of_notMem hnot,indicator_of_mem hyes,
          max_eq_right hyes,←Real.rpow_mul (norm_nonneg _),mul_zero,zero_add]
    · have hx0:‖x‖=0:=le_antisymm (le_of_not_gt hx) (norm_nonneg _)
      simp [flatCappedKernel,radialPower,hx0,not_le.mpr hδ,Real.zero_rpow hq.ne']
  simp_rw [E]
  refine ⟨(H0.1.const_mul _).add H1.1,?_⟩
  rw [integral_add (H0.1.const_mul _) H1.1,integral_const_mul,H0.2,H1.2]
  have hpow:δ^(-k*q)*δ^((2:ℝ)+0)=δ^(2-k*q):=by
    rw [←Real.rpow_add hδ]
    congr 1
    ring
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)+(-k*q)=2-k*q by ring,show -(2-k*q)=k*q-2 by ring]
  calc
    _=euclideanSurfaceMass 2*(δ^(-k*q)*δ^((2:ℝ)+0))/2+
      euclideanSurfaceMass 2*(δ^(2-k*q)/(k*q-2)):=by norm_num;ring
    _=_:=by rw [hpow];ring

theorem flatCappedKernel_memLp {δ k q:ℝ}(hδ:0<δ)(hq:0<q)(hkq:2<k*q):
    MemLp (flatCappedKernel δ k) (ENNReal.ofReal q) volume:=by
  apply (integrable_norm_rpow_iff (flatCappedKernel_measurable δ k).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal hq.le]
  have E(x:Euclidean 2):‖flatCappedKernel δ k x‖=flatCappedKernel δ k x:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (flatCappedKernel_nonneg δ k x)]
  simpa only [E] using (flatCappedKernel_moment hδ hq hkq).1

theorem flatCappedKernel_lintegral_moment {δ k q:ℝ}(hδ:0<δ)(hq:0<q)(hkq:2<k*q):
    (∫⁻ x,(ENNReal.ofReal (flatCappedKernel δ k x))^q)=
      ENNReal.ofReal (euclideanSurfaceMass 2 * δ^(2-k*q)*(1/2+1/(k*q-2))):=by
  have H:=flatCappedKernel_moment hδ hq hkq
  have E(x:Euclidean 2):(ENNReal.ofReal (flatCappedKernel δ k x))^q=
    ENNReal.ofReal (flatCappedKernel δ k x^q):=
    ENNReal.ofReal_rpow_of_nonneg (flatCappedKernel_nonneg δ k x) hq.le
  simp_rw [E]
  rw [←ofReal_integral_eq_lintegral_ofReal H.1
    (Eventually.of_forall fun x=>Real.rpow_nonneg (flatCappedKernel_nonneg δ k x) _),H.2]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
